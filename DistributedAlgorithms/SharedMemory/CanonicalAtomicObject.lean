import DistributedAlgorithms.IOA
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.AtomicHistorySafety

/-!
# Canonical Atomic Object (Lynch §13.1.2)

This module formalizes the canonical atomic object I/O automaton for an
arbitrary deterministic sequential variable type and proves its core safety,
wait-free liveness, and trace-realization properties:

1. **Automaton model**: per-port phases (`idle`, `invoked`, `responded`),
   per-port stopping-failure flags, a single internal `perform` transition
   applying the sequential function once, an external `respond` transition
   consuming the buffered output, an internal `dummy` action enabled for stopped
   ports, and input-enabled `invoke` and `stop` inputs.
2. **Safety from executions**:
   - Finite well-formed executions yield an `IntervalWitness` and a
     `Linearization` whose cuts equal the history lengths at the internal
     `perform` steps and whose sequential replay matches the shared state
     transitions (allowing performed incomplete calls and omitting unperformed
     calls).
   - Infinite well-formed executions realizing a history stream yield a
     stream-wide `InfiniteIntervalWitness` via `AtomicHistorySafety`.
3. **Wait-free liveness**: from weak fairness of one continuously enabled task
   per port (`{perform p, respond p _, dummy p}`) and well-formed external
   usage, every invocation at a non-stopped port receives its `perform` step
   and then its matching `respond` step even when other ports stop.
4. **Converse (realizability)**:
   - Every finite linearizable history is realized by a well-formed finite
     canonical execution.
   - Every infinite well-formed atomic trace with stops and the wait-free
     completion property is realized by a weakly fair, well-formed infinite
     canonical execution.
   - Via `infiniteIntervalWitness_of_linearizable_prefixes`, every failure-free
     infinite stream whose finite prefixes are linearizable and whose
     invocations all complete is realized by a weakly fair canonical execution.
5. **Concrete test**: a read-write register run where a bystander port stops
   and executes `dummy`, while a reader observes an already performed but
   unreturned write.
-/

namespace DistributedAlgorithms.SharedMemory.CanonicalObject

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicHistory

variable {Val Inv Resp : Type}

/-! ## 1. Sequential Variable Type and Canonical Atomic Object IOA -/

/-- A deterministic sequential variable type with initial value and transition
function returning `(output, nextState)`. -/
structure VariableType (Val Inv Resp : Type) where
  init : Val
  apply : Val → Inv → Resp × Val

/-- Per-port control phase of the canonical atomic object. -/
inductive PortPhase (Inv Resp : Type) where
  | idle
  | invoked (input : Inv)
  | responded (output : Resp)
  deriving DecidableEq, Repr

/-- State of the canonical atomic object: shared sequential state, per-port
control phase, and per-port stopping-failure flag. -/
structure CanonicalState (Val Inv Resp : Type) where
  val : Val
  phase : Nat → PortPhase Inv Resp
  stopped : Nat → Bool

/-- Action signature of the canonical atomic object.
`invoke` and `stop` are environment inputs; `respond` is an output; `perform`
(effect step) and `dummy` (stopped-port internal step) are internal. -/
inductive CanonicalAction (Inv Resp : Type) where
  | invoke (port : Nat) (input : Inv)
  | respond (port : Nat) (output : Resp)
  | stop (port : Nat)
  | perform (port : Nat)
  | dummy (port : Nat)
  deriving DecidableEq, Repr

/-- Pointwise function update on port indices. -/
def updateFn {α : Type} (f : Nat → α) (p : Nat) (v : α) : Nat → α :=
  fun q => if q = p then v else f q

@[simp] theorem updateFn_same {α : Type} (f : Nat → α) (p : Nat) (v : α) :
    updateFn f p v p = v := by
  simp [updateFn]

@[simp] theorem updateFn_other {α : Type} (f : Nat → α) (p q : Nat) (v : α) (h : q ≠ p) :
    updateFn f p v q = f q := by
  simp [updateFn, h]

/-- Role assignment of the canonical atomic object. -/
def canonicalRole : CanonicalAction Inv Resp → Role
  | .invoke .. => .input
  | .stop .. => .input
  | .respond .. => .output
  | .perform .. => .internal
  | .dummy .. => .internal

/-- Initial state predicate of the canonical atomic object. -/
def canonicalInit (spec : VariableType Val Inv Resp) (s : CanonicalState Val Inv Resp) : Prop :=
  s.val = spec.init ∧ (∀ p, s.phase p = .idle) ∧ (∀ p, s.stopped p = false)

/-- Designated initial state of the canonical atomic object. -/
def initialState (spec : VariableType Val Inv Resp) : CanonicalState Val Inv Resp where
  val := spec.init
  phase := fun _ => .idle
  stopped := fun _ => false

/-- Transition relation of the canonical atomic object.
Inputs (`invoke`, `stop`) are always enabled; malformed `invoke` inputs leave
the state unchanged. `perform` applies `spec.apply` once to `val` and buffers
the output; `respond` consumes the output; `dummy` is an internal no-op enabled
precisely when the port is stopped. -/
inductive CanonicalStep (spec : VariableType Val Inv Resp) :
    CanonicalState Val Inv Resp → CanonicalAction Inv Resp →
    CanonicalState Val Inv Resp → Prop where
  | invoke_ok {s p x} :
      s.stopped p = false → s.phase p = .idle →
      CanonicalStep spec s (.invoke p x)
        { s with phase := updateFn s.phase p (.invoked x) }
  | invoke_ignore {s p x} :
      (s.stopped p = true ∨ s.phase p ≠ .idle) →
      CanonicalStep spec s (.invoke p x) s
  | stop {s p} :
      CanonicalStep spec s (.stop p)
        { s with stopped := updateFn s.stopped p true }
  | perform {s p x y nextVal} :
      s.stopped p = false → s.phase p = .invoked x →
      spec.apply s.val x = (y, nextVal) →
      CanonicalStep spec s (.perform p)
        { s with val := nextVal, phase := updateFn s.phase p (.responded y) }
  | respond {s p y} :
      s.stopped p = false → s.phase p = .responded y →
      CanonicalStep spec s (.respond p y)
        { s with phase := updateFn s.phase p .idle }
  | dummy {s p} :
      s.stopped p = true →
      CanonicalStep spec s (.dummy p) s

/-- The canonical atomic object I/O automaton for `spec`. -/
def canonicalAutomaton (spec : VariableType Val Inv Resp) :
    Automaton (CanonicalState Val Inv Resp) (CanonicalAction Inv Resp) where
  role := canonicalRole
  initial := canonicalInit spec
  step := CanonicalStep spec
  initialized := ⟨initialState spec, rfl, fun _ => rfl, fun _ => rfl⟩
  step_labeled := by
    intro s a t h
    cases h <;> simp [canonicalRole]
  input_enabled := by
    intro s a ha
    cases a with
    | invoke p x =>
      by_cases hs : s.stopped p = false
      · cases hp : s.phase p with
        | idle => exact ⟨_, CanonicalStep.invoke_ok hs hp⟩
        | invoked _ => exact ⟨s, CanonicalStep.invoke_ignore (Or.inr (by simp [hp]))⟩
        | responded _ => exact ⟨s, CanonicalStep.invoke_ignore (Or.inr (by simp [hp]))⟩
      · have htrue : s.stopped p = true := by
          cases hb : s.stopped p with
          | false => exact (hs hb).elim
          | true => rfl
        exact ⟨s, CanonicalStep.invoke_ignore (Or.inl htrue)⟩
    | stop p =>
      exact ⟨_, CanonicalStep.stop⟩
    | respond _ _ => simp [canonicalRole] at ha
    | perform _ => simp [canonicalRole] at ha
    | dummy _ => simp [canonicalRole] at ha

/-- External actions at the canonical object's interface. -/
inductive ExtAction (Inv Resp : Type) where
  | invoke (port : Nat) (input : Inv)
  | respond (port : Nat) (output : Resp)
  | stop (port : Nat)
  deriving DecidableEq, Repr

def ExtAction.toCanonical : ExtAction Inv Resp → CanonicalAction Inv Resp
  | .invoke p x => .invoke p x
  | .respond p y => .respond p y
  | .stop p => .stop p

def eventToAction : Event Inv Resp → CanonicalAction Inv Resp
  | .invoke key x => .invoke key.process x
  | .respond key y => .respond key.process y

def eventToExtAction : Event Inv Resp → ExtAction Inv Resp
  | .invoke key x => .invoke key.process x
  | .respond key y => .respond key.process y

/-! ## 2. History Extraction and Well-Formed Client Usage -/

/-- Extract the invocation/response history from an action list, assigning
sequential per-port call identifiers starting at `counts`. -/
def historyFrom (counts : Nat → Nat) : List (CanonicalAction Inv Resp) → History Inv Resp
  | [] => []
  | .invoke p x :: rest =>
      .invoke ⟨p, counts p⟩ x :: historyFrom counts rest
  | .respond p y :: rest =>
      .respond ⟨p, counts p⟩ y :: historyFrom (updateFn counts p (counts p + 1)) rest
  | .stop _ :: rest => historyFrom counts rest
  | .perform _ :: rest => historyFrom counts rest
  | .dummy _ :: rest => historyFrom counts rest

/-- Number of responses emitted per port after `as`. -/
def countsAfter (counts : Nat → Nat) : List (CanonicalAction Inv Resp) → (Nat → Nat)
  | [] => counts
  | .respond p _ :: rest => countsAfter (updateFn counts p (counts p + 1)) rest
  | _ :: rest => countsAfter counts rest

/-- Client-visible invocation/response history of an action sequence. -/
def actionHistory (as : List (CanonicalAction Inv Resp)) : History Inv Resp :=
  historyFrom (fun _ => 0) as

theorem historyFrom_append (counts : Nat → Nat) (as bs : List (CanonicalAction Inv Resp)) :
    historyFrom counts (as ++ bs) =
      historyFrom counts as ++ historyFrom (countsAfter counts as) bs := by
  induction as generalizing counts with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [historyFrom, countsAfter, ih]

theorem countsAfter_append (counts : Nat → Nat) (as bs : List (CanonicalAction Inv Resp)) :
    countsAfter counts (as ++ bs) = countsAfter (countsAfter counts as) bs := by
  induction as generalizing counts with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [countsAfter, ih]

theorem historyFrom_trace (spec : VariableType Val Inv Resp) (counts : Nat → Nat)
    (as : List (CanonicalAction Inv Resp)) :
    historyFrom counts (trace (canonicalAutomaton spec) as) = historyFrom counts as := by
  induction as generalizing counts with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [trace, external, canonicalAutomaton, canonicalRole, historyFrom]
    all_goals exact ih _

/-- History extraction depends only on the external IOA trace. -/
theorem actionHistory_trace (spec : VariableType Val Inv Resp)
    (as : List (CanonicalAction Inv Resp)) :
    actionHistory (trace (canonicalAutomaton spec) as) = actionHistory as :=
  historyFrom_trace spec (fun _ => 0) as

/-- Well-formed external client usage: a port only submits `invoke` when it has
no outstanding invocation and has not received `stop`. Outputs and internal
actions are unconstrained by this environment predicate. -/
def WellFormedInputsFrom (active halted : Nat → Bool) :
    List (CanonicalAction Inv Resp) → Prop
  | [] => True
  | .invoke p _ :: rest =>
      active p = false ∧ halted p = false ∧
      WellFormedInputsFrom (updateFn active p true) halted rest
  | .respond p _ :: rest =>
      WellFormedInputsFrom (updateFn active p false) halted rest
  | .stop p :: rest =>
      WellFormedInputsFrom active (updateFn halted p true) rest
  | .perform _ :: rest =>
      WellFormedInputsFrom active halted rest
  | .dummy _ :: rest =>
      WellFormedInputsFrom active halted rest

def activeAfter (active : Nat → Bool) : List (CanonicalAction Inv Resp) → (Nat → Bool)
  | [] => active
  | .invoke p _ :: rest => activeAfter (updateFn active p true) rest
  | .respond p _ :: rest => activeAfter (updateFn active p false) rest
  | _ :: rest => activeAfter active rest

def haltedAfter (halted : Nat → Bool) : List (CanonicalAction Inv Resp) → (Nat → Bool)
  | [] => halted
  | .stop p :: rest => haltedAfter (updateFn halted p true) rest
  | _ :: rest => haltedAfter halted rest

def WellFormedInputs (as : List (CanonicalAction Inv Resp)) : Prop :=
  WellFormedInputsFrom (fun _ => false) (fun _ => false) as

theorem wellFormedInputsFrom_append (active halted : Nat → Bool)
    (as bs : List (CanonicalAction Inv Resp)) :
    WellFormedInputsFrom active halted (as ++ bs) ↔
      WellFormedInputsFrom active halted as ∧
      WellFormedInputsFrom (activeAfter active as) (haltedAfter halted as) bs := by
  induction as generalizing active halted with
  | nil => simp [WellFormedInputsFrom, activeAfter, haltedAfter]
  | cons a as ih =>
    cases a <;> simp [WellFormedInputsFrom, activeAfter, haltedAfter, ih, and_assoc]

theorem activeAfter_append (active : Nat → Bool) (as bs : List (CanonicalAction Inv Resp)) :
    activeAfter active (as ++ bs) = activeAfter (activeAfter active as) bs := by
  induction as generalizing active with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [activeAfter, ih]

theorem haltedAfter_append (halted : Nat → Bool) (as bs : List (CanonicalAction Inv Resp)) :
    haltedAfter halted (as ++ bs) = haltedAfter (haltedAfter halted as) bs := by
  induction as generalizing halted with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [haltedAfter, ih]

theorem wellFormedInputsFrom_trace (spec : VariableType Val Inv Resp)
    (active halted : Nat → Bool) (as : List (CanonicalAction Inv Resp)) :
    WellFormedInputsFrom active halted (trace (canonicalAutomaton spec) as) ↔
      WellFormedInputsFrom active halted as := by
  induction as generalizing active halted with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [trace, external, canonicalAutomaton, canonicalRole,
      WellFormedInputsFrom]
    all_goals repeat intro
    all_goals exact ih _ _

/-- Client well-formedness is purely an interface property of the external trace. -/
theorem wellFormedInputs_trace (spec : VariableType Val Inv Resp)
    (as : List (CanonicalAction Inv Resp)) :
    WellFormedInputs (trace (canonicalAutomaton spec) as) ↔ WellFormedInputs as :=
  wellFormedInputsFrom_trace spec (fun _ => false) (fun _ => false) as

/-- Record `(port, cut)` for every `perform` step in `as`, where `cut` is the
number of external history events emitted prior to that `perform`. -/
def performCutsFrom (len : Nat) : List (CanonicalAction Inv Resp) → List (Nat × Nat)
  | [] => []
  | .invoke _ _ :: rest => performCutsFrom (len + 1) rest
  | .respond _ _ :: rest => performCutsFrom (len + 1) rest
  | .perform p :: rest => (p, len) :: performCutsFrom len rest
  | .stop _ :: rest => performCutsFrom len rest
  | .dummy _ :: rest => performCutsFrom len rest

/-- Deterministic sequential replay that also exposes the final object state. -/
def ReplayTo {h : History Inv Resp} (spec : VariableType Val Inv Resp) :
    Val → List (Chosen h) → Val → Prop
  | v, [], v' => v = v'
  | v, a :: tail, v' =>
      ∃ next, spec.apply v a.input = (a.output, next) ∧ ReplayTo spec next tail v'

theorem replayTo_to_replay {h : History Inv Resp} {spec : VariableType Val Inv Resp}
    {v v' : Val} {ops : List (Chosen h)} (hr : ReplayTo spec v ops v') :
    Replay (DeterministicStep spec.apply) v ops := by
  induction ops generalizing v with
  | nil => trivial
  | cons a tail ih =>
    obtain ⟨next, hs, ht⟩ := hr
    exact ⟨next, hs, ih ht⟩

private theorem replayTo_append_singleton {h : History Inv Resp}
    {spec : VariableType Val Inv Resp} {v vMid vEnd : Val} {ops : List (Chosen h)}
    {a : Chosen h} (hr : ReplayTo spec v ops vMid)
    (hs : spec.apply vMid a.input = (a.output, vEnd)) :
    ReplayTo spec v (ops ++ [a]) vEnd := by
  induction ops generalizing v with
  | nil =>
    cases hr
    exact ⟨vEnd, hs, rfl⟩
  | cons b tail ih =>
    obtain ⟨next, hb, ht⟩ := hr
    exact ⟨next, hb, ih ht⟩

private theorem replayTo_transport {h₁ h₂ : History Inv Resp}
    {spec : VariableType Val Inv Resp} {v v' : Val}
    {ops₁ : List (Chosen h₁)} {ops₂ : List (Chosen h₂)}
    (heq : ops₁.map (fun a => (a.input, a.output)) = ops₂.map (fun a => (a.input, a.output)))
    (hr : ReplayTo spec v ops₁ v') :
    ReplayTo spec v ops₂ v' := by
  induction ops₁ generalizing ops₂ v with
  | nil =>
    cases ops₂ with
    | nil => exact hr
    | cons _ _ => simp at heq
  | cons a₁ tail₁ ih =>
    cases ops₂ with
    | nil => simp at heq
    | cons a₂ tail₂ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at heq
      obtain ⟨⟨hin, hout⟩, htail⟩ := heq
      obtain ⟨next, hs, hr'⟩ := hr
      rw [hin, hout] at hs
      exact ⟨next, hs, ih htail hr'⟩

/-! ## 3. Finite Safety from Executions -/

private def widenFin {α : Type} {xs : List α} {e : α} (i : Fin xs.length) :
    Fin (xs ++ [e]).length :=
  ⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩

private def lastFin {α : Type} (xs : List α) (e : α) : Fin (xs ++ [e]).length :=
  ⟨xs.length, by simp⟩

private theorem widenFin_inj {α : Type} {xs : List α} {e : α} {i j : Fin xs.length}
    (h : widenFin (e := e) i = widenFin (e := e) j) : i = j :=
  Fin.ext (congrArg (fun j : Fin (xs ++ [e]).length => j.val) h)

private theorem get_append_singleton_left {α : Type} {xs : List α} {e : α}
    (i : Fin xs.length) :
    (xs ++ [e]).get (widenFin i) = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases i with ⟨_ | k, hi⟩
    · rfl
    · exact ih ⟨k, Nat.lt_of_succ_lt_succ hi⟩

private theorem get_append_singleton_right {α : Type} (xs : List α) (e : α) :
    (xs ++ [e]).get (lastFin xs e) = e := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

private theorem fin_append_singleton_cases {α : Type} {xs : List α} {e : α}
    (i : Fin (xs ++ [e]).length) :
    (∃ j : Fin xs.length, i = widenFin j) ∨ i = lastFin xs e := by
  have hlt : i.val < xs.length + 1 := by simpa using i.isLt
  by_cases h : i.val < xs.length
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by change i.val = xs.length; omega))

private theorem pairwise_append_singleton {α : Type} {R : α → α → Prop}
    {xs : List α} {b : α}
    (hp : xs.Pairwise R) (hb : ∀ a ∈ xs, R a b) :
    (xs ++ [b]).Pairwise R := by
  induction xs with
  | nil => exact List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail (fun a ha => hb a (List.mem_cons_of_mem _ ha))⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hhead y hy
    · simp only [List.mem_singleton] at hy
      subst hy
      exact hb x (by simp)

private theorem nodup_append_singleton {α : Type} {xs : List α} {b : α}
    (hd : xs.Nodup) (hb : b ∉ xs) : (xs ++ [b]).Nodup := by
  rw [List.nodup_iff_pairwise_ne] at hd ⊢
  exact pairwise_append_singleton hd (fun a ha heq => hb (heq ▸ ha))

private theorem nodup_map_of_injective {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (hd : xs.Nodup) :
    (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne] at hd ⊢
  rw [List.pairwise_map]
  exact hd.imp (fun hne heq => hne (hinj _ _ heq))

private theorem upper_le_length {h : History Inv Resp} (a : Chosen h) :
    a.upper ≤ h.length := by
  cases hr : a.response with
  | none => simp [Chosen.upper, hr]
  | some r => rw [Chosen.upper, hr]; exact Nat.le_of_lt r.isLt

private def widenChosen {h : History Inv Resp} (e : Event Inv Resp) (a : Chosen h) :
    Chosen (h ++ [e]) where
  key := a.key
  input := a.input
  output := a.output
  invocation := widenFin a.invocation
  response := a.response.map widenFin

private def patchChosen {h : History Inv Resp} (p c : Nat) (y : Resp) (a : Chosen h) :
    Chosen (h ++ [.respond ⟨p, c⟩ y]) where
  key := a.key
  input := a.input
  output := a.output
  invocation := widenFin a.invocation
  response :=
    if a.key = ⟨p, c⟩ then some (lastFin h (.respond ⟨p, c⟩ y))
    else a.response.map widenFin

/-- Forward execution invariant relating the automaton state to an interval
witness whose cuts are determined by actual `perform` steps. -/
private structure SafetyInv (spec : VariableType Val Inv Resp)
    (s : CanonicalState Val Inv Resp) (counts : Nat → Nat)
    (h : History Inv Resp) (points : List (Placed h)) : Prop where
  selection : Selection h (points.map Prod.fst)
  replay : ReplayTo spec spec.init (points.map Prod.fst) s.val
  placement : Placement points
  invoke_bound : ∀ (i : Fin h.length) p id x,
    h.get i = .invoke ⟨p, id⟩ x →
    id < counts p ∨ (id = counts p ∧ s.phase p ≠ .idle)
  respond_lt : ∀ (i : Fin h.length) p id y,
    h.get i = .respond ⟨p, id⟩ y → id < counts p
  completed_has_resp : ∀ (i : Fin h.length) p id x,
    h.get i = .invoke ⟨p, id⟩ x → id < counts p →
    ∃ r : Fin h.length, i < r ∧ ObservedResponse h ⟨p, id⟩ r
  points_key : ∀ q ∈ points,
    q.1.key.id < counts q.1.key.process ∨
    (q.1.key.id = counts q.1.key.process ∧
      s.phase q.1.key.process = .responded q.1.output ∧
      q.1.response = none)
  invoked_in_h : ∀ p x, s.phase p = .invoked x →
    ∃ i : Fin h.length, h.get i = .invoke ⟨p, counts p⟩ x
  responded_in_points : ∀ p y, s.phase p = .responded y →
    ∃ q ∈ points, q.1.key = ⟨p, counts p⟩ ∧ q.1.output = y ∧ q.1.response = none

private theorem safetyInv_init {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} (hinit : canonicalInit spec s) :
    SafetyInv spec s (fun _ => 0) [] [] := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, List.nodup_nil, ?_⟩, hinit.1.symm,
    ⟨by simp, List.Pairwise.nil⟩, ?_, ?_, ?_, by simp, ?_, ?_⟩
  · intro i; exact Fin.elim0 i
  · intro r; exact Fin.elim0 r
  · intro i; exact Fin.elim0 i
  · simp
  · intro r; exact Fin.elim0 r
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro p x hp; rw [hinit.2.1 p] at hp; cases hp
  · intro p y hp; rw [hinit.2.1 p] at hp; cases hp

private theorem safety_step_invoke {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {counts : Nat → Nat}
    {h : History Inv Resp} {points : List (Placed h)}
    (inv : SafetyInv spec s counts h points)
    {p : Nat} {x : Inv} (hidle : s.phase p = .idle) :
    let e := Event.invoke ⟨p, counts p⟩ x
    let points' : List (Placed (h ++ [e])) := points.map (fun q => (widenChosen e q.1, q.2))
    let t := { s with phase := updateFn s.phase p (.invoked x) }
    SafetyInv spec t counts (h ++ [e]) points' := by
  intro e points' t
  have noKey : ∀ i : Fin h.length, (h.get i).key ≠ ⟨p, counts p⟩ := by
    intro i hk
    cases he : h.get i with
    | invoke k x' =>
      rw [he] at hk
      simp only [Event.key] at hk
      subst hk
      rcases inv.invoke_bound i p (counts p) x' he with hlt | ⟨_, hne⟩
      · omega
      · exact hne hidle
    | respond k y' =>
      rw [he] at hk
      simp only [Event.key] at hk
      subst hk
      have hlt := inv.respond_lt i p (counts p) y' he
      omega
  have hwf' : WellFormed (h ++ [e]) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hk ht
      rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl <;>
        rcases fin_append_singleton_cases j with ⟨j', rfl⟩ | rfl
      · rw [get_append_singleton_left, get_append_singleton_left] at hk ht
        exact congrArg widenFin (inv.selection.1.1 i' j' hk ht)
      · rw [get_append_singleton_left, get_append_singleton_right] at hk
        exact (noKey i' hk).elim
      · rw [get_append_singleton_right, get_append_singleton_left] at hk
        exact (noKey j' hk.symm).elim
      · rfl
    · intro r hr
      rcases fin_append_singleton_cases r with ⟨r', rfl⟩ | rfl
      · rw [get_append_singleton_left] at hr
        obtain ⟨i', hi', hk, ht⟩ := inv.selection.1.2.1 r' hr
        refine ⟨widenFin i', hi', ?_, ?_⟩
        · simpa only [get_append_singleton_left] using hk
        · simpa only [get_append_singleton_left] using ht
      · rw [get_append_singleton_right] at hr
        cases hr
    · intro i j ⟨hij, hi, hj, hproc⟩
      rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl <;>
        rcases fin_append_singleton_cases j with ⟨j', rfl⟩ | rfl
      · simp only [get_append_singleton_left] at hi hj hproc
        obtain ⟨r', hr1, hr2, hobs⟩ := inv.selection.1.2.2 i' j' ⟨hij, hi, hj, hproc⟩
        refine ⟨widenFin r', hr1, hr2, ?_⟩
        simpa only [ObservedResponse, get_append_singleton_left] using hobs
      · simp only [get_append_singleton_left, get_append_singleton_right] at hi hj hproc
        cases he : h.get i' with
        | respond _ _ => rw [he] at hi; cases hi
        | invoke k x' =>
          rw [he] at hproc
          simp only [Event.key, e] at hproc
          rcases k with ⟨q, id⟩
          simp only at hproc
          subst hproc
          have hid : id < counts q := by
            rcases inv.invoke_bound i' q id x' he with hlt | ⟨_, hne⟩
            · exact hlt
            · exact (hne hidle).elim
          obtain ⟨r', hr', hobs⟩ := inv.completed_has_resp i' q id x' he hid
          refine ⟨widenFin r', hr', r'.isLt, ?_⟩
          simpa only [ObservedResponse, get_append_singleton_left, he, Event.key] using hobs
      · have : h.length < j'.val := hij
        have := j'.isLt
        omega
      · exact (Nat.lt_irrefl h.length hij).elim
  have hvalid' : ∀ a ∈ points'.map Prod.fst, a.Valid := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    have hv := inv.selection.2.1 q₀.1 (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩)
    refine ⟨?_, ?_⟩
    · simpa only [widenChosen, get_append_singleton_left] using hv.1
    · have hrep := hv.2
      cases hr : q₀.1.response with
      | none =>
        rw [hr] at hrep
        simp only [widenChosen, hr, Option.map_none]
        intro r hobs
        rcases fin_append_singleton_cases r with ⟨r', rfl⟩ | rfl
        · exact hrep r' (by simpa only [ObservedResponse, get_append_singleton_left] using hobs)
        · rw [ObservedResponse, get_append_singleton_right] at hobs
          cases hobs.2
      | some r₀ =>
        rw [hr] at hrep
        simp only [widenChosen, hr, Option.map_some]
        exact ⟨hrep.1, by simpa only [get_append_singleton_left] using hrep.2⟩
  have hnodup' : ((points'.map Prod.fst).map Chosen.invocation).Nodup := by
    have hmap : (points'.map Prod.fst).map Chosen.invocation =
        ((points.map Prod.fst).map Chosen.invocation).map (widenFin (e := e)) := by
      simp [points', widenChosen, List.map_map]
    rw [hmap]
    exact nodup_map_of_injective (fun _ _ => widenFin_inj) inv.selection.2.2.1
  have hcovers' : ∀ r : Fin (h ++ [e]).length, ((h ++ [e]).get r).isInvocation = false →
      some r ∈ (points'.map Prod.fst).map Chosen.response := by
    intro r hr
    rcases fin_append_singleton_cases r with ⟨r', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hr
      obtain ⟨a, ha, hresp⟩ := List.mem_map.mp (inv.selection.2.2.2 r' hr)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      refine List.mem_map.mpr ⟨widenChosen e q.1,
        List.mem_map.mpr ⟨(widenChosen e q.1, q.2),
          List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
      simp [widenChosen, hresp]
    · rw [get_append_singleton_right] at hr
      cases hr
  have hreplay' : ReplayTo spec spec.init (points'.map Prod.fst) t.val := by
    apply replayTo_transport _ inv.replay
    simp [points', widenChosen, List.map_map]
  have hplace' : Placement points' := by
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      have hw := inv.placement.1 q₀ hq₀
      refine ⟨hw.1, ?_⟩
      cases hr : q₀.1.response with
      | none =>
        have hup : q₀.2 ≤ h.length := by simpa [Chosen.upper, hr] using hw.2
        simp [Chosen.upper, widenChosen, hr]
        omega
      | some r₀ =>
        simpa [Chosen.upper, widenChosen, widenFin, hr] using hw.2
    · rw [List.pairwise_map]
      exact inv.placement.2
  refine ⟨⟨hwf', hvalid', hnodup', hcovers'⟩, hreplay', hplace', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i q id x' hi
    rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hi
      rcases inv.invoke_bound i' q id x' hi with hlt | ⟨hid, hne⟩
      · exact Or.inl hlt
      · have hqp : q ≠ p := fun heq => hne (heq ▸ hidle)
        exact Or.inr ⟨hid, by simpa [t, updateFn_other _ _ _ _ hqp] using hne⟩
    · rw [get_append_singleton_right] at hi
      have hk := Key.mk.inj (Event.invoke.inj hi).1
      rcases hk with ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, by simp [t]⟩
  · intro i q id y hi
    rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hi
      exact inv.respond_lt i' q id y hi
    · rw [get_append_singleton_right] at hi
      simp [e] at hi
  · intro i q id x' hi hid
    rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hi
      obtain ⟨r', hr', hobs⟩ := inv.completed_has_resp i' q id x' hi hid
      exact ⟨widenFin r', hr', by simpa only [ObservedResponse, get_append_singleton_left] using hobs⟩
    · rw [get_append_singleton_right] at hi
      have hk := Key.mk.inj (Event.invoke.inj hi).1
      rcases hk with ⟨rfl, rfl⟩
      omega
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rcases inv.points_key q₀ hq₀ with hlt | ⟨hid, hph, hresp⟩
    · exact Or.inl hlt
    · have hne : q₀.1.key.process ≠ p := by
        intro heq
        rw [heq, hidle] at hph
        cases hph
      exact Or.inr ⟨hid, by simpa [t, widenChosen, updateFn_other _ _ _ _ hne] using hph,
        by simp [widenChosen, hresp]⟩
  · intro q x' hph
    by_cases hqp : q = p
    · subst hqp
      simp only [t, updateFn_same, PortPhase.invoked.injEq] at hph
      subst hph
      exact ⟨lastFin h e, get_append_singleton_right h e⟩
    · simp only [t, updateFn_other _ _ _ _ hqp] at hph
      obtain ⟨i', hi'⟩ := inv.invoked_in_h q x' hph
      exact ⟨widenFin i', (get_append_singleton_left i').trans hi'⟩
  · intro q y hph
    by_cases hqp : q = p
    · subst hqp
      simp [t] at hph
    · simp only [t, updateFn_other _ _ _ _ hqp] at hph
      obtain ⟨q₀, hq₀, hk, hout, hresp⟩ := inv.responded_in_points q y hph
      exact ⟨(widenChosen e q₀.1, q₀.2), List.mem_map.mpr ⟨q₀, hq₀, rfl⟩,
        hk, hout, by simp [widenChosen, hresp]⟩

private theorem safety_step_perform {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {counts : Nat → Nat}
    {h : History Inv Resp} {points : List (Placed h)}
    (inv : SafetyInv spec s counts h points)
    {p : Nat} {x : Inv} {y : Resp} {nextVal : Val}
    (hphase : s.phase p = .invoked x) (happly : spec.apply s.val x = (y, nextVal)) :
    let t := { s with val := nextVal, phase := updateFn s.phase p (.responded y) }
    ∃ newOp : Chosen h,
      newOp.key = ⟨p, counts p⟩ ∧
      SafetyInv spec t counts h (points ++ [(newOp, h.length)]) := by
  intro t
  obtain ⟨invIdx, hinvIdx⟩ := inv.invoked_in_h p x hphase
  let newOp : Chosen h := ⟨⟨p, counts p⟩, x, y, invIdx, none⟩
  refine ⟨newOp, rfl, ?_⟩
  have hvalidNew : newOp.Valid := by
    refine ⟨hinvIdx, ?_⟩
    intro r hobs
    cases hr : h.get r with
    | invoke _ _ => rw [ObservedResponse, hr] at hobs; cases hobs.2
    | respond k y' =>
      rw [ObservedResponse, hr] at hobs
      have hk : k = ⟨p, counts p⟩ := hobs.1
      subst hk
      have hlt := inv.respond_lt r p (counts p) y' hr
      omega
  have hnotMem : invIdx ∉ (points.map Prod.fst).map Chosen.invocation := by
    intro hmem
    obtain ⟨a, ha, hidx⟩ := List.mem_map.mp hmem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    have hqValid := inv.selection.2.1 q.1 ha
    have hk : q.1.key = ⟨p, counts p⟩ := by
      have heq := hqValid.1.symm.trans (hidx ▸ hinvIdx)
      exact (Event.invoke.inj heq).1
    rcases inv.points_key q hq with hlt | ⟨_, hph, _⟩
    · simp [hk] at hlt
    · rw [hk, hphase] at hph; cases hph
  have hsel' : Selection h ((points ++ [(newOp, h.length)]).map Prod.fst) := by
    refine ⟨inv.selection.1, ?_, ?_, ?_⟩
    · intro a ha
      rw [List.map_append] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact inv.selection.2.1 a ha
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
        subst ha
        exact hvalidNew
    · rw [List.map_append, List.map_append]
      exact nodup_append_singleton inv.selection.2.2.1 hnotMem
    · intro r hr
      rw [List.map_append, List.map_append]
      exact List.mem_append.mpr (Or.inl (inv.selection.2.2.2 r hr))
  have hreplay' : ReplayTo spec spec.init ((points ++ [(newOp, h.length)]).map Prod.fst) t.val := by
    rw [List.map_append]
    exact replayTo_append_singleton inv.replay happly
  have hplace' : Placement (points ++ [(newOp, h.length)]) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact inv.placement.1 q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨invIdx.isLt, Nat.le_refl _⟩
    · exact pairwise_append_singleton inv.placement.2 (fun q hq =>
        Nat.le_trans (inv.placement.1 q hq).2 (upper_le_length q.1))
  refine ⟨hsel', hreplay', hplace', ?_, inv.respond_lt, inv.completed_has_resp, ?_, ?_, ?_⟩
  · intro i q id x' hi
    rcases inv.invoke_bound i q id x' hi with hlt | ⟨hid, hne⟩
    · exact Or.inl hlt
    · by_cases hqp : q = p
      · subst hqp; exact Or.inr ⟨hid, by simp [t]⟩
      · exact Or.inr ⟨hid, by simpa [t, updateFn_other _ _ _ _ hqp] using hne⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases inv.points_key q hq with hlt | ⟨hid, hph, hresp⟩
      · exact Or.inl hlt
      · have hne : q.1.key.process ≠ p := by
          intro heq
          rw [heq, hphase] at hph
          cases hph
        exact Or.inr ⟨hid, by simpa [t, updateFn_other _ _ _ _ hne] using hph, hresp⟩
    · simp only [List.mem_singleton] at hq
      subst hq
      exact Or.inr ⟨rfl, by simp [t, newOp], rfl⟩
  · intro q x' hph
    by_cases hqp : q = p
    · subst hqp; simp [t] at hph
    · simp only [t, updateFn_other _ _ _ _ hqp] at hph
      exact inv.invoked_in_h q x' hph
  · intro q y' hph
    by_cases hqp : q = p
    · subst hqp
      simp only [t, updateFn_same, PortPhase.responded.injEq] at hph
      subst hph
      exact ⟨(newOp, h.length), List.mem_append.mpr (Or.inr (by simp)), rfl, rfl, rfl⟩
    · simp only [t, updateFn_other _ _ _ _ hqp] at hph
      obtain ⟨q₀, hq₀, hk, hout, hresp⟩ := inv.responded_in_points q y' hph
      exact ⟨q₀, List.mem_append.mpr (Or.inl hq₀), hk, hout, hresp⟩

private theorem safety_step_respond {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {counts : Nat → Nat}
    {h : History Inv Resp} {points : List (Placed h)}
    (inv : SafetyInv spec s counts h points)
    {p : Nat} {y : Resp} (hphase : s.phase p = .responded y) :
    let e := Event.respond ⟨p, counts p⟩ y
    let points' : List (Placed (h ++ [e])) :=
      points.map (fun q => (patchChosen p (counts p) y q.1, q.2))
    let t := { s with phase := updateFn s.phase p .idle }
    let counts' := updateFn counts p (counts p + 1)
    SafetyInv spec t counts' (h ++ [e]) points' := by
  intro e points' t counts'
  obtain ⟨q₀, hq₀, hq₀Key, hq₀Out, _⟩ := inv.responded_in_points p y hphase
  have hq₀Valid : q₀.1.Valid := inv.selection.2.1 q₀.1 (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩)
  have noResp : ∀ i : Fin h.length, ¬ ObservedResponse h ⟨p, counts p⟩ i := by
    intro i hobs
    cases hi : h.get i with
    | invoke _ _ => rw [ObservedResponse, hi] at hobs; cases hobs.2
    | respond k y' =>
      rw [ObservedResponse, hi] at hobs
      have hk : k = ⟨p, counts p⟩ := hobs.1
      subst hk
      have hlt := inv.respond_lt i p (counts p) y' hi
      omega
  have hwf' : WellFormed (h ++ [e]) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hk ht
      rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl <;>
        rcases fin_append_singleton_cases j with ⟨j', rfl⟩ | rfl
      · rw [get_append_singleton_left, get_append_singleton_left] at hk ht
        exact congrArg widenFin (inv.selection.1.1 i' j' hk ht)
      · rw [get_append_singleton_left, get_append_singleton_right] at hk ht
        exact (noResp i' ⟨hk, ht⟩).elim
      · rw [get_append_singleton_right, get_append_singleton_left] at hk ht
        exact (noResp j' ⟨hk.symm, ht.symm⟩).elim
      · rfl
    · intro r hr
      rcases fin_append_singleton_cases r with ⟨r', rfl⟩ | rfl
      · rw [get_append_singleton_left] at hr
        obtain ⟨i', hi', hk, ht⟩ := inv.selection.1.2.1 r' hr
        refine ⟨widenFin i', hi', ?_, ?_⟩
        · simpa only [get_append_singleton_left] using hk
        · simpa only [get_append_singleton_left] using ht
      · refine ⟨widenFin q₀.1.invocation, q₀.1.invocation.isLt, ?_, ?_⟩
        · rw [get_append_singleton_left, get_append_singleton_right, hq₀Valid.1, hq₀Key]
          rfl
        · rw [get_append_singleton_left, hq₀Valid.1]
          rfl
    · intro i j ⟨hij, hi, hj, hproc⟩
      rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl
      · rcases fin_append_singleton_cases j with ⟨j', rfl⟩ | rfl
        · simp only [get_append_singleton_left] at hi hj hproc
          obtain ⟨r', hr1, hr2, hobs⟩ := inv.selection.1.2.2 i' j' ⟨hij, hi, hj, hproc⟩
          exact ⟨widenFin r', hr1, hr2,
            by simpa only [ObservedResponse, get_append_singleton_left] using hobs⟩
        · rw [get_append_singleton_right] at hj; cases hj
      · rw [get_append_singleton_right] at hi; simp [e, Event.isInvocation] at hi
  have hvalid' : ∀ a ∈ points'.map Prod.fst, a.Valid := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hq
    have hv := inv.selection.2.1 q₁.1 (List.mem_map.mpr ⟨q₁, hq₁, rfl⟩)
    refine ⟨?_, ?_⟩
    · simpa only [patchChosen, get_append_singleton_left] using hv.1
    · by_cases hkey : q₁.1.key = ⟨p, counts p⟩
      · have hout : q₁.1.output = y := by
          rcases inv.points_key q₁ hq₁ with hlt | ⟨_, hph, _⟩
          · simp [hkey] at hlt
          · rw [hkey, hphase] at hph
            exact (PortPhase.responded.inj hph).symm
        simp only [patchChosen, hkey, ↓reduceIte]
        refine ⟨q₁.1.invocation.isLt, ?_⟩
        rw [get_append_singleton_right, hout]
      · simp only [patchChosen, hkey, ↓reduceIte]
        have hrep := hv.2
        cases hr : q₁.1.response with
        | none =>
          rw [hr] at hrep
          simp only [Option.map_none]
          intro r hobs
          rcases fin_append_singleton_cases r with ⟨r', rfl⟩ | rfl
          · exact hrep r' (by simpa only [ObservedResponse, get_append_singleton_left] using hobs)
          · rw [ObservedResponse, get_append_singleton_right] at hobs
            exact hkey hobs.1.symm
        | some r₁ =>
          rw [hr] at hrep
          simp only [Option.map_some]
          exact ⟨hrep.1, by simpa only [get_append_singleton_left] using hrep.2⟩
  have hnodup' : ((points'.map Prod.fst).map Chosen.invocation).Nodup := by
    have hmap : (points'.map Prod.fst).map Chosen.invocation =
        ((points.map Prod.fst).map Chosen.invocation).map (widenFin (e := e)) := by
      simp [points', patchChosen, List.map_map]
    rw [hmap]
    exact nodup_map_of_injective (fun _ _ => widenFin_inj) inv.selection.2.2.1
  have hcovers' : ∀ r : Fin (h ++ [e]).length, ((h ++ [e]).get r).isInvocation = false →
      some r ∈ (points'.map Prod.fst).map Chosen.response := by
    intro r hr
    rcases fin_append_singleton_cases r with ⟨r', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hr
      obtain ⟨a, ha, hresp⟩ := List.mem_map.mp (inv.selection.2.2.2 r' hr)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      have hqv := inv.selection.2.1 q.1 ha
      have hne : q.1.key ≠ ⟨p, counts p⟩ := by
        intro hkey
        have hrep := hqv.2
        rw [hresp] at hrep
        exact noResp r' (by rw [ObservedResponse, hrep.2, hkey]; exact ⟨rfl, rfl⟩)
      refine List.mem_map.mpr ⟨patchChosen p (counts p) y q.1,
        List.mem_map.mpr ⟨(patchChosen p (counts p) y q.1, q.2),
          List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
      simp [patchChosen, hne, hresp]
    · refine List.mem_map.mpr ⟨patchChosen p (counts p) y q₀.1,
        List.mem_map.mpr ⟨(patchChosen p (counts p) y q₀.1, q₀.2),
          List.mem_map.mpr ⟨q₀, hq₀, rfl⟩, rfl⟩, ?_⟩
      simp [patchChosen, hq₀Key, e]
  have hreplay' : ReplayTo spec spec.init (points'.map Prod.fst) t.val := by
    apply replayTo_transport _ inv.replay
    simp [points', patchChosen, List.map_map]
  have hplace' : Placement points' := by
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hq
      have hw := inv.placement.1 q₁ hq₁
      refine ⟨hw.1, ?_⟩
      by_cases hkey : q₁.1.key = ⟨p, counts p⟩
      · have hle : q₁.2 ≤ h.length := Nat.le_trans hw.2 (upper_le_length q₁.1)
        simpa [Chosen.upper, patchChosen, hkey, lastFin] using hle
      · cases hr : q₁.1.response with
        | none =>
          have hup : q₁.2 ≤ h.length := by simpa [Chosen.upper, hr] using hw.2
          simp [Chosen.upper, patchChosen, hkey, hr]
          omega
        | some r₁ =>
          simpa [Chosen.upper, patchChosen, widenFin, hkey, hr] using hw.2
    · rw [List.pairwise_map]
      exact inv.placement.2
  refine ⟨⟨hwf', hvalid', hnodup', hcovers'⟩, hreplay', hplace', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i q id x' hi
    rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hi
      rcases inv.invoke_bound i' q id x' hi with hlt | ⟨hid, hne⟩
      · by_cases hqp : q = p
        · subst hqp; exact Or.inl (by simp [counts']; omega)
        · exact Or.inl (by simpa [counts', updateFn_other _ _ _ _ hqp] using hlt)
      · by_cases hqp : q = p
        · subst hqp; exact Or.inl (by simp [counts']; omega)
        · exact Or.inr ⟨by simpa [counts', updateFn_other _ _ _ _ hqp] using hid,
            by simpa [t, updateFn_other _ _ _ _ hqp] using hne⟩
    · rw [get_append_singleton_right] at hi; simp [e] at hi
  · intro i q id y' hi
    rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hi
      have hlt := inv.respond_lt i' q id y' hi
      by_cases hqp : q = p
      · subst hqp; simp [counts']; omega
      · simpa [counts', updateFn_other _ _ _ _ hqp] using hlt
    · rw [get_append_singleton_right] at hi
      have hk := Key.mk.inj (Event.respond.inj hi).1
      rcases hk with ⟨rfl, rfl⟩
      simp [counts']
  · intro i q id x' hi hid
    rcases fin_append_singleton_cases i with ⟨i', rfl⟩ | rfl
    · rw [get_append_singleton_left] at hi
      by_cases hqp : q = p
      · subst hqp
        simp only [counts', updateFn_same] at hid
        by_cases hlt : id < counts q
        · obtain ⟨r', hr', hobs⟩ := inv.completed_has_resp i' q id x' hi hlt
          exact ⟨widenFin r', hr', by simpa only [ObservedResponse, get_append_singleton_left] using hobs⟩
        · have heq : id = counts q := by omega
          subst heq
          exact ⟨lastFin h e, i'.isLt, by rw [ObservedResponse, get_append_singleton_right]; exact ⟨rfl, rfl⟩⟩
      · simp only [counts', updateFn_other _ _ _ _ hqp] at hid
        obtain ⟨r', hr', hobs⟩ := inv.completed_has_resp i' q id x' hi hid
        exact ⟨widenFin r', hr', by simpa only [ObservedResponse, get_append_singleton_left] using hobs⟩
    · rw [get_append_singleton_right] at hi; simp [e] at hi
  · intro q hq
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hq
    rcases inv.points_key q₁ hq₁ with hlt | ⟨hid, hph, hresp⟩
    · by_cases hqp : q₁.1.key.process = p
      · exact Or.inl (by simp [patchChosen, counts', hqp]; simp [hqp] at *; omega)
      · exact Or.inl (by simpa [patchChosen, counts', updateFn_other _ _ _ _ hqp] using hlt)
    · by_cases hqp : q₁.1.key.process = p
      · exact Or.inl (by simp [patchChosen, counts', hqp]; simp [hqp] at *; omega)
      · have hneKey : q₁.1.key ≠ ⟨p, counts p⟩ := fun heq => hqp (congrArg Key.process heq)
        exact Or.inr ⟨by simpa [patchChosen, counts', updateFn_other _ _ _ _ hqp] using hid,
          by simpa [patchChosen, t, updateFn_other _ _ _ _ hqp] using hph,
          by simp [patchChosen, hneKey, hresp]⟩
  · intro q x' hph
    by_cases hqp : q = p
    · subst hqp; simp [t] at hph
    · simp only [t, updateFn_other _ _ _ _ hqp] at hph
      obtain ⟨i', hi'⟩ := inv.invoked_in_h q x' hph
      exact ⟨widenFin i',
        by simpa [counts', updateFn_other _ _ _ _ hqp] using (get_append_singleton_left i').trans hi'⟩
  · intro q y' hph
    by_cases hqp : q = p
    · subst hqp; simp [t] at hph
    · simp only [t, updateFn_other _ _ _ _ hqp] at hph
      obtain ⟨q₁, hq₁, hk, hout, hresp⟩ := inv.responded_in_points q y' hph
      have hneKey : q₁.1.key ≠ ⟨p, counts p⟩ := by
        rw [hk]
        intro heq
        exact hqp (congrArg Key.process heq)
      exact ⟨(patchChosen p (counts p) y q₁.1, q₁.2), List.mem_map.mpr ⟨q₁, hq₁, rfl⟩,
        by simpa [patchChosen, counts', updateFn_other _ _ _ _ hqp] using hk,
        hout, by simp [patchChosen, hneKey, hresp]⟩

private theorem safety_cast {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {counts : Nat → Nat}
    {h₁ h₂ : History Inv Resp} (heq : h₁ = h₂) {points : List (Placed h₁)}
    (inv : SafetyInv spec s counts h₁ points)
    {cuts : List (Nat × Nat)}
    (hcuts : points.map (fun q => (q.1.key.process, q.2)) = cuts) :
    ∃ points' : List (Placed h₂),
      SafetyInv spec s counts h₂ points' ∧
      points'.map (fun q => (q.1.key.process, q.2)) = cuts := by
  subst heq
  exact ⟨points, inv, hcuts⟩

private theorem safety_extend {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {as : List (CanonicalAction Inv Resp)}
    (run : Execution (canonicalAutomaton spec) s as t) :
    ∀ {counts : Nat → Nat} {active halted : Nat → Bool},
      (∀ p, active p = false ↔ s.phase p = .idle) →
      (∀ p, halted p = s.stopped p) →
      WellFormedInputsFrom active halted as →
      ∀ {h : History Inv Resp} {points : List (Placed h)},
        SafetyInv spec s counts h points →
        ∃ points' : List (Placed (h ++ historyFrom counts as)),
          SafetyInv spec t (countsAfter counts as) (h ++ historyFrom counts as) points' ∧
          points'.map (fun q => (q.1.key.process, q.2)) =
            points.map (fun q => (q.1.key.process, q.2)) ++ performCutsFrom h.length as := by
  induction run with
  | nil s =>
    intro counts active halted _ _ _ h points inv
    exact safety_cast (List.append_nil h).symm inv (by simp [performCutsFrom])
  | @cons s u t a rest hstep _ ih =>
    intro counts active halted hActive hHalted wfIn h points inv
    cases hstep with
    | @invoke_ok p x _ hidle =>
      obtain ⟨_, _, wfRest⟩ := wfIn
      have inv1 := safety_step_invoke (x := x) inv hidle
      have hAct1 : ∀ q, updateFn active p true q = false ↔
          ({ s with phase := updateFn s.phase p (.invoked x) } :
            CanonicalState Val Inv Resp).phase q = .idle := by
        intro q
        by_cases hqp : q = p
        · subst hqp; simp
        · simpa [updateFn_other _ _ _ _ hqp] using hActive q
      obtain ⟨points', inv', hcuts'⟩ := ih hAct1 hHalted wfRest inv1
      have hEq : (h ++ [.invoke ⟨p, counts p⟩ x]) ++ historyFrom counts rest =
          h ++ historyFrom counts (.invoke p x :: rest) := by
        simp [historyFrom, List.append_assoc]
      have hMap1 : (points.map (fun q => (widenChosen (.invoke ⟨p, counts p⟩ x) q.1, q.2))).map
          (fun q => (q.1.key.process, q.2)) = points.map (fun q => (q.1.key.process, q.2)) := by
        simp [widenChosen, List.map_map]
      have hLen1 : (h ++ [Event.invoke ⟨p, counts p⟩ x]).length = h.length + 1 := by simp
      rw [hMap1, hLen1] at hcuts'
      exact safety_cast hEq inv' (by simpa [performCutsFrom] using hcuts')
    | @invoke_ignore p x hbad =>
      obtain ⟨hact, hhalt, _⟩ := wfIn
      have hidle : s.phase p = .idle := (hActive p).mp hact
      have hstop : s.stopped p = false := (hHalted p).symm.trans hhalt
      rcases hbad with htrue | hne
      · rw [hstop] at htrue; cases htrue
      · exact (hne hidle).elim
    | @stop p =>
      have hHalt1 : ∀ q, updateFn halted p true q =
          ({ s with stopped := updateFn s.stopped p true } :
            CanonicalState Val Inv Resp).stopped q := by
        intro q
        by_cases hqp : q = p
        · subst hqp; simp
        · simpa [updateFn_other _ _ _ _ hqp] using hHalted q
      exact ih hActive hHalt1 wfIn (by cases inv; constructor <;> assumption)
    | @perform p x y nextVal _ hphase happly =>
      obtain ⟨newOp, hKey, inv1⟩ := safety_step_perform inv hphase happly
      have hAct1 : ∀ q, active q = false ↔
          ({ s with val := nextVal, phase := updateFn s.phase p (.responded y) } :
            CanonicalState Val Inv Resp).phase q = .idle := by
        intro q
        by_cases hqp : q = p
        · subst hqp
          constructor
          · intro ha
            have hi := (hActive q).mp ha
            rw [hphase] at hi
            cases hi
          · intro h; simp at h
        · simpa [updateFn_other _ _ _ _ hqp] using hActive q
      obtain ⟨points', inv', hcuts'⟩ := ih hAct1 hHalted wfIn inv1
      have hMap1 : (points ++ [(newOp, h.length)]).map (fun q => (q.1.key.process, q.2)) =
          points.map (fun q => (q.1.key.process, q.2)) ++ [(p, h.length)] := by
        simp [hKey]
      rw [hMap1, List.append_assoc] at hcuts'
      exact ⟨points', inv', by exact hcuts'⟩
    | @respond p y _ hphase =>
      have inv1 := safety_step_respond inv hphase
      have hAct1 : ∀ q, updateFn active p false q = false ↔
          ({ s with phase := updateFn s.phase p .idle } :
            CanonicalState Val Inv Resp).phase q = .idle := by
        intro q
        by_cases hqp : q = p
        · subst hqp; simp
        · simpa [updateFn_other _ _ _ _ hqp] using hActive q
      obtain ⟨points', inv', hcuts'⟩ := ih hAct1 hHalted wfIn inv1
      have hEq : (h ++ [.respond ⟨p, counts p⟩ y]) ++
            historyFrom (updateFn counts p (counts p + 1)) rest =
          h ++ historyFrom counts (.respond p y :: rest) := by
        simp [historyFrom, List.append_assoc]
      have hMap1 : (points.map (fun q => (patchChosen p (counts p) y q.1, q.2))).map
          (fun q => (q.1.key.process, q.2)) = points.map (fun q => (q.1.key.process, q.2)) := by
        simp [patchChosen, List.map_map]
      have hLen1 : (h ++ [Event.respond ⟨p, counts p⟩ y]).length = h.length + 1 := by simp
      rw [hMap1, hLen1] at hcuts'
      exact safety_cast hEq inv' (by simpa [performCutsFrom] using hcuts')
    | dummy =>
      exact ih hActive hHalted wfIn inv

/-- Finite safety of the canonical atomic object: every well-formed finite
initial execution yields an `IntervalWitness` whose serialization cuts are the
exact history lengths at the internal `perform` steps and whose sequential
replay ends at the execution's final shared value. -/
theorem finite_safety {spec : VariableType Val Inv Resp}
    {s₀ sFinal : CanonicalState Val Inv Resp} {as : List (CanonicalAction Inv Resp)}
    (run : InitialExecution (canonicalAutomaton spec) s₀ as sFinal)
    (wfIn : WellFormedInputs as) :
    ∃ points : List (Placed (actionHistory as)),
      IntervalWitness (DeterministicStep spec.apply) spec.init (actionHistory as) points ∧
      ReplayTo spec spec.init (points.map Prod.fst) sFinal.val ∧
      points.map (fun q => (q.1.key.process, q.2)) = performCutsFrom 0 as := by
  have hActive : ∀ p, (fun _ => false) p = false ↔ s₀.phase p = .idle := fun p =>
    ⟨fun _ => run.1.2.1 p, fun _ => rfl⟩
  have hHalted : ∀ p, (fun _ => false) p = s₀.stopped p := fun p => (run.1.2.2 p).symm
  obtain ⟨points, inv, hcuts⟩ := safety_extend run.2 hActive hHalted wfIn (safetyInv_init run.1)
  exact ⟨points, ⟨inv.selection, replayTo_to_replay inv.replay, inv.placement⟩,
    inv.replay, hcuts⟩

/-- Finite linearizability of the canonical atomic object (via `interval_sound`). -/
theorem finite_linearizable {spec : VariableType Val Inv Resp}
    {s₀ sFinal : CanonicalState Val Inv Resp} {as : List (CanonicalAction Inv Resp)}
    (run : InitialExecution (canonicalAutomaton spec) s₀ as sFinal)
    (wfIn : WellFormedInputs as) :
    ∃ ops : List (Chosen (actionHistory as)),
      Linearization (DeterministicStep spec.apply) spec.init (actionHistory as) ops := by
  obtain ⟨points, hw, _, _⟩ := finite_safety run wfIn
  exact ⟨points.map Prod.fst, interval_sound hw⟩

/-! ## 4. Infinite Executions, Infinite Safety, and Wait-Free Liveness -/

/-- An infinite execution of an I/O automaton starting from an initial state. -/
structure InfiniteExecution (A : Automaton S Act) where
  state : Nat → S
  action : Nat → Act
  init : A.initial (state 0)
  step : ∀ n, A.step (state n) (action n) (state (n + 1))

/-- Contiguous slice of `len` actions starting at index `start`. -/
def InfiniteExecution.sliceActions {A : Automaton S Act}
    (exec : InfiniteExecution A) (start : Nat) : Nat → List Act
  | 0 => []
  | len + 1 => exec.action start :: exec.sliceActions (start + 1) len

/-- The first `n` actions of an infinite execution. -/
def InfiniteExecution.prefixActions {A : Automaton S Act}
    (exec : InfiniteExecution A) (n : Nat) : List Act :=
  exec.sliceActions 0 n

theorem InfiniteExecution.slice_execution {A : Automaton S Act}
    (exec : InfiniteExecution A) (start len : Nat) :
    Execution A (exec.state start) (exec.sliceActions start len) (exec.state (start + len)) := by
  induction len generalizing start with
  | zero => exact .nil _
  | succ len ih =>
    have h := Execution.cons (exec.step start) (ih (start + 1))
    rw [show start + 1 + len = start + (len + 1) by omega] at h
    exact h

theorem InfiniteExecution.prefix_execution {A : Automaton S Act}
    (exec : InfiniteExecution A) (n : Nat) :
    InitialExecution A (exec.state 0) (exec.prefixActions n) (exec.state n) := by
  refine ⟨exec.init, ?_⟩
  simpa [InfiniteExecution.prefixActions] using exec.slice_execution 0 n

theorem InfiniteExecution.sliceActions_append {A : Automaton S Act}
    (exec : InfiniteExecution A) (start len₁ len₂ : Nat) :
    exec.sliceActions start (len₁ + len₂) =
      exec.sliceActions start len₁ ++ exec.sliceActions (start + len₁) len₂ := by
  induction len₁ generalizing start with
  | zero => simp [InfiniteExecution.sliceActions]
  | succ len₁ ih =>
    simp only [Nat.succ_add, InfiniteExecution.sliceActions, List.cons_append]
    rw [ih (start + 1), show start + 1 + len₁ = start + (len₁ + 1) by omega]

theorem InfiniteExecution.prefixActions_succ {A : Automaton S Act}
    (exec : InfiniteExecution A) (n : Nat) :
    exec.prefixActions (n + 1) = exec.prefixActions n ++ [exec.action n] := by
  simpa [InfiniteExecution.prefixActions, InfiniteExecution.sliceActions] using
    exec.sliceActions_append 0 n 1

/-- Well-formed external client usage on an infinite execution. -/
def WellFormedInfiniteInputs {spec : VariableType Val Inv Resp}
    (exec : InfiniteExecution (canonicalAutomaton spec)) : Prop :=
  ∀ n, WellFormedInputs (exec.prefixActions n)

/-- Every finite prefix of a well-formed infinite canonical execution is atomic. -/
theorem infinite_prefix_safety {spec : VariableType Val Inv Resp}
    {exec : InfiniteExecution (canonicalAutomaton spec)}
    (wfIn : WellFormedInfiniteInputs exec) (n : Nat) :
    ∃ points : List (Placed (actionHistory (exec.prefixActions n))),
      IntervalWitness (DeterministicStep spec.apply) spec.init
        (actionHistory (exec.prefixActions n)) points := by
  obtain ⟨points, hw, _, _⟩ := finite_safety (exec.prefix_execution n) (wfIn n)
  exact ⟨points, hw⟩

/-- An infinite execution realizes a history stream if every finite prefix of the
stream appears as a prefix of the history of some finite execution prefix. -/
def RealizesHistoryStream {spec : VariableType Val Inv Resp}
    (exec : InfiniteExecution (canonicalAutomaton spec))
    (stream : Nat → Event Inv Resp) : Prop :=
  ∀ k, ∃ n, (actionHistory (exec.prefixActions n)).take k = streamPrefix stream k

/-- Infinite safety via `AtomicHistorySafety`: any history stream realized by a
well-formed infinite canonical execution admits a stream-wide
`InfiniteIntervalWitness`. -/
theorem infinite_safety {spec : VariableType Val Inv Resp}
    {exec : InfiniteExecution (canonicalAutomaton spec)}
    {stream : Nat → Event Inv Resp}
    (wfIn : WellFormedInfiniteInputs exec)
    (hStream : RealizesHistoryStream exec stream) :
    Nonempty (InfiniteIntervalWitness spec.apply spec.init stream) := by
  apply infiniteIntervalWitness_of_prefixes
  intro k
  obtain ⟨n, hn⟩ := hStream k
  obtain ⟨points, hw, _, _⟩ := finite_safety (exec.prefix_execution n) (wfIn n)
  obtain ⟨prefPoints, hpw⟩ := intervalWitness_take hw k
  rw [← hn]
  exact ⟨prefPoints, hpw⟩

/-- Port `p`'s single locally controlled task: `perform p`, `respond p _`, and `dummy p`. -/
def inPortTask (p : Nat) : CanonicalAction Inv Resp → Prop
  | .perform q => q = p
  | .respond q _ => q = p
  | .dummy q => q = p
  | .invoke .. => False
  | .stop .. => False

/-- Port `p`'s task is enabled in state `s` when some action in `inPortTask p`
has a valid outgoing transition. -/
def TaskEnabled (spec : VariableType Val Inv Resp) (p : Nat)
    (s : CanonicalState Val Inv Resp) : Prop :=
  ∃ a t, inPortTask p a ∧ (canonicalAutomaton spec).step s a t

/-- Weak task fairness for the canonical atomic object: if port `p`'s task is
continuously enabled from step `k` onward, then some action in port `p`'s task
executes at some step `m ≥ k`. -/
def WeaklyFair (spec : VariableType Val Inv Resp)
    (exec : InfiniteExecution (canonicalAutomaton spec)) : Prop :=
  ∀ p k, (∀ m, k ≤ m → TaskEnabled spec p (exec.state m)) →
    ∃ m, k ≤ m ∧ inPortTask p (exec.action m)

/-- Port `p` never receives a `stop` input during `exec`. -/
def PortNeverStops {spec : VariableType Val Inv Resp}
    (exec : InfiniteExecution (canonicalAutomaton spec)) (p : Nat) : Prop :=
  ∀ m, exec.action m ≠ .stop p

theorem taskEnabled_of_invoked {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {p : Nat} {x : Inv}
    (hstop : s.stopped p = false) (hphase : s.phase p = .invoked x) :
    TaskEnabled spec p s := by
  rcases hres : spec.apply s.val x with ⟨y, nextVal⟩
  exact ⟨.perform p, _, rfl, CanonicalStep.perform hstop hphase hres⟩

theorem taskEnabled_of_responded {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {p : Nat} {y : Resp}
    (hstop : s.stopped p = false) (hphase : s.phase p = .responded y) :
    TaskEnabled spec p s :=
  ⟨.respond p y, _, rfl, CanonicalStep.respond hstop hphase⟩

theorem taskEnabled_of_stopped {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {p : Nat}
    (hstop : s.stopped p = true) :
    TaskEnabled spec p s :=
  ⟨.dummy p, s, rfl, CanonicalStep.dummy hstop⟩

theorem not_taskEnabled_of_idle {spec : VariableType Val Inv Resp}
    {s : CanonicalState Val Inv Resp} {p : Nat}
    (hstop : s.stopped p = false) (hphase : s.phase p = .idle) :
    ¬ TaskEnabled spec p s := by
  rintro ⟨a, t, htask, hstep⟩
  cases hstep with
  | invoke_ok => exact htask
  | invoke_ignore => exact htask
  | stop => exact htask
  | @perform q _ _ _ _ hph _ =>
    have hqp : q = p := htask
    subst hqp
    rw [hphase] at hph
    cases hph
  | @respond q _ _ hph =>
    have hqp : q = p := htask
    subst hqp
    rw [hphase] at hph
    cases hph
  | @dummy q hst =>
    have hqp : q = p := htask
    subst hqp
    rw [hstop] at hst
    cases hst

private theorem step_stopped_other {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {a : CanonicalAction Inv Resp} {p : Nat}
    (hstep : CanonicalStep spec s a t) (hne : a ≠ .stop p) :
    t.stopped p = s.stopped p := by
  cases hstep with
  | invoke_ok => rfl
  | invoke_ignore => rfl
  | @stop q =>
    have hqp : p ≠ q := fun h => hne (by rw [h])
    simp [updateFn_other _ _ _ _ hqp]
  | perform => rfl
  | respond => rfl
  | dummy => rfl

private theorem step_phase_invoked_preserved {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {a : CanonicalAction Inv Resp} {p : Nat} {x : Inv}
    (hstep : CanonicalStep spec s a t) (hph : s.phase p = .invoked x) (hne : a ≠ .perform p) :
    t.phase p = .invoked x := by
  cases hstep with
  | @invoke_ok q _ _ hidle =>
    have hqp : p ≠ q := fun h => by rw [h, hidle] at hph; cases hph
    simpa [updateFn_other _ _ _ _ hqp] using hph
  | invoke_ignore => exact hph
  | stop => exact hph
  | @perform q _ _ _ _ _ _ =>
    have hqp : p ≠ q := fun h => hne (by rw [h])
    simpa [updateFn_other _ _ _ _ hqp] using hph
  | @respond q _ _ hresp =>
    have hqp : p ≠ q := fun h => by rw [h, hresp] at hph; cases hph
    simpa [updateFn_other _ _ _ _ hqp] using hph
  | dummy => exact hph

private theorem step_phase_responded_preserved {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {a : CanonicalAction Inv Resp} {p : Nat} {y : Resp}
    (hstep : CanonicalStep spec s a t) (hph : s.phase p = .responded y) (hne : a ≠ .respond p y) :
    t.phase p = .responded y := by
  cases hstep with
  | @invoke_ok q _ _ hidle =>
    have hqp : p ≠ q := fun h => by rw [h, hidle] at hph; cases hph
    simpa [updateFn_other _ _ _ _ hqp] using hph
  | invoke_ignore => exact hph
  | stop => exact hph
  | @perform q _ _ _ _ hinv _ =>
    have hqp : p ≠ q := fun h => by rw [h, hinv] at hph; cases hph
    simpa [updateFn_other _ _ _ _ hqp] using hph
  | @respond q y' _ hresp =>
    by_cases hqp : p = q
    · subst hqp
      rw [hresp] at hph
      have hy : y' = y := PortPhase.responded.inj hph
      subst hy
      exact (hne rfl).elim
    · simpa [updateFn_other _ _ _ _ hqp] using hph
  | dummy => exact hph

private theorem step_inPortTask_of_invoked {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {a : CanonicalAction Inv Resp} {p : Nat} {x : Inv}
    (hstep : CanonicalStep spec s a t) (hstop : s.stopped p = false)
    (hph : s.phase p = .invoked x) (htask : inPortTask p a) :
    a = .perform p := by
  cases hstep with
  | invoke_ok => exact htask.elim
  | invoke_ignore => exact htask.elim
  | stop => exact htask.elim
  | @perform q _ _ _ _ _ _ =>
    have hqp : q = p := htask
    subst hqp
    rfl
  | @respond q _ _ hresp =>
    have hqp : q = p := htask
    subst hqp
    rw [hph] at hresp
    cases hresp
  | @dummy q hst =>
    have hqp : q = p := htask
    subst hqp
    rw [hstop] at hst
    cases hst

private theorem step_inPortTask_of_responded {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {a : CanonicalAction Inv Resp} {p : Nat} {y : Resp}
    (hstep : CanonicalStep spec s a t) (hstop : s.stopped p = false)
    (hph : s.phase p = .responded y) (htask : inPortTask p a) :
    a = .respond p y := by
  cases hstep with
  | invoke_ok => exact htask.elim
  | invoke_ignore => exact htask.elim
  | stop => exact htask.elim
  | @perform q _ _ _ _ hinv _ =>
    have hqp : q = p := htask
    subst hqp
    rw [hph] at hinv
    cases hinv
  | @respond q y' _ hresp =>
    have hqp : q = p := htask
    subst hqp
    rw [hph] at hresp
    have hy : y = y' := PortPhase.responded.inj hresp
    subst hy
    rfl
  | @dummy q hst =>
    have hqp : q = p := htask
    subst hqp
    rw [hstop] at hst
    cases hst

private theorem step_perform_result {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {p : Nat} {x : Inv}
    (hstep : CanonicalStep spec s (.perform p) t) (hph : s.phase p = .invoked x) :
    t.phase p = .responded (spec.apply s.val x).1 := by
  cases hstep with
  | @perform _ x' y nextVal _ hinv happly =>
    rw [hph] at hinv
    have hx : x = x' := PortPhase.invoked.inj hinv
    subst hx
    simp [happly]

private theorem step_invoke_result {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {p : Nat} {x : Inv}
    (hstep : CanonicalStep spec s (.invoke p x) t)
    (hstop : s.stopped p = false) (hidle : s.phase p = .idle) :
    t.phase p = .invoked x := by
  cases hstep with
  | invoke_ok => simp
  | invoke_ignore hbad =>
    rcases hbad with hst | hne
    · rw [hstop] at hst; cases hst
    · exact (hne hidle).elim

private theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  classical
  have aux : ∀ bound k, k ≤ bound → P k → ∃ m, P m ∧ ∀ j < m, ¬ P j := by
    intro bound
    induction bound with
    | zero =>
      intro k hk hp
      have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst h0
      exact ⟨0, hp, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ b ih =>
      intro k hk hp
      by_cases hle : ∃ j ≤ b, P j
      · obtain ⟨j, hjb, hpj⟩ := hle
        exact ih j hjb hpj
      · exact ⟨k, hp, fun j hj hpj => hle ⟨j, by omega, hpj⟩⟩
  obtain ⟨n, hn⟩ := h
  exact aux n n (Nat.le_refl n) hn

theorem stopped_false_of_never_stops {spec : VariableType Val Inv Resp}
    {exec : InfiniteExecution (canonicalAutomaton spec)} {p : Nat}
    (alive : PortNeverStops exec p) :
    ∀ m, (exec.state m).stopped p = false := by
  intro m
  induction m with
  | zero => exact exec.init.2.2 p
  | succ m ih =>
    exact (step_stopped_other (exec.step m) (alive m)).trans ih

/-- Once a non-stopped port holds an invocation in a weakly fair run, it
eventually executes `perform` on that invocation. -/
theorem pending_invoked_performs {spec : VariableType Val Inv Resp}
    {exec : InfiniteExecution (canonicalAutomaton spec)} {p k : Nat} {x : Inv}
    (fair : WeaklyFair spec exec) (alive : PortNeverStops exec p)
    (hph : (exec.state k).phase p = .invoked x) :
    ∃ m, k ≤ m ∧ exec.action m = .perform p ∧
      (exec.state m).phase p = .invoked x ∧
      (exec.state (m + 1)).phase p = .responded (spec.apply (exec.state m).val x).1 := by
  classical
  have hStop : ∀ m, (exec.state m).stopped p = false := stopped_false_of_never_stops alive
  have hex : ∃ d, exec.action (k + d) = .perform p := by
    apply Classical.byContradiction
    intro hno
    have hne : ∀ d, exec.action (k + d) ≠ .perform p := fun d h => hno ⟨d, h⟩
    have hstay : ∀ d, (exec.state (k + d)).phase p = .invoked x := by
      intro d
      induction d with
      | zero => simpa using hph
      | succ d ih =>
        exact step_phase_invoked_preserved (exec.step (k + d)) ih (hne d)
    have hena : ∀ m, k ≤ m → TaskEnabled spec p (exec.state m) := by
      intro m hm
      have hphase : (exec.state m).phase p = .invoked x := by
        have h := hstay (m - k)
        rwa [show k + (m - k) = m by omega] at h
      exact taskEnabled_of_invoked (hStop m) hphase
    obtain ⟨m, hm, htask⟩ := fair p k hena
    have hphase : (exec.state m).phase p = .invoked x := by
      have h := hstay (m - k)
      rwa [show k + (m - k) = m by omega] at h
    have hperf := step_inPortTask_of_invoked (exec.step m) (hStop m) hphase htask
    have hne' := hne (m - k)
    rw [show k + (m - k) = m by omega] at hne'
    exact hne' hperf
  obtain ⟨d, hd, hmin⟩ := exists_least_nat hex
  have hstay : ∀ j ≤ d, (exec.state (k + j)).phase p = .invoked x := by
    intro j
    induction j with
    | zero => intro _; simpa using hph
    | succ j ih =>
      intro hj
      exact step_phase_invoked_preserved (exec.step (k + j))
        (ih (by omega)) (hmin j (by omega))
  have hphM : (exec.state (k + d)).phase p = .invoked x := hstay d (Nat.le_refl d)
  have hstepM : CanonicalStep spec (exec.state (k + d)) (.perform p) (exec.state (k + d + 1)) := by
    simpa [hd] using (show CanonicalStep spec _ _ _ from exec.step (k + d))
  exact ⟨k + d, Nat.le_add_right k d, hd, hphM, step_perform_result hstepM hphM⟩

/-- Once a non-stopped port holds a computed response in a weakly fair run, it
eventually emits that response. -/
theorem pending_responded_responds {spec : VariableType Val Inv Resp}
    {exec : InfiniteExecution (canonicalAutomaton spec)} {p k : Nat} {y : Resp}
    (fair : WeaklyFair spec exec) (alive : PortNeverStops exec p)
    (hph : (exec.state k).phase p = .responded y) :
    ∃ r, k ≤ r ∧ exec.action r = .respond p y := by
  classical
  have hStop : ∀ m, (exec.state m).stopped p = false := stopped_false_of_never_stops alive
  apply Classical.byContradiction
  intro hno
  have hne : ∀ m, k ≤ m → exec.action m ≠ .respond p y := fun m hm h => hno ⟨m, hm, h⟩
  have hstay : ∀ d, (exec.state (k + d)).phase p = .responded y := by
    intro d
    induction d with
    | zero => simpa using hph
    | succ d ih =>
      exact step_phase_responded_preserved (exec.step (k + d)) ih (hne (k + d) (by omega))
  have hena : ∀ m, k ≤ m → TaskEnabled spec p (exec.state m) := by
    intro m hm
    have hphase : (exec.state m).phase p = .responded y := by
      have h := hstay (m - k)
      rwa [show k + (m - k) = m by omega] at h
    exact taskEnabled_of_responded (hStop m) hphase
  obtain ⟨r, hr, htask⟩ := fair p k hena
  have hphase : (exec.state r).phase p = .responded y := by
    have h := hstay (r - k)
    rwa [show k + (r - k) = r by omega] at h
  exact hne r hr (step_inPortTask_of_responded (exec.step r) (hStop r) hphase htask)

private theorem execution_tracks_active_halted {spec : VariableType Val Inv Resp}
    {s t : CanonicalState Val Inv Resp} {as : List (CanonicalAction Inv Resp)}
    (run : Execution (canonicalAutomaton spec) s as t) :
    ∀ {active halted : Nat → Bool},
      (∀ p, active p = false ↔ s.phase p = .idle) →
      (∀ p, halted p = s.stopped p) →
      WellFormedInputsFrom active halted as →
      (∀ p, activeAfter active as p = false ↔ t.phase p = .idle) ∧
      (∀ p, haltedAfter halted as p = t.stopped p) := by
  induction run with
  | nil _ =>
    intro active halted hAct hHalt _
    exact ⟨hAct, hHalt⟩
  | @cons s u t a rest hstep _ ih =>
    intro active halted hAct hHalt wfIn
    cases hstep with
    | @invoke_ok p x _ _ =>
      obtain ⟨_, _, wfRest⟩ := wfIn
      apply ih _ hHalt wfRest
      intro q
      by_cases hqp : q = p
      · subst hqp; simp
      · simpa [updateFn_other _ _ _ _ hqp] using hAct q
    | @invoke_ignore p x hbad =>
      obtain ⟨ha, hh, _⟩ := wfIn
      have hidle := (hAct p).mp ha
      have hstop := (hHalt p).symm.trans hh
      rcases hbad with hst | hne
      · rw [hstop] at hst; cases hst
      · exact (hne hidle).elim
    | @stop p =>
      apply ih hAct _ wfIn
      intro q
      by_cases hqp : q = p
      · subst hqp; simp
      · simpa [updateFn_other _ _ _ _ hqp] using hHalt q
    | @perform p x y nextVal _ hph _ =>
      apply ih _ hHalt wfIn
      intro q
      by_cases hqp : q = p
      · subst hqp
        constructor
        · intro ha
          have hi := (hAct q).mp ha
          rw [hph] at hi
          cases hi
        · intro h; simp at h
      · simpa [updateFn_other _ _ _ _ hqp] using hAct q
    | @respond p y _ _ =>
      apply ih _ hHalt wfIn
      intro q
      by_cases hqp : q = p
      · subst hqp; simp
      · simpa [updateFn_other _ _ _ _ hqp] using hAct q
    | dummy =>
      exact ih hAct hHalt wfIn

/-- Wait-free liveness of the canonical atomic object: in any weakly fair,
well-formed execution, every invocation at a port that never stops gets a
`perform` step and then its matching `respond` step, regardless of other ports
stopping. -/
theorem wait_free_completion {spec : VariableType Val Inv Resp}
    {exec : InfiniteExecution (canonicalAutomaton spec)} {p k : Nat} {x : Inv}
    (fair : WeaklyFair spec exec)
    (wfIn : WellFormedInfiniteInputs exec)
    (alive : PortNeverStops exec p)
    (hinv : exec.action k = .invoke p x) :
    ∃ m r y, k < m ∧ m < r ∧
      exec.action m = .perform p ∧
      exec.action r = .respond p y ∧
      y = (spec.apply (exec.state m).val x).1 := by
  have hwfK1 : WellFormedInputs (exec.prefixActions k ++ [.invoke p x]) := by
    have h := wfIn (k + 1)
    rw [exec.prefixActions_succ, hinv] at h
    exact h
  obtain ⟨hwfK, hwfStep⟩ := (wellFormedInputsFrom_append _ _ _ _).mp hwfK1
  have hAct0 : ∀ q, (fun _ => false) q = false ↔ (exec.state 0).phase q = .idle := fun q =>
    ⟨fun _ => exec.init.2.1 q, fun _ => rfl⟩
  have hHalt0 : ∀ q, (fun _ => false) q = (exec.state 0).stopped q := fun q =>
    (exec.init.2.2 q).symm
  obtain ⟨hActK, hHaltK⟩ :=
    execution_tracks_active_halted (exec.prefix_execution k).2 hAct0 hHalt0 hwfK
  have hidle : (exec.state k).phase p = .idle := (hActK p).mp hwfStep.1
  have hstop : (exec.state k).stopped p = false := (hHaltK p).symm.trans hwfStep.2.1
  have hstepK : CanonicalStep spec (exec.state k) (.invoke p x) (exec.state (k + 1)) := by
    simpa [hinv] using (show CanonicalStep spec _ _ _ from exec.step k)
  have hph1 : (exec.state (k + 1)).phase p = .invoked x :=
    step_invoke_result hstepK hstop hidle
  obtain ⟨m, hm, hactM, _, hphM1⟩ := pending_invoked_performs fair alive hph1
  obtain ⟨r, hr, hactR⟩ := pending_responded_responds fair alive hphM1
  exact ⟨m, r, (spec.apply (exec.state m).val x).1, by omega, by omega, hactM, hactR, rfl⟩

/-! ## 5. Finite Converse: Realizing Legal Atomic Finite Histories -/

private theorem execution_append {A : Automaton S Act} {s t u : S} {as bs : List Act}
    (h₁ : Execution A s as t) (h₂ : Execution A t bs u) :
    Execution A s (as ++ bs) u := by
  induction h₁ with
  | nil => exact h₂
  | cons step _ ih => exact .cons step (ih h₂)

private theorem take_succ_eq_append {α : Type} (xs : List α) :
    ∀ (n : Nat) (hn : n < xs.length),
      xs.take (n + 1) = xs.take n ++ [xs.get ⟨n, hn⟩] := by
  induction xs with
  | nil => intro n hn; exact absurd hn (Nat.not_lt_zero _)
  | cons x xs ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih n (Nat.lt_of_succ_lt_succ hn))

private theorem not_mem_of_nodup_append_cons {α : Type} {xs ys : List α} {a : α}
    (h : (xs ++ a :: ys).Nodup) : a ∉ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at h
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact h.1 (by simp)
    · exact ih h.2 hmem

private theorem pairwise_of_append_right {α : Type} {R : α → α → Prop}
    {xs ys : List α} (h : (xs ++ ys).Pairwise R) : ys.Pairwise R := by
  induction xs with
  | nil => exact h
  | cons _ xs ih => exact ih (List.pairwise_cons.mp h).2

private def OpenInPrefix (h : History Inv Resp) (n : Nat)
    (i : Fin h.length) (key : Key) (x : Inv) : Prop :=
  i.val < n ∧ h.get i = .invoke key x ∧
    ∀ r : Fin h.length, r.val < n → ¬ ObservedResponse h key r

private theorem openInPrefix_unique {h : History Inv Resp} (wf : WellFormed h)
    {n : Nat} {i₁ i₂ : Fin h.length} {k₁ k₂ : Key} {x₁ x₂ : Inv}
    (h₁ : OpenInPrefix h n i₁ k₁ x₁) (h₂ : OpenInPrefix h n i₂ k₂ x₂)
    (hproc : k₁.process = k₂.process) :
    i₁ = i₂ ∧ k₁ = k₂ ∧ x₁ = x₂ := by
  have hi : i₁ = i₂ := by
    by_cases hlt : i₁ < i₂
    · obtain ⟨r, _, hr2, hobs⟩ := wf.2.2 i₁ i₂
        ⟨hlt, by rw [h₁.2.1]; rfl, by rw [h₂.2.1]; rfl, by rw [h₁.2.1, h₂.2.1]; exact hproc⟩
      rw [h₁.2.1] at hobs
      exact (h₁.2.2 r (Nat.lt_trans hr2 h₂.1) hobs).elim
    · by_cases hgt : i₂ < i₁
      · obtain ⟨r, _, hr1, hobs⟩ := wf.2.2 i₂ i₁
          ⟨hgt, by rw [h₂.2.1]; rfl, by rw [h₁.2.1]; rfl, by rw [h₁.2.1, h₂.2.1]; exact hproc.symm⟩
        rw [h₂.2.1] at hobs
        exact (h₂.2.2 r (Nat.lt_trans hr1 h₁.1) hobs).elim
      · exact Fin.ext (by omega)
  subst hi
  have heq := Event.invoke.inj (h₁.2.1.symm.trans h₂.2.1)
  exact ⟨rfl, heq.1, heq.2⟩

private structure FinBuildInv (spec : VariableType Val Inv Resp)
    {h : History Inv Resp} (points : List (Placed h))
    (n : Nat) (perf rem : List (Placed h))
    (s : CanonicalState Val Inv Resp) (acts : List (CanonicalAction Inv Resp)) : Prop where
  split : points = perf ++ rem
  perf_le : ∀ q ∈ perf, q.2 ≤ n
  exec : Execution (canonicalAutomaton spec) (initialState spec) acts s
  trace_eq : trace (canonicalAutomaton spec) acts = (h.take n).map eventToAction
  wfIn : WellFormedInputs acts
  active_sync : ∀ p, activeAfter (fun _ => false) acts p = false ↔ s.phase p = .idle
  halted_sync : ∀ p, haltedAfter (fun _ => false) acts p = false
  no_stop : ∀ p, s.stopped p = false
  replay_rem : Replay (DeterministicStep spec.apply) s.val (rem.map Prod.fst)
  phase_invoked : ∀ i key x, OpenInPrefix h n i key x →
    (∀ q ∈ perf, q.1.invocation ≠ i) → s.phase key.process = .invoked x
  phase_responded : ∀ i key x q, OpenInPrefix h n i key x →
    q ∈ perf → q.1.invocation = i → s.phase key.process = .responded q.1.output
  phase_idle : ∀ p, (∀ i key x, key.process = p → ¬ OpenInPrefix h n i key x) →
    s.phase p = .idle

private theorem finBuild_peel {spec : VariableType Val Inv Resp}
    {h : History Inv Resp} {points : List (Placed h)}
    (witness : IntervalWitness (DeterministicStep spec.apply) spec.init h points)
    {n : Nat} :
    ∀ {rem perf : List (Placed h)} {s : CanonicalState Val Inv Resp}
      {acts : List (CanonicalAction Inv Resp)},
      FinBuildInv spec points (n + 1) perf rem s acts →
      (∀ q ∈ rem, n < q.2) →
      ∃ perf' rem' s' acts',
        FinBuildInv spec points (n + 1) perf' rem' s' acts' ∧
        (∀ q ∈ rem', n + 1 < q.2) := by
  intro rem
  induction rem with
  | nil =>
    intro perf s acts inv _
    exact ⟨perf, [], s, acts, inv, by simp⟩
  | cons q rem ih =>
    intro perf s acts inv hgt
    by_cases hcut : q.2 = n + 1
    · have hqMem : q ∈ points := by rw [inv.split]; exact List.mem_append.mpr (Or.inr (by simp))
      have hqValid : q.1.Valid := witness.1.2.1 q.1 (List.mem_map.mpr ⟨q, hqMem, rfl⟩)
      have hqWin : InWindow q := witness.2.2.1 q hqMem
      have hopen : OpenInPrefix h (n + 1) q.1.invocation q.1.key q.1.input := by
        refine ⟨by have := hqWin.1; unfold Chosen.lower at this; omega, hqValid.1, ?_⟩
        intro r hr hobs
        have hresp := (chosen_response_iff witness.1.1 hqValid r).mp hobs
        have hup := hqWin.2
        rw [Chosen.upper, hresp] at hup
        change q.2 ≤ r.val at hup
        omega
      have hnotPerf : ∀ q' ∈ perf, q'.1.invocation ≠ q.1.invocation := by
        intro q' hq' heq
        have hnd : ((perf.map Prod.fst).map Chosen.invocation ++
            q.1.invocation :: (rem.map Prod.fst).map Chosen.invocation).Nodup := by
          have hd := witness.1.2.2.1
          rw [inv.split, List.map_append, List.map_append] at hd
          exact hd
        exact not_mem_of_nodup_append_cons hnd
          (List.mem_map.mpr ⟨q'.1, List.mem_map.mpr ⟨q', hq', rfl⟩, heq⟩)
      have hph : s.phase q.1.key.process = .invoked q.1.input :=
        inv.phase_invoked q.1.invocation q.1.key q.1.input hopen hnotPerf
      obtain ⟨nextVal, happly, hrepRem⟩ := inv.replay_rem
      let s1 : CanonicalState Val Inv Resp :=
        { s with val := nextVal, phase := updateFn s.phase q.1.key.process (.responded q.1.output) }
      have hstep : CanonicalStep spec s (.perform q.1.key.process) s1 :=
        CanonicalStep.perform (inv.no_stop _) hph happly
      have hperfLe1 : ∀ q' ∈ perf ++ [q], q'.2 ≤ n + 1 := by
        intro q' hq'
        rcases List.mem_append.mp hq' with hq' | hq'
        · exact inv.perf_le q' hq'
        · simp only [List.mem_singleton] at hq'
          subst hq'
          omega
      have inv1 : FinBuildInv spec points (n + 1) (perf ++ [q]) rem s1
          (acts ++ [.perform q.1.key.process]) := by
        refine ⟨by rw [inv.split, List.append_assoc]; rfl, hperfLe1,
          execution_append inv.exec (.cons hstep (.nil _)), ?_, ?_, ?_, ?_,
          inv.no_stop, hrepRem, ?_, ?_, ?_⟩
        · unfold trace
          rw [List.filter_append]
          change trace (canonicalAutomaton spec) acts ++ _ = _
          rw [inv.trace_eq]
          simp [external, canonicalAutomaton, canonicalRole]
        · exact (wellFormedInputsFrom_append _ _ _ _).mpr ⟨inv.wfIn, trivial⟩
        · intro p
          rw [activeAfter_append]
          simp only [activeAfter]
          by_cases hqp : p = q.1.key.process
          · subst hqp
            constructor
            · intro ha
              have hi := (inv.active_sync q.1.key.process).mp ha
              rw [hph] at hi
              cases hi
            · intro h; simp [s1] at h
          · simpa [s1, updateFn_other _ _ _ _ hqp] using inv.active_sync p
        · intro p
          rw [haltedAfter_append]
          simpa [haltedAfter] using inv.halted_sync p
        · intro i key x hi hnot
          have hne : key.process ≠ q.1.key.process := by
            intro heq
            have hu := openInPrefix_unique witness.1.1 hi hopen heq
            exact hnot q (List.mem_append.mpr (Or.inr (by simp))) hu.1.symm
          simpa [s1, updateFn_other _ _ _ _ hne] using
            inv.phase_invoked i key x hi (fun q' hq' => hnot q' (List.mem_append.mpr (Or.inl hq')))
        · intro i key x q' hi hq' heq
          rcases List.mem_append.mp hq' with hq' | hq'
          · have hne : key.process ≠ q.1.key.process := by
              intro hp
              have hu := openInPrefix_unique witness.1.1 hi hopen hp
              exact hnotPerf q' hq' (heq.trans hu.1)
            simpa [s1, updateFn_other _ _ _ _ hne] using inv.phase_responded i key x q' hi hq' heq
          · simp only [List.mem_singleton] at hq'
            subst q'
            have hu := openInPrefix_unique witness.1.1 hi hopen
              (by
                have hinvEq : h.get i = h.get q.1.invocation := congrArg h.get heq.symm
                rw [hi.2.1, hqValid.1] at hinvEq
                exact congrArg Key.process (Event.invoke.inj hinvEq).1)
            rw [hu.2.1]
            simp [s1]
        · intro p hnone
          have hne : p ≠ q.1.key.process := fun heq => hnone _ _ _ heq.symm hopen
          simpa [s1, updateFn_other _ _ _ _ hne] using inv.phase_idle p hnone
      exact ih inv1 (fun q' hq' => hgt q' (List.mem_cons_of_mem _ hq'))
    · have hqGt : n + 1 < q.2 := by
        have := hgt q (by simp)
        omega
      have hpw : (q :: rem).Pairwise (fun a b => a.2 ≤ b.2) := by
        have hp := witness.2.2.2
        rw [inv.split] at hp
        exact pairwise_of_append_right hp
      refine ⟨perf, q :: rem, s, acts, inv, ?_⟩
      intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hqGt
      · exact Nat.lt_of_lt_of_le hqGt ((List.pairwise_cons.mp hpw).1 q' hq')

/-- Finite converse: every finite history admitting an `IntervalWitness` is
realized by a well-formed finite initial execution of the canonical object. -/
theorem finite_realize_of_intervalWitness {spec : VariableType Val Inv Resp}
    {h : History Inv Resp} {points : List (Placed h)}
    (witness : IntervalWitness (DeterministicStep spec.apply) spec.init h points) :
    ∃ (sFinal : CanonicalState Val Inv Resp) (acts : List (CanonicalAction Inv Resp)),
      InitialExecution (canonicalAutomaton spec) (initialState spec) acts sFinal ∧
      trace (canonicalAutomaton spec) acts = h.map eventToAction ∧
      WellFormedInputs acts := by
  have hbuild : ∀ n ≤ h.length,
      ∃ perf rem s acts,
        FinBuildInv spec points n perf rem s acts ∧ (∀ q ∈ rem, n < q.2) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[], points, initialState spec, [], ?_, ?_⟩
      · refine ⟨rfl, by simp, .nil _, by simp [trace], trivial,
          fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl,
          witness.2.1, ?_, ?_, fun _ _ => rfl⟩
        · intro i _ _ hi; exact absurd hi.1 (Nat.not_lt_zero _)
        · intro i _ _ _ hi; exact absurd hi.1 (Nat.not_lt_zero _)
      · intro q hq
        have hw := (witness.2.2.1 q hq).1
        unfold Chosen.lower at hw
        omega
    | succ n ih =>
      intro hle
      obtain ⟨perf, rem, s, acts, inv, hremGt⟩ := ih (by omega)
      have hn : n < h.length := by omega
      cases he : h.get ⟨n, hn⟩ with
      | invoke key x =>
        have hnoOpen : ∀ i k x', k.process = key.process → ¬ OpenInPrefix h n i k x' := by
          intro i k x' hproc hi
          have hlt : i < ⟨n, hn⟩ := hi.1
          obtain ⟨r, _, hr2, hobs⟩ := witness.1.1.2.2 i ⟨n, hn⟩
            ⟨hlt, by rw [hi.2.1]; rfl, by rw [he]; rfl, by rw [hi.2.1, he]; exact hproc⟩
          rw [hi.2.1] at hobs
          exact hi.2.2 r hr2 hobs
        have hidle : s.phase key.process = .idle := inv.phase_idle key.process hnoOpen
        let s1 : CanonicalState Val Inv Resp :=
          { s with phase := updateFn s.phase key.process (.invoked x) }
        have hstep : CanonicalStep spec s (.invoke key.process x) s1 :=
          CanonicalStep.invoke_ok (inv.no_stop _) hidle
        have hopenNew : OpenInPrefix h (n + 1) ⟨n, hn⟩ key x := by
          refine ⟨Nat.lt_succ_self n, he, ?_⟩
          intro r hr hobs
          obtain ⟨i, hir, hk, hinv⟩ := witness.1.1.2.1 r hobs.2
          have heq : i = ⟨n, hn⟩ := witness.1.1.1 i ⟨n, hn⟩
            (hk.trans (by rw [he]; exact hobs.1)) (by rw [hinv, he]; rfl)
          rw [heq] at hir
          have : n < r.val := hir
          omega
        have inv1 : FinBuildInv spec points (n + 1) perf rem s1
            (acts ++ [.invoke key.process x]) := by
          refine ⟨inv.split, fun q hq => Nat.le_succ_of_le (inv.perf_le q hq),
            execution_append inv.exec (.cons hstep (.nil _)), ?_, ?_, ?_, ?_,
            inv.no_stop, inv.replay_rem, ?_, ?_, ?_⟩
          · rw [take_succ_eq_append h n hn, List.map_append, trace, List.filter_append]
            change trace (canonicalAutomaton spec) acts ++ _ = _
            rw [inv.trace_eq, he]
            simp [external, canonicalAutomaton, canonicalRole, eventToAction]
          · refine (wellFormedInputsFrom_append _ _ _ _).mpr ⟨inv.wfIn, ?_⟩
            exact ⟨(inv.active_sync _).mpr hidle, inv.halted_sync _, trivial⟩
          · intro p
            rw [activeAfter_append]
            simp only [activeAfter]
            by_cases hqp : p = key.process
            · subst hqp; simp [s1]
            · simpa [s1, updateFn_other _ _ _ _ hqp] using inv.active_sync p
          · intro p
            rw [haltedAfter_append]
            simpa [haltedAfter] using inv.halted_sync p
          · intro i k x' hi hnot
            by_cases hqp : k.process = key.process
            · have hu := openInPrefix_unique witness.1.1 hi hopenNew hqp
              rw [hqp, hu.2.2]
              simp [s1]
            · have hi' : OpenInPrefix h n i k x' := by
                refine ⟨?_, hi.2.1, fun r hr => hi.2.2 r (Nat.lt_succ_of_lt hr)⟩
                by_cases heq : i.val = n
                · have hfi : i = ⟨n, hn⟩ := Fin.ext heq
                  have hiEq := hi.2.1
                  rw [hfi, he] at hiEq
                  exact (hqp (congrArg Key.process (Event.invoke.inj hiEq).1.symm)).elim
                · have := hi.1; omega
              simpa [s1, updateFn_other _ _ _ _ hqp] using inv.phase_invoked i k x' hi' hnot
          · intro i k x' q hi hq heq
            by_cases hqp : k.process = key.process
            · have hu := openInPrefix_unique witness.1.1 hi hopenNew hqp
              have hqMem : q ∈ points := by rw [inv.split]; exact List.mem_append.mpr (Or.inl hq)
              have hqWin := (witness.2.2.1 q hqMem).1
              have hqCut := inv.perf_le q hq
              unfold Chosen.lower at hqWin
              rw [heq, hu.1] at hqWin
              change n + 1 ≤ q.2 at hqWin
              omega
            · have hi' : OpenInPrefix h n i k x' := by
                refine ⟨?_, hi.2.1, fun r hr => hi.2.2 r (Nat.lt_succ_of_lt hr)⟩
                by_cases heq' : i.val = n
                · have hfi : i = ⟨n, hn⟩ := Fin.ext heq'
                  have hiEq := hi.2.1
                  rw [hfi, he] at hiEq
                  exact (hqp (congrArg Key.process (Event.invoke.inj hiEq).1.symm)).elim
                · have := hi.1; omega
              simpa [s1, updateFn_other _ _ _ _ hqp] using inv.phase_responded i k x' q hi' hq heq
          · intro p hnone
            have hne : p ≠ key.process := fun heq => hnone _ _ _ heq.symm hopenNew
            have hnone' : ∀ i k x', k.process = p → ¬ OpenInPrefix h n i k x' := by
              intro i k x' hp hi
              refine hnone i k x' hp ⟨Nat.lt_succ_of_lt hi.1, hi.2.1, ?_⟩
              intro r hr hobs
              by_cases hrn : r.val = n
              · have hfr : r = ⟨n, hn⟩ := Fin.ext hrn
                rw [ObservedResponse, hfr, he] at hobs
                cases hobs.2
              · exact hi.2.2 r (by omega) hobs
            simpa [s1, updateFn_other _ _ _ _ hne] using inv.phase_idle p hnone'
        exact finBuild_peel witness inv1 hremGt
      | respond key y =>
        obtain ⟨a, ha, hresp⟩ := List.mem_map.mp
          (witness.1.2.2.2 ⟨n, hn⟩ (by rw [he]; rfl))
        obtain ⟨q, hqPts, rfl⟩ := List.mem_map.mp ha
        have hqValid := witness.1.2.1 q.1 ha
        have hqWin := witness.2.2.1 q hqPts
        have hqCut : q.2 ≤ n := by
          have hup := hqWin.2
          rw [Chosen.upper, hresp] at hup
          exact hup
        have hqPerf : q ∈ perf := by
          rw [inv.split] at hqPts
          rcases List.mem_append.mp hqPts with hmem | hmem
          · exact hmem
          · exact absurd (hremGt q hmem) (Nat.not_lt_of_ge hqCut)
        have hqRep := hqValid.2
        rw [hresp] at hqRep
        have hkeyOut := Event.respond.inj (hqRep.2.symm.trans he)
        have hopen : OpenInPrefix h n q.1.invocation key q.1.input := by
          refine ⟨hqRep.1, by rw [← hkeyOut.1]; exact hqValid.1, ?_⟩
          intro r hr hobs
          rw [← hkeyOut.1] at hobs
          have hsome := (chosen_response_iff witness.1.1 hqValid r).mp hobs
          rw [hresp] at hsome
          have hreq : r = ⟨n, hn⟩ := (Option.some.inj hsome).symm
          rw [hreq] at hr
          exact Nat.lt_irrefl n hr
        have hph : s.phase key.process = .responded y := by
          have h := inv.phase_responded q.1.invocation key q.1.input q hopen hqPerf rfl
          rwa [hkeyOut.2] at h
        let s1 : CanonicalState Val Inv Resp :=
          { s with phase := updateFn s.phase key.process .idle }
        have hstep : CanonicalStep spec s (.respond key.process y) s1 :=
          CanonicalStep.respond (inv.no_stop _) hph
        have hnoOpenNext : ∀ i k x', k.process = key.process → ¬ OpenInPrefix h (n + 1) i k x' := by
          intro i k x' hp hi
          have hiLt : i.val < n := by
            by_cases heq : i.val = n
            · have hfi : i = ⟨n, hn⟩ := Fin.ext heq
              have hiEq := hi.2.1
              rw [hfi, he] at hiEq
              cases hiEq
            · have := hi.1; omega
          have hiOpenN : OpenInPrefix h n i k x' :=
            ⟨hiLt, hi.2.1, fun r hr => hi.2.2 r (Nat.lt_succ_of_lt hr)⟩
          have hu := openInPrefix_unique witness.1.1 hiOpenN hopen hp
          refine hi.2.2 ⟨n, hn⟩ (Nat.lt_succ_self n) ?_
          rw [ObservedResponse, he, hu.2.1]
          exact ⟨rfl, rfl⟩
        have inv1 : FinBuildInv spec points (n + 1) perf rem s1
            (acts ++ [.respond key.process y]) := by
          refine ⟨inv.split, fun q' hq' => Nat.le_succ_of_le (inv.perf_le q' hq'),
            execution_append inv.exec (.cons hstep (.nil _)), ?_, ?_, ?_, ?_,
            inv.no_stop, inv.replay_rem, ?_, ?_, ?_⟩
          · rw [take_succ_eq_append h n hn, List.map_append, trace, List.filter_append]
            change trace (canonicalAutomaton spec) acts ++ _ = _
            rw [inv.trace_eq, he]
            simp [external, canonicalAutomaton, canonicalRole, eventToAction]
          · exact (wellFormedInputsFrom_append _ _ _ _).mpr ⟨inv.wfIn, trivial⟩
          · intro p
            rw [activeAfter_append]
            simp only [activeAfter]
            by_cases hqp : p = key.process
            · subst hqp; simp [s1]
            · simpa [s1, updateFn_other _ _ _ _ hqp] using inv.active_sync p
          · intro p
            rw [haltedAfter_append]
            simpa [haltedAfter] using inv.halted_sync p
          · intro i k x' hi hnot
            have hne : k.process ≠ key.process := fun hp => hnoOpenNext i k x' hp hi
            have hiLt : i.val < n := by
              by_cases heq : i.val = n
              · have hfi : i = ⟨n, hn⟩ := Fin.ext heq
                have hiEq := hi.2.1
                rw [hfi, he] at hiEq
                cases hiEq
              · have := hi.1; omega
            have hi' : OpenInPrefix h n i k x' :=
              ⟨hiLt, hi.2.1, fun r hr => hi.2.2 r (Nat.lt_succ_of_lt hr)⟩
            simpa [s1, updateFn_other _ _ _ _ hne] using inv.phase_invoked i k x' hi' hnot
          · intro i k x' q' hi hq' heq
            have hne : k.process ≠ key.process := fun hp => hnoOpenNext i k x' hp hi
            have hiLt : i.val < n := by
              by_cases heq' : i.val = n
              · have hfi : i = ⟨n, hn⟩ := Fin.ext heq'
                have hiEq := hi.2.1
                rw [hfi, he] at hiEq
                cases hiEq
              · have := hi.1; omega
            have hi' : OpenInPrefix h n i k x' :=
              ⟨hiLt, hi.2.1, fun r hr => hi.2.2 r (Nat.lt_succ_of_lt hr)⟩
            simpa [s1, updateFn_other _ _ _ _ hne] using inv.phase_responded i k x' q' hi' hq' heq
          · intro p hnone
            by_cases hqp : p = key.process
            · subst hqp; simp [s1]
            · have hnone' : ∀ i k x', k.process = p → ¬ OpenInPrefix h n i k x' := by
                intro i k x' hp hi
                refine hnone i k x' hp ⟨Nat.lt_succ_of_lt hi.1, hi.2.1, ?_⟩
                intro r hr hobs
                by_cases hrn : r.val = n
                · have hfr : r = ⟨n, hn⟩ := Fin.ext hrn
                  rw [ObservedResponse, hfr, he] at hobs
                  exact hqp (hp.symm.trans (congrArg Key.process hobs.1.symm))
                · exact hi.2.2 r (by omega) hobs
              simpa [s1, updateFn_other _ _ _ _ hqp] using inv.phase_idle p hnone'
        exact finBuild_peel witness inv1 hremGt
  obtain ⟨_, _, sFinal, acts, inv, _⟩ := hbuild h.length (Nat.le_refl _)
  refine ⟨sFinal, acts, ⟨⟨rfl, fun _ => rfl, fun _ => rfl⟩, inv.exec⟩, ?_, inv.wfIn⟩
  simpa using inv.trace_eq

/-- Finite converse stated directly for `Linearization` (via `interval_complete`). -/
theorem finite_realize_of_linearization {spec : VariableType Val Inv Resp}
    {h : History Inv Resp} {ops : List (Chosen h)}
    (linear : Linearization (DeterministicStep spec.apply) spec.init h ops) :
    ∃ (sFinal : CanonicalState Val Inv Resp) (acts : List (CanonicalAction Inv Resp)),
      InitialExecution (canonicalAutomaton spec) (initialState spec) acts sFinal ∧
      trace (canonicalAutomaton spec) acts = h.map eventToAction ∧
      WellFormedInputs acts :=
  finite_realize_of_intervalWitness (interval_complete linear)

/-! ## 6. Infinite Fair Converse: Realizing Atomic Traces with Stops and Streams -/

/-- A `Type`-valued finite execution chain supporting state indexing at offsets. -/
inductive StepChain (A : Automaton S Act) : S → List Act → S → Type where
  | nil (s : S) : StepChain A s [] s
  | cons {s t u : S} {a : Act} {as : List Act} :
      A.step s a t → StepChain A t as u → StepChain A s (a :: as) u

def StepChain.append {A : Automaton S Act} {s t u : S} {as bs : List Act} :
    StepChain A s as t → StepChain A t bs u → StepChain A s (as ++ bs) u
  | .nil _, c₂ => c₂
  | .cons h rest, c₂ => .cons h (rest.append c₂)

def StepChain.stateAt {A : Automaton S Act} {s t : S} :
    {acts : List Act} → StepChain A s acts t → (off : Nat) → off ≤ acts.length → S
  | [], .nil s, 0, _ => s
  | [], .nil _, _ + 1, h => absurd h (by simp)
  | _ :: _, .cons (s := s) _ _, 0, _ => s
  | _ :: _, .cons _ rest, off + 1, h => rest.stateAt off (Nat.le_of_succ_le_succ h)

private theorem StepChain.stateAt_congr {A : Automaton S Act} {s t : S} {acts : List Act}
    (c : StepChain A s acts t) {i j : Nat} (heq : i = j)
    (hi : i ≤ acts.length) (hj : j ≤ acts.length) :
    c.stateAt i hi = c.stateAt j hj := by
  subst heq
  rfl

private theorem StepChain.stateAt_zero {A : Automaton S Act} {s t : S} {acts : List Act}
    (c : StepChain A s acts t) : c.stateAt 0 (Nat.zero_le _) = s := by
  cases c <;> rfl

private theorem StepChain.stateAt_end {A : Automaton S Act} {s t : S} {acts : List Act}
    (c : StepChain A s acts t) : c.stateAt acts.length (Nat.le_refl _) = t := by
  induction c with
  | nil _ => rfl
  | cons _ rest ih => exact ih

private theorem StepChain.stepAt {A : Automaton S Act} {s t : S} {acts : List Act}
    (c : StepChain A s acts t) (off : Nat) (h : off < acts.length) :
    A.step (c.stateAt off (Nat.le_of_lt h)) (acts.get ⟨off, h⟩) (c.stateAt (off + 1) h) := by
  induction c generalizing off with
  | nil _ => exact absurd h (Nat.not_lt_zero _)
  | cons hstep rest ih =>
    cases off with
    | zero =>
      change A.step _ _ (rest.stateAt 0 (Nat.le_of_succ_le_succ h))
      rw [rest.stateAt_zero]
      exact hstep
    | succ off =>
      exact ih off (Nat.lt_of_succ_lt_succ h)

private structure Round (A : Automaton S Act) (s t : S) where
  actions : List Act
  nonempty : 0 < actions.length
  chain : StepChain A s actions t

private def roundStart (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => roundStart len k + len k

private theorem roundStart_strictMono {len : Nat → Nat} (hpos : ∀ k, 0 < len k)
    {k₁ k₂ : Nat} (h : k₁ < k₂) : roundStart len k₁ < roundStart len k₂ := by
  induction k₂ with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k₂ ih =>
    have hstep : roundStart len k₂ < roundStart len (k₂ + 1) := by
      simp only [roundStart]
      have := hpos k₂
      omega
    by_cases heq : k₁ = k₂
    · subst heq; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

private theorem le_roundStart {len : Nat → Nat} (hpos : ∀ k, 0 < len k) (k : Nat) :
    k ≤ roundStart len k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [roundStart]
    have := hpos k
    omega

private def locateAux (len : Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, k, rem => (k, rem)
  | fuel + 1, k, rem =>
    if rem < len k then (k, rem)
    else locateAux len fuel (k + 1) (rem - len k)

private def locate (len : Nat → Nat) (n : Nat) : Nat × Nat :=
  locateAux len n 0 n

private theorem locateAux_spec {len : Nat → Nat} (hpos : ∀ k, 0 < len k) :
    ∀ fuel k rem, rem ≤ fuel →
      (locateAux len fuel k rem).2 < len (locateAux len fuel k rem).1 ∧
      roundStart len (locateAux len fuel k rem).1 + (locateAux len fuel k rem).2 =
        roundStart len k + rem := by
  intro fuel
  induction fuel with
  | zero =>
    intro k rem hle
    have h0 : rem = 0 := Nat.eq_zero_of_le_zero hle
    subst h0
    exact ⟨hpos k, rfl⟩
  | succ fuel ih =>
    intro k rem hle
    simp only [locateAux]
    split
    · rename_i hlt
      exact ⟨hlt, rfl⟩
    · rename_i hge
      have h1 := hpos k
      obtain ⟨hbound, heq⟩ := ih (k + 1) (rem - len k) (by omega)
      refine ⟨hbound, ?_⟩
      rw [heq, roundStart]
      omega

private theorem locate_spec {len : Nat → Nat} (hpos : ∀ k, 0 < len k) (n : Nat) :
    (locate len n).2 < len (locate len n).1 ∧
    roundStart len (locate len n).1 + (locate len n).2 = n := by
  simpa [locate, roundStart] using locateAux_spec hpos n 0 n (Nat.le_refl n)

private theorem locate_unique {len : Nat → Nat} (hpos : ∀ k, 0 < len k)
    {k₁ k₂ off₁ off₂ : Nat}
    (h₁ : off₁ < len k₁) (h₂ : off₂ < len k₂)
    (heq : roundStart len k₁ + off₁ = roundStart len k₂ + off₂) :
    k₁ = k₂ ∧ off₁ = off₂ := by
  by_cases hlt : k₁ < k₂
  · have hstep : roundStart len (k₁ + 1) ≤ roundStart len k₂ := by
      by_cases he : k₁ + 1 = k₂
      · exact he ▸ Nat.le_refl _
      · exact Nat.le_of_lt (roundStart_strictMono hpos (by omega))
    simp only [roundStart] at hstep
    omega
  · by_cases hgt : k₂ < k₁
    · have hstep : roundStart len (k₂ + 1) ≤ roundStart len k₁ := by
        by_cases he : k₂ + 1 = k₁
        · exact he ▸ Nat.le_refl _
        · exact Nat.le_of_lt (roundStart_strictMono hpos (by omega))
      simp only [roundStart] at hstep
      omega
    · have hk : k₁ = k₂ := by omega
      subst hk
      exact ⟨rfl, by omega⟩

private theorem locate_at {len : Nat → Nat} (hpos : ∀ k, 0 < len k)
    (k off : Nat) (hoff : off < len k) :
    locate len (roundStart len k + off) = (k, off) := by
  obtain ⟨hb, heq⟩ := locate_spec hpos (roundStart len k + off)
  obtain ⟨hk, ho⟩ := locate_unique hpos hb hoff heq
  exact Prod.ext hk ho

private def roundStateAt {A : Automaton S Act} {states : Nat → S}
    (rounds : ∀ k, Round A (states k) (states (k + 1)))
    (loc : Nat × Nat) (h : loc.2 < (rounds loc.1).actions.length) : S :=
  (rounds loc.1).chain.stateAt loc.2 (Nat.le_of_lt h)

private theorem roundStateAt_congr {A : Automaton S Act} {states : Nat → S}
    (rounds : ∀ k, Round A (states k) (states (k + 1)))
    {loc₁ loc₂ : Nat × Nat} (heq : loc₁ = loc₂)
    (h₁ : loc₁.2 < (rounds loc₁.1).actions.length)
    (h₂ : loc₂.2 < (rounds loc₂.1).actions.length) :
    roundStateAt rounds loc₁ h₁ = roundStateAt rounds loc₂ h₂ := by
  subst heq
  rfl

private def roundActionAt {A : Automaton S Act} {states : Nat → S}
    (rounds : ∀ k, Round A (states k) (states (k + 1)))
    (loc : Nat × Nat) (h : loc.2 < (rounds loc.1).actions.length) : Act :=
  (rounds loc.1).actions.get ⟨loc.2, h⟩

private theorem roundActionAt_congr {A : Automaton S Act} {states : Nat → S}
    (rounds : ∀ k, Round A (states k) (states (k + 1)))
    {loc₁ loc₂ : Nat × Nat} (heq : loc₁ = loc₂)
    (h₁ : loc₁.2 < (rounds loc₁.1).actions.length)
    (h₂ : loc₂.2 < (rounds loc₂.1).actions.length) :
    roundActionAt rounds loc₁ h₁ = roundActionAt rounds loc₂ h₂ := by
  subst heq
  rfl

private def concatRounds {A : Automaton S Act} {states : Nat → S}
    (hinit : A.initial (states 0))
    (rounds : ∀ k, Round A (states k) (states (k + 1))) :
    InfiniteExecution A where
  state n :=
    let len := fun k => (rounds k).actions.length
    have hpos : ∀ k, 0 < len k := fun k => (rounds k).nonempty
    roundStateAt rounds (locate len n) (locate_spec hpos n).1
  action n :=
    let len := fun k => (rounds k).actions.length
    have hpos : ∀ k, 0 < len k := fun k => (rounds k).nonempty
    roundActionAt rounds (locate len n) (locate_spec hpos n).1
  init := by
    let len := fun k => (rounds k).actions.length
    have hpos : ∀ k, 0 < len k := fun k => (rounds k).nonempty
    have h0 : locate len 0 = (0, 0) := by
      simpa [roundStart] using locate_at hpos 0 0 (hpos 0)
    have hs : roundStateAt rounds (locate len 0) (locate_spec hpos 0).1 = states 0 := by
      rw [roundStateAt_congr rounds h0 (locate_spec hpos 0).1 (hpos 0)]
      exact (rounds 0).chain.stateAt_zero
    rw [hs]
    exact hinit
  step n := by
    let len := fun k => (rounds k).actions.length
    have hpos : ∀ k, 0 < len k := fun k => (rounds k).nonempty
    obtain ⟨hoff, hn⟩ := locate_spec hpos n
    rcases hloc : locate len n with ⟨k, off⟩
    rw [hloc] at hoff hn
    change off < len k at hoff
    change roundStart len k + off = n at hn
    have hst1 : roundStateAt rounds (locate len n) (locate_spec hpos n).1 =
        (rounds k).chain.stateAt off (Nat.le_of_lt hoff) := by
      rw [roundStateAt_congr rounds hloc (locate_spec hpos n).1 hoff]
      rfl
    have hact : roundActionAt rounds (locate len n) (locate_spec hpos n).1 =
        (rounds k).actions.get ⟨off, hoff⟩ := by
      rw [roundActionAt_congr rounds hloc (locate_spec hpos n).1 hoff]
      rfl
    have hstep := (rounds k).chain.stepAt off hoff
    rw [hst1, hact]
    by_cases hnext : off + 1 < len k
    · have hlocNext : locate len (n + 1) = (k, off + 1) := by
        have hsum : roundStart len k + (off + 1) = n + 1 := by omega
        rw [← hsum]
        exact locate_at hpos k (off + 1) hnext
      have hst2 : roundStateAt rounds (locate len (n + 1)) (locate_spec hpos (n + 1)).1 =
          (rounds k).chain.stateAt (off + 1) hoff := by
        rw [roundStateAt_congr rounds hlocNext (locate_spec hpos (n + 1)).1 hnext]
        rfl
      rw [hst2]
      exact hstep
    · have hoffEq : off + 1 = len k := by omega
      have hlocNext : locate len (n + 1) = (k + 1, 0) := by
        have hsum : roundStart len (k + 1) + 0 = n + 1 := by
          simp only [roundStart]
          omega
        rw [← hsum]
        exact locate_at hpos (k + 1) 0 (hpos (k + 1))
      have hst2 : roundStateAt rounds (locate len (n + 1)) (locate_spec hpos (n + 1)).1 =
          (rounds k).chain.stateAt (off + 1) hoff := by
        rw [roundStateAt_congr rounds hlocNext (locate_spec hpos (n + 1)).1 (hpos (k + 1))]
        change (rounds (k + 1)).chain.stateAt 0 _ = _
        rw [(rounds (k + 1)).chain.stateAt_zero]
        rw [(rounds k).chain.stateAt_congr hoffEq hoff (Nat.le_refl _)]
        exact (rounds k).chain.stateAt_end.symm
      rw [hst2]
      exact hstep

private theorem concatRounds_state_at {A : Automaton S Act} {states : Nat → S}
    (hinit : A.initial (states 0))
    (rounds : ∀ k, Round A (states k) (states (k + 1)))
    (k off : Nat) (hoff : off < (rounds k).actions.length) :
    (concatRounds hinit rounds).state (roundStart (fun j => (rounds j).actions.length) k + off) =
      (rounds k).chain.stateAt off (Nat.le_of_lt hoff) := by
  let len := fun j => (rounds j).actions.length
  have hpos : ∀ j, 0 < len j := fun j => (rounds j).nonempty
  have hloc := locate_at hpos k off hoff
  exact roundStateAt_congr rounds hloc (locate_spec hpos _).1 hoff

private theorem concatRounds_action_at {A : Automaton S Act} {states : Nat → S}
    (hinit : A.initial (states 0))
    (rounds : ∀ k, Round A (states k) (states (k + 1)))
    (k off : Nat) (hoff : off < (rounds k).actions.length) :
    (concatRounds hinit rounds).action (roundStart (fun j => (rounds j).actions.length) k + off) =
      (rounds k).actions.get ⟨off, hoff⟩ := by
  let len := fun j => (rounds j).actions.length
  have hpos : ∀ j, 0 < len j := fun j => (rounds j).nonempty
  have hloc := locate_at hpos k off hoff
  exact roundActionAt_congr rounds hloc (locate_spec hpos _).1 hoff

private theorem drop_eq_get_cons {α : Type} :
    ∀ (xs : List α) (n : Nat) (hn : n < xs.length),
      xs.drop n = xs.get ⟨n, hn⟩ :: xs.drop (n + 1)
  | [], _, hn => absurd hn (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, hn => drop_eq_get_cons xs n (Nat.lt_of_succ_lt_succ hn)

private theorem ofFn_succ_last {α : Type} (f : Nat → α) (k : Nat) :
    (List.ofFn fun i : Fin (k + 1) => f i.val) =
      (List.ofFn fun i : Fin k => f i.val) ++ [f k] := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases h : i < k
    · have hlen : i < (List.ofFn fun j : Fin k => f j.val).length := by simpa using h
      rw [List.getElem_append_left hlen, List.getElem_ofFn]
    · have heq : i = k := by simp at hi; omega
      subst i
      have hle : (List.ofFn fun j : Fin k => f j.val).length ≤ k := by simp
      rw [List.getElem_append_right hle]
      simp

private theorem concatRounds_slice_round {A : Automaton S Act} {states : Nat → S}
    (hinit : A.initial (states 0))
    (rounds : ∀ k, Round A (states k) (states (k + 1))) (k : Nat) :
    (concatRounds hinit rounds).sliceActions
      (roundStart (fun j => (rounds j).actions.length) k) (rounds k).actions.length =
      (rounds k).actions := by
  let exec := concatRounds hinit rounds
  let len := fun j => (rounds j).actions.length
  have aux : ∀ m off, off + m = len k →
      exec.sliceActions (roundStart len k + off) m = (rounds k).actions.drop off := by
    intro m
    induction m with
    | zero =>
      intro off hoff
      have heq : off = (rounds k).actions.length := by omega
      subst heq
      simp [InfiniteExecution.sliceActions]
    | succ m ih =>
      intro off hoff
      have hlt : off < (rounds k).actions.length := by change off + (m + 1) = (rounds k).actions.length at hoff; omega
      simp only [InfiniteExecution.sliceActions]
      rw [concatRounds_action_at hinit rounds k off hlt]
      rw [show roundStart len k + off + 1 = roundStart len k + (off + 1) by omega]
      rw [ih (off + 1) (by omega), ← drop_eq_get_cons (rounds k).actions off hlt]
  simpa using aux (len k) 0 (by omega)

private theorem concatRounds_prefix_trace {A : Automaton S Act} {states : Nat → S}
    (hinit : A.initial (states 0))
    (rounds : ∀ k, Round A (states k) (states (k + 1)))
    (ext : Nat → Act)
    (htr : ∀ k, trace A (rounds k).actions = [ext k]) (k : Nat) :
    trace A ((concatRounds hinit rounds).prefixActions
      (roundStart (fun j => (rounds j).actions.length) k)) =
      List.ofFn fun i : Fin k => ext i.val := by
  induction k with
  | zero => simp [roundStart, InfiniteExecution.prefixActions, InfiniteExecution.sliceActions, trace]
  | succ k ih =>
    simp only [roundStart, InfiniteExecution.prefixActions]
    rw [InfiniteExecution.sliceActions_append]
    simp only [trace, List.filter_append, Nat.zero_add]
    change trace A ((concatRounds hinit rounds).prefixActions
      (roundStart (fun j => (rounds j).actions.length) k)) ++
      trace A ((concatRounds hinit rounds).sliceActions
        (roundStart (fun j => (rounds j).actions.length) k) (rounds k).actions.length) = _
    rw [ih, concatRounds_slice_round, htr k, ofFn_succ_last]

/-- Well-formedness of an infinite external trace with stopping failures:
no `invoke` or `respond` after `stop` on the same port, every `respond` matches
a preceding `invoke` on the same port with no intervening port events, and
between any two `invoke`s on the same port lies a `respond` on that port. -/
def TraceWellFormed (tr : Nat → ExtAction Inv Resp) : Prop :=
  (∀ s j p, tr s = .stop p → s < j →
    (∀ x, tr j ≠ .invoke p x) ∧ (∀ y, tr j ≠ .respond p y)) ∧
  (∀ r p y, tr r = .respond p y →
    ∃ i x, i < r ∧ tr i = .invoke p x ∧
      (∀ m, i < m → m < r → ∀ y', tr m ≠ .respond p y') ∧
      (∀ m, i < m → m < r → ∀ x', tr m ≠ .invoke p x')) ∧
  (∀ i j p x₁ x₂, i < j → tr i = .invoke p x₁ → tr j = .invoke p x₂ →
    ∃ r y, i < r ∧ r < j ∧ tr r = .respond p y)

/-- Sequential replay of a list of invocation indices on an external trace. -/
def replayTraceIndices (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (v : Val) : List Nat → List (Nat × Resp) × Val
  | [] => ([], v)
  | i :: rest =>
    match tr i with
    | .invoke _ x =>
      let (out, next) := spec.apply v x
      let (tail, final) := replayTraceIndices spec tr next rest
      ((i, out) :: tail, final)
    | _ => replayTraceIndices spec tr v rest

/-- Sequential replay of the block schedule through cut `n` on an external trace. -/
def replayTraceThrough (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (blocks : Nat → List Nat) (n : Nat) :
    List (Nat × Resp) × Val :=
  replayTraceIndices spec tr spec.init ((blockSchedule blocks n).map Prod.fst)

/-- Stream-wide atomic witness for an infinite external trace that may include
port stopping failures. Each `perform` cut lies after its invocation and before
both any matching response and any `stop` on the same port. -/
structure AtomicTraceWitness (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) where
  wellFormed : TraceWellFormed tr
  blocks : Nat → List Nat
  invocation : ∀ k i, i ∈ blocks k →
    i < k ∧ ∃ p x, tr i = .invoke p x ∧
      (∀ s, s < k → tr s ≠ .stop p) ∧
      (∀ r, i < r → r < k → ∀ y, tr r ≠ .respond p y)
  distinct : ∀ n, ((blockSchedule blocks n).map Prod.fst).Nodup
  response : ∀ r p y, tr r = .respond p y →
    ∃ i x, i < r ∧ tr i = .invoke p x ∧
      (∀ m, i < m → m < r → ∀ y', tr m ≠ .respond p y') ∧
      (i, y) ∈ (replayTraceThrough spec tr blocks r).1

/-- Wait-free completion property on an infinite external trace: every invocation
at a port that never stops eventually receives a response. -/
def TraceWaitFreeComplete (tr : Nat → ExtAction Inv Resp) : Prop :=
  ∀ i p x, tr i = .invoke p x → (∀ s, tr s ≠ .stop p) →
    ∃ r y, i < r ∧ tr r = .respond p y

private theorem blockSchedule_map_fst_succ (blocks : Nat → List Nat) (k : Nat) :
    (blockSchedule blocks (k + 1)).map Prod.fst =
      (blockSchedule blocks k).map Prod.fst ++ blocks (k + 1) := by
  simp only [blockSchedule, List.map_append, List.map_map]
  congr 1
  exact List.map_id _

private theorem blockSchedule_mono {blocks : Nat → List Nat} {m n : Nat} (h : m ≤ n) :
    ∀ i ∈ (blockSchedule blocks m).map Prod.fst,
      i ∈ (blockSchedule blocks n).map Prod.fst := by
  induction n with
  | zero =>
    have h0 : m = 0 := Nat.eq_zero_of_le_zero h
    subst h0
    intro i hi; exact hi
  | succ n ih =>
    by_cases he : m = n + 1
    · subst he; intro i hi; exact hi
    · intro i hi
      rw [blockSchedule_map_fst_succ]
      exact List.mem_append.mpr (Or.inl (ih (by omega) i hi))

private theorem nodup_append_disjoint {α : Type} {xs ys : List α}
    (h : (xs ++ ys).Nodup) {a : α} (hx : a ∈ xs) (hy : a ∈ ys) : False := by
  induction xs with
  | nil => simp at hx
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1 (List.mem_append.mpr (Or.inr hy))
    · exact ih h.2 hx

private theorem replayTraceIndices_append (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (v : Val) (xs ys : List Nat) :
    replayTraceIndices spec tr v (xs ++ ys) =
      let before := replayTraceIndices spec tr v xs
      let after := replayTraceIndices spec tr before.2 ys
      (before.1 ++ after.1, after.2) := by
  induction xs generalizing v with
  | nil => simp [replayTraceIndices]
  | cons i xs ih =>
    simp only [List.cons_append, replayTraceIndices]
    cases htr : tr i with
    | invoke p x =>
      rcases hres : spec.apply v x with ⟨out, next⟩
      simp only [hres]
      rw [ih next]
      rfl
    | respond _ _ => exact ih v
    | stop _ => exact ih v

private theorem replayTraceIndices_fst_mem {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} {v : Val} {xs : List Nat} {i : Nat} {y : Resp}
    (h : (i, y) ∈ (replayTraceIndices spec tr v xs).1) : i ∈ xs := by
  induction xs generalizing v with
  | nil => simp [replayTraceIndices] at h
  | cons a xs ih =>
    simp only [replayTraceIndices] at h
    cases htr : tr a with
    | invoke p x =>
      rw [htr] at h
      rcases hres : spec.apply v x with ⟨out, next⟩
      simp only [hres] at h
      rcases List.mem_cons.mp h with heq | htail
      · have : i = a := (Prod.mk.inj heq).1
        subst this
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih htail)
    | respond _ _ =>
      rw [htr] at h
      exact List.mem_cons_of_mem _ (ih h)
    | stop _ =>
      rw [htr] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem blockSchedule_lt {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} (w : AtomicTraceWitness spec tr) :
    ∀ n i, i ∈ (blockSchedule w.blocks n).map Prod.fst → i < n := by
  intro n
  induction n with
  | zero => intro i hi; simp [blockSchedule] at hi
  | succ n ih =>
    intro i hi
    rw [blockSchedule_map_fst_succ] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact Nat.lt_succ_of_lt (ih i hi)
    · exact (w.invocation (n + 1) i hi).1

private def OpenBefore (tr : Nat → ExtAction Inv Resp) (k i p : Nat) (x : Inv) : Prop :=
  i < k ∧ tr i = .invoke p x ∧ ∀ r, i < r → r < k → ∀ y, tr r ≠ .respond p y

private theorem openBefore_unique {tr : Nat → ExtAction Inv Resp} (wf : TraceWellFormed tr)
    {k i₁ i₂ p : Nat} {x₁ x₂ : Inv}
    (h₁ : OpenBefore tr k i₁ p x₁) (h₂ : OpenBefore tr k i₂ p x₂) :
    i₁ = i₂ ∧ x₁ = x₂ := by
  have hi : i₁ = i₂ := by
    by_cases hlt : i₁ < i₂
    · obtain ⟨r, y, hr1, hr2, hresp⟩ := wf.2.2 i₁ i₂ p x₁ x₂ hlt h₁.2.1 h₂.2.1
      exact (h₁.2.2 r hr1 (Nat.lt_trans hr2 h₂.1) y hresp).elim
    · by_cases hgt : i₂ < i₁
      · obtain ⟨r, y, hr1, hr2, hresp⟩ := wf.2.2 i₂ i₁ p x₂ x₁ hgt h₂.2.1 h₁.2.1
        exact (h₂.2.2 r hr1 (Nat.lt_trans hr2 h₁.1) y hresp).elim
      · omega
  subst hi
  exact ⟨rfl, (ExtAction.invoke.inj (h₁.2.1.symm.trans h₂.2.1)).2⟩

private structure MidInv (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (w : AtomicTraceWitness spec tr)
    (k : Nat) (performed : List Nat) (s : CanonicalState Val Inv Resp) : Prop where
  val_eq : s.val = (replayTraceIndices spec tr spec.init performed).2
  stopped_iff : ∀ p, s.stopped p = true ↔ ∃ t < k, tr t = .stop p
  phase_invoked : ∀ p x,
    (∃ i, OpenBefore tr k i p x ∧ i ∉ performed) →
    s.phase p = .invoked x
  phase_responded : ∀ p x i y,
    OpenBefore tr k i p x →
    (i, y) ∈ (replayTraceIndices spec tr spec.init performed).1 →
    s.phase p = .responded y
  phase_idle : ∀ p,
    (∀ i x, ¬ OpenBefore tr k i p x) →
    s.phase p = .idle

private abbrev RoundInv (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (w : AtomicTraceWitness spec tr)
    (k : Nat) (s : CanonicalState Val Inv Resp) : Prop :=
  MidInv spec tr w k ((blockSchedule w.blocks k).map Prod.fst) s

private theorem roundInv_zero (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (w : AtomicTraceWitness spec tr) :
    RoundInv spec tr w 0 (initialState spec) := by
  refine ⟨rfl, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro p
    constructor
    · intro h; simp [initialState] at h
    · rintro ⟨t, ht, _⟩; exact absurd ht (Nat.not_lt_zero _)
  · intro p x ⟨i, hi, _⟩; exact absurd hi.1 (Nat.not_lt_zero _)
  · intro p x i y hi _; exact absurd hi.1 (Nat.not_lt_zero _)

private theorem stopped_false_iff {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} {w : AtomicTraceWitness spec tr}
    {k : Nat} {perf : List Nat} {s : CanonicalState Val Inv Resp}
    (inv : MidInv spec tr w k perf s) {p : Nat}
    (hno : ∀ t < k, tr t ≠ .stop p) :
    s.stopped p = false := by
  cases hb : s.stopped p with
  | false => rfl
  | true =>
    obtain ⟨t, ht, hst⟩ := (inv.stopped_iff p).mp hb
    exact (hno t ht hst).elim

private structure PerformResult (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (w : AtomicTraceWitness spec tr)
    (k : Nat) (perf xs : List Nat) (start : CanonicalState Val Inv Resp) where
  finish : CanonicalState Val Inv Resp
  inv : MidInv spec tr w (k + 1) (perf ++ xs) finish
  actions : List (CanonicalAction Inv Resp)
  chain : StepChain (canonicalAutomaton spec) start actions finish
  allPerform : ∀ a ∈ actions, ∃ p, a = .perform p

private def buildPerformBlock {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} (w : AtomicTraceWitness spec tr) (k : Nat) :
    (xs : List Nat) → (perf : List Nat) → (start : CanonicalState Val Inv Resp) →
    (∀ i ∈ xs, i ∈ w.blocks (k + 1)) →
    (perf ++ xs).Nodup →
    MidInv spec tr w (k + 1) perf start →
    PerformResult spec tr w k perf xs start
  | [], perf, start, _, _, hinv =>
    { finish := start
      inv := by simpa using hinv
      actions := []
      chain := .nil start
      allPerform := by simp }
  | i :: xs, perf, start, hsub, hnodup, hinv =>
    match htr : tr i with
    | .invoke p x =>
      have hiBlk : i ∈ w.blocks (k + 1) := hsub i (by simp)
      have hiSpec := w.invocation (k + 1) i hiBlk
      have hpSpec : (∀ s, s < k + 1 → tr s ≠ .stop p) ∧
          (∀ r, i < r → r < k + 1 → ∀ y, tr r ≠ .respond p y) := by
        obtain ⟨_, p', x', htr', hst', hresp'⟩ := hiSpec
        have heq := ExtAction.invoke.inj (htr.symm.trans htr')
        rw [heq.1]
        exact ⟨hst', hresp'⟩
      have hopen : OpenBefore tr (k + 1) i p x := ⟨hiSpec.1, htr, hpSpec.2⟩
      have hnotMem : i ∉ perf := not_mem_of_nodup_append_cons hnodup
      have hstop : start.stopped p = false := stopped_false_iff hinv hpSpec.1
      have hph : start.phase p = .invoked x := hinv.phase_invoked p x ⟨i, hopen, hnotMem⟩
      let res := spec.apply start.val x
      let mid : CanonicalState Val Inv Resp :=
        { start with val := res.2, phase := updateFn start.phase p (.responded res.1) }
      have hstep : CanonicalStep spec start (.perform p) mid :=
        CanonicalStep.perform hstop hph rfl
      have hrepEq : replayTraceIndices spec tr spec.init (perf ++ [i]) =
          ((replayTraceIndices spec tr spec.init perf).1 ++ [(i, res.1)], res.2) := by
        rw [replayTraceIndices_append]
        simp only [replayTraceIndices, htr, ← hinv.val_eq]
        rfl
      have hinvMid : MidInv spec tr w (k + 1) (perf ++ [i]) mid := by
        refine ⟨by rw [hrepEq], hinv.stopped_iff, ?_, ?_, ?_⟩
        · intro q x' ⟨j, hjOpen, hjNot⟩
          have hqp : q ≠ p := by
            intro heq
            subst heq
            have hu := openBefore_unique w.wellFormed hjOpen hopen
            exact hjNot (List.mem_append.mpr (Or.inr (by simp [hu.1])))
          have hjNotPerf : j ∉ perf := fun hm => hjNot (List.mem_append.mpr (Or.inl hm))
          simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_invoked q x' ⟨j, hjOpen, hjNotPerf⟩
        · intro q x' j y' hjOpen hjMem
          rw [hrepEq] at hjMem
          by_cases hqp : q = p
          · subst hqp
            have hu := openBefore_unique w.wellFormed hjOpen hopen
            have hji := hu.1
            subst j
            rcases List.mem_append.mp hjMem with hjOld | hjNew
            · exact (hnotMem (replayTraceIndices_fst_mem hjOld)).elim
            · simp only [List.mem_singleton, Prod.mk.injEq] at hjNew
              rw [hjNew.2]
              simp [mid]
          · have hji : j ≠ i := by
              intro heq
              subst heq
              have hqEq := hjOpen.2.1.symm.trans htr
              exact hqp (ExtAction.invoke.inj hqEq).1
            rcases List.mem_append.mp hjMem with hjOld | hjNew
            · simpa [mid, updateFn_other _ _ _ _ hqp] using
                hinv.phase_responded q x' j y' hjOpen hjOld
            · simp only [List.mem_singleton, Prod.mk.injEq] at hjNew
              exact (hji hjNew.1).elim
        · intro q hnone
          have hqp : q ≠ p := fun heq => hnone i x (heq ▸ hopen)
          simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_idle q hnone
      have hnodupNext : ((perf ++ [i]) ++ xs).Nodup := by
        simpa [List.append_assoc] using hnodup
      let tail := buildPerformBlock w k xs (perf ++ [i]) mid
        (fun j hj => hsub j (List.mem_cons_of_mem _ hj)) hnodupNext hinvMid
      { finish := tail.finish
        inv := by simpa [List.append_assoc] using tail.inv
        actions := .perform p :: tail.actions
        chain := .cons hstep tail.chain
        allPerform := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨p, rfl⟩
          · exact tail.allPerform a ha }
    | .respond _ _ =>
      False.elim (by
        obtain ⟨_, _, _, htr', _, _⟩ := w.invocation (k + 1) i (hsub i (by simp))
        rw [htr] at htr'
        cases htr')
    | .stop _ =>
      False.elim (by
        obtain ⟨_, _, _, htr', _, _⟩ := w.invocation (k + 1) i (hsub i (by simp))
        rw [htr] at htr'
        cases htr')

private structure DummyResult (spec : VariableType Val Inv Resp)
    (s : CanonicalState Val Inv Resp) (ps : List Nat) where
  actions : List (CanonicalAction Inv Resp)
  chain : StepChain (canonicalAutomaton spec) s actions s
  allDummy : ∀ a ∈ actions, ∃ p, a = .dummy p
  hasDummy : ∀ p ∈ ps, CanonicalAction.dummy p ∈ actions

private def buildDummyBlock (spec : VariableType Val Inv Resp)
    (s : CanonicalState Val Inv Resp) :
    (ps : List Nat) → (∀ p ∈ ps, s.stopped p = true) → DummyResult spec s ps
  | [], _ =>
    { actions := []
      chain := .nil s
      allDummy := by simp
      hasDummy := by simp }
  | p :: ps, hst =>
    let tail := buildDummyBlock spec s ps (fun q hq => hst q (List.mem_cons_of_mem _ hq))
    { actions := .dummy p :: tail.actions
      chain := .cons (CanonicalStep.dummy (hst p (by simp))) tail.chain
      allDummy := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨p, rfl⟩
        · exact tail.allDummy a ha
      hasDummy := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (tail.hasDummy q hq) }

private theorem get_mem {α : Type} :
    ∀ (xs : List α) (i : Fin xs.length), xs.get i ∈ xs
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => List.mem_cons_self
  | _ :: xs, ⟨n + 1, h⟩ => List.mem_cons_of_mem _ (get_mem xs ⟨n, Nat.lt_of_succ_lt_succ h⟩)

private theorem exists_get_of_mem {α : Type} {xs : List α} {a : α} (h : a ∈ xs) :
    ∃ (off : Nat) (hoff : off < xs.length), xs.get ⟨off, hoff⟩ = a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨off, hoff, heq⟩ := ih h
      exact ⟨off + 1, Nat.succ_lt_succ hoff, heq⟩

private structure Step1Result (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (w : AtomicTraceWitness spec tr)
    (k : Nat) (start : CanonicalState Val Inv Resp) where
  mid : CanonicalState Val Inv Resp
  step : CanonicalStep spec start (tr k).toCanonical mid
  inv : MidInv spec tr w (k + 1) ((blockSchedule w.blocks k).map Prod.fst) mid
  no_ignore : ∀ p x, (tr k).toCanonical = .invoke p x →
    start.stopped p = false ∧ start.phase p = .idle

private def buildStep1 {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} (w : AtomicTraceWitness spec tr)
    (k : Nat) (start : CanonicalState Val Inv Resp)
    (hinv : RoundInv spec tr w k start) :
    Step1Result spec tr w k start :=
  match htr : tr k with
  | .invoke p x =>
    have hstop : start.stopped p = false := stopped_false_iff hinv (by
      intro t ht hst
      exact (w.wellFormed.1 t k p hst ht).1 x htr)
    have hnoOpen : ∀ i x', ¬ OpenBefore tr k i p x' := by
      intro i x' hi
      obtain ⟨r, y, hr1, hr2, hresp⟩ := w.wellFormed.2.2 i k p x' x hi.1 hi.2.1 htr
      exact hi.2.2 r hr1 hr2 y hresp
    have hidle : start.phase p = .idle := hinv.phase_idle p hnoOpen
    let mid : CanonicalState Val Inv Resp :=
      { start with phase := updateFn start.phase p (.invoked x) }
    have hopenK : OpenBefore tr (k + 1) k p x :=
      ⟨Nat.lt_succ_self k, htr, fun r hr1 hr2 _ _ => by omega⟩
    have hinv1 : MidInv spec tr w (k + 1) ((blockSchedule w.blocks k).map Prod.fst) mid := by
      refine ⟨hinv.val_eq, ?_, ?_, ?_, ?_⟩
      · intro q
        rw [hinv.stopped_iff q]
        constructor
        · rintro ⟨t, ht, hst⟩; exact ⟨t, Nat.lt_succ_of_lt ht, hst⟩
        · rintro ⟨t, ht, hst⟩
          by_cases htk : t = k
          · subst htk; rw [htr] at hst; cases hst
          · exact ⟨t, by omega, hst⟩
      · intro q x' ⟨i, hi, hiNot⟩
        by_cases hqp : q = p
        · subst hqp
          have hu := openBefore_unique w.wellFormed hi hopenK
          rw [hu.2]
          simp [mid]
        · have hi' : OpenBefore tr k i q x' := by
            refine ⟨?_, hi.2.1, fun r hr1 hr2 => hi.2.2 r hr1 (Nat.lt_succ_of_lt hr2)⟩
            by_cases hik : i = k
            · subst hik
              have hiEq := hi.2.1
              rw [htr] at hiEq
              exact (hqp (ExtAction.invoke.inj hiEq).1.symm).elim
            · have := hi.1; omega
          simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_invoked q x' ⟨i, hi', hiNot⟩
      · intro q x' i y hi hmem
        by_cases hqp : q = p
        · subst hqp
          have hu := openBefore_unique w.wellFormed hi hopenK
          have hiEq := hu.1
          subst i
          have hlt := blockSchedule_lt w k k (replayTraceIndices_fst_mem hmem)
          exact (Nat.lt_irrefl k hlt).elim
        · have hi' : OpenBefore tr k i q x' := by
            refine ⟨?_, hi.2.1, fun r hr1 hr2 => hi.2.2 r hr1 (Nat.lt_succ_of_lt hr2)⟩
            by_cases hik : i = k
            · subst hik
              have hiEq := hi.2.1
              rw [htr] at hiEq
              exact (hqp (ExtAction.invoke.inj hiEq).1.symm).elim
            · have := hi.1; omega
          simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_responded q x' i y hi' hmem
      · intro q hnone
        have hqp : q ≠ p := fun heq => hnone k x (heq ▸ hopenK)
        have hnone' : ∀ i x', ¬ OpenBefore tr k i q x' := by
          intro i x' hi
          refine hnone i x' ⟨Nat.lt_succ_of_lt hi.1, hi.2.1, ?_⟩
          intro r hr1 hr2 y hresp
          by_cases hrk : r = k
          · subst hrk; rw [htr] at hresp; cases hresp
          · exact hi.2.2 r hr1 (by omega) y hresp
        simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_idle q hnone'
    { mid := mid
      step := by rw [htr]; exact CanonicalStep.invoke_ok hstop hidle
      inv := hinv1
      no_ignore := by
        intro q x' hact
        rw [htr] at hact
        have heq := CanonicalAction.invoke.inj hact
        rw [← heq.1]
        exact ⟨hstop, hidle⟩ }
  | .respond p y =>
    have hstop : start.stopped p = false := stopped_false_iff hinv (by
      intro t ht hst
      exact (w.wellFormed.1 t k p hst ht).2 y htr)
    have hph : start.phase p = .responded y := by
      obtain ⟨i, x, hik, hti, hnoResp, hmem⟩ := w.response k p y htr
      exact hinv.phase_responded p x i y ⟨hik, hti, hnoResp⟩ hmem
    let mid : CanonicalState Val Inv Resp :=
      { start with phase := updateFn start.phase p .idle }
    have hnoOpenP : ∀ i x', ¬ OpenBefore tr (k + 1) i p x' := by
      intro i x' hi
      by_cases hik : i = k
      · subst hik
        have hiEq := hi.2.1
        rw [htr] at hiEq
        cases hiEq
      · exact hi.2.2 k (by have := hi.1; omega) (Nat.lt_succ_self k) y htr
    have hinv1 : MidInv spec tr w (k + 1) ((blockSchedule w.blocks k).map Prod.fst) mid := by
      refine ⟨hinv.val_eq, ?_, ?_, ?_, ?_⟩
      · intro q
        rw [hinv.stopped_iff q]
        constructor
        · rintro ⟨t, ht, hst⟩; exact ⟨t, Nat.lt_succ_of_lt ht, hst⟩
        · rintro ⟨t, ht, hst⟩
          by_cases htk : t = k
          · subst htk; rw [htr] at hst; cases hst
          · exact ⟨t, by omega, hst⟩
      · intro q x' ⟨i, hi, hiNot⟩
        have hqp : q ≠ p := fun heq => hnoOpenP i x' (heq ▸ hi)
        have hi' : OpenBefore tr k i q x' := by
          refine ⟨?_, hi.2.1, fun r hr1 hr2 => hi.2.2 r hr1 (Nat.lt_succ_of_lt hr2)⟩
          by_cases hik : i = k
          · subst hik
            have hiEq := hi.2.1
            rw [htr] at hiEq
            cases hiEq
          · have := hi.1; omega
        simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_invoked q x' ⟨i, hi', hiNot⟩
      · intro q x' i y' hi hmem
        have hqp : q ≠ p := fun heq => hnoOpenP i x' (heq ▸ hi)
        have hi' : OpenBefore tr k i q x' := by
          refine ⟨?_, hi.2.1, fun r hr1 hr2 => hi.2.2 r hr1 (Nat.lt_succ_of_lt hr2)⟩
          by_cases hik : i = k
          · subst hik
            have hiEq := hi.2.1
            rw [htr] at hiEq
            cases hiEq
          · have := hi.1; omega
        simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_responded q x' i y' hi' hmem
      · intro q hnone
        by_cases hqp : q = p
        · subst hqp; simp [mid]
        · have hnone' : ∀ i x', ¬ OpenBefore tr k i q x' := by
            intro i x' hi
            refine hnone i x' ⟨Nat.lt_succ_of_lt hi.1, hi.2.1, ?_⟩
            intro r hr1 hr2 y' hresp
            by_cases hrk : r = k
            · subst hrk
              rw [htr] at hresp
              exact hqp (ExtAction.respond.inj hresp).1.symm
            · exact hi.2.2 r hr1 (by omega) y' hresp
          simpa [mid, updateFn_other _ _ _ _ hqp] using hinv.phase_idle q hnone'
    { mid := mid
      step := by rw [htr]; exact CanonicalStep.respond hstop hph
      inv := hinv1
      no_ignore := by intro _ _ hact; rw [htr] at hact; cases hact }
  | .stop p =>
    let mid : CanonicalState Val Inv Resp :=
      { start with stopped := updateFn start.stopped p true }
    have hopenIff : ∀ i q x', OpenBefore tr (k + 1) i q x' ↔ OpenBefore tr k i q x' := by
      intro i q x'
      constructor
      · intro hi
        refine ⟨?_, hi.2.1, fun r hr1 hr2 => hi.2.2 r hr1 (Nat.lt_succ_of_lt hr2)⟩
        by_cases hik : i = k
        · subst hik
          have hiEq := hi.2.1
          rw [htr] at hiEq
          cases hiEq
        · have := hi.1; omega
      · intro hi
        refine ⟨Nat.lt_succ_of_lt hi.1, hi.2.1, ?_⟩
        intro r hr1 hr2 y hresp
        by_cases hrk : r = k
        · subst hrk; rw [htr] at hresp; cases hresp
        · exact hi.2.2 r hr1 (by omega) y hresp
    have hinv1 : MidInv spec tr w (k + 1) ((blockSchedule w.blocks k).map Prod.fst) mid := by
      refine ⟨hinv.val_eq, ?_, ?_, ?_, ?_⟩
      · intro q
        by_cases hqp : q = p
        · subst hqp
          simp only [mid, updateFn_same, true_iff]
          exact ⟨k, Nat.lt_succ_self k, htr⟩
        · simp only [mid, updateFn_other _ _ _ _ hqp, hinv.stopped_iff q]
          constructor
          · rintro ⟨t, ht, hst⟩; exact ⟨t, Nat.lt_succ_of_lt ht, hst⟩
          · rintro ⟨t, ht, hst⟩
            by_cases htk : t = k
            · subst htk; rw [htr] at hst; exact (hqp (ExtAction.stop.inj hst).symm).elim
            · exact ⟨t, by omega, hst⟩
      · intro q x' ⟨i, hi, hiNot⟩
        exact hinv.phase_invoked q x' ⟨i, (hopenIff i q x').mp hi, hiNot⟩
      · intro q x' i y hi hmem
        exact hinv.phase_responded q x' i y ((hopenIff i q x').mp hi) hmem
      · intro q hnone
        exact hinv.phase_idle q (fun i x' hi => hnone i x' ((hopenIff i q x').mpr hi))
    { mid := mid
      step := by rw [htr]; exact CanonicalStep.stop
      inv := hinv1
      no_ignore := by intro _ _ hact; rw [htr] at hact; cases hact }

private structure RoundBuild (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (w : AtomicTraceWitness spec tr)
    (k : Nat) (start : CanonicalState Val Inv Resp) where
  finish : CanonicalState Val Inv Resp
  inv : RoundInv spec tr w (k + 1) finish
  round : Round (canonicalAutomaton spec) start finish
  head_eq : round.actions.get ⟨0, round.nonempty⟩ = (tr k).toCanonical
  tail_internal : ∀ (off : Nat) (h : off < round.actions.length),
    0 < off → external (canonicalAutomaton spec) (round.actions.get ⟨off, h⟩) = false
  trace_eq : trace (canonicalAutomaton spec) round.actions = [(tr k).toCanonical]
  no_ignore : ∀ (off : Nat) (h : off < round.actions.length) p x,
    round.actions.get ⟨off, h⟩ = .invoke p x →
    (round.chain.stateAt off (Nat.le_of_lt h)).stopped p = false ∧
    (round.chain.stateAt off (Nat.le_of_lt h)).phase p = .idle
  dummy_mem : ∀ p, p < k + 1 → finish.stopped p = true →
    CanonicalAction.dummy p ∈ round.actions

private def buildRound {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} (w : AtomicTraceWitness spec tr)
    (k : Nat) (start : CanonicalState Val Inv Resp)
    (hinv : RoundInv spec tr w k start) :
    RoundBuild spec tr w k start :=
  let s1 := buildStep1 w k start hinv
  have hnodup : ((blockSchedule w.blocks k).map Prod.fst ++ w.blocks (k + 1)).Nodup := by
    rw [← blockSchedule_map_fst_succ]
    exact w.distinct (k + 1)
  let perfRes := buildPerformBlock w k (w.blocks (k + 1))
    ((blockSchedule w.blocks k).map Prod.fst) s1.mid (fun _ h => h) hnodup s1.inv
  let stoppedList := (List.range (k + 1)).filter (fun p => perfRes.finish.stopped p)
  have hstopped : ∀ p ∈ stoppedList, perfRes.finish.stopped p = true :=
    fun p hp => (List.mem_filter.mp hp).2
  let dummyRes := buildDummyBlock spec perfRes.finish stoppedList hstopped
  let tailActs := perfRes.actions ++ dummyRes.actions
  let allActs := (tr k).toCanonical :: tailActs
  let allChain : StepChain (canonicalAutomaton spec) start allActs perfRes.finish :=
    .cons s1.step (perfRes.chain.append dummyRes.chain)
  have hTailInt : ∀ a ∈ tailActs, external (canonicalAutomaton spec) a = false := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨p, rfl⟩ := perfRes.allPerform a ha; rfl
    · obtain ⟨p, rfl⟩ := dummyRes.allDummy a ha; rfl
  have hHeadExt : external (canonicalAutomaton spec) (tr k).toCanonical = true := by
    cases tr k <;> rfl
  have hTailNil : tailActs.filter (external (canonicalAutomaton spec)) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by rw [hTailInt a ha]; decide)
  { finish := perfRes.finish
    inv := by
      unfold RoundInv
      rw [blockSchedule_map_fst_succ]
      exact perfRes.inv
    round := { actions := allActs, nonempty := Nat.zero_lt_succ _, chain := allChain }
    head_eq := rfl
    tail_internal := by
      intro off h hpos
      cases off with
      | zero => exact absurd hpos (Nat.lt_irrefl 0)
      | succ off =>
        exact hTailInt _ (get_mem tailActs ⟨off, Nat.lt_of_succ_lt_succ h⟩)
    trace_eq := by
      simp [trace, allActs, hHeadExt, hTailNil]
    no_ignore := by
      intro off h p x hact
      cases off with
      | zero =>
        exact s1.no_ignore p x hact
      | succ off =>
        have hfalse := hTailInt _ (get_mem tailActs ⟨off, Nat.lt_of_succ_lt_succ h⟩)
        change tailActs.get ⟨off, Nat.lt_of_succ_lt_succ h⟩ = .invoke p x at hact
        rw [hact] at hfalse
        cases hfalse
    dummy_mem := by
      intro p hlt hst
      apply List.mem_cons_of_mem
      apply List.mem_append.mpr
      exact Or.inr (dummyRes.hasDummy p (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hst⟩)) }

private theorem wellFormedInfiniteInputs_of_no_ignore {spec : VariableType Val Inv Resp}
    {exec : InfiniteExecution (canonicalAutomaton spec)}
    (hNoIgn : ∀ n p x, exec.action n = .invoke p x →
      (exec.state n).stopped p = false ∧ (exec.state n).phase p = .idle) :
    WellFormedInfiniteInputs exec := by
  have aux : ∀ n, WellFormedInputs (exec.prefixActions n) ∧
      (∀ p, activeAfter (fun _ => false) (exec.prefixActions n) p = false ↔
        (exec.state n).phase p = .idle) ∧
      (∀ p, haltedAfter (fun _ => false) (exec.prefixActions n) p = (exec.state n).stopped p) := by
    intro n
    induction n with
    | zero =>
      refine ⟨trivial, fun p => ⟨fun _ => exec.init.2.1 p, fun _ => rfl⟩,
        fun p => (exec.init.2.2 p).symm⟩
    | succ n ih =>
      obtain ⟨hwfN, hActN, hHaltN⟩ := ih
      rw [exec.prefixActions_succ]
      have hwfStep : WellFormedInputsFrom
          (activeAfter (fun _ => false) (exec.prefixActions n))
          (haltedAfter (fun _ => false) (exec.prefixActions n)) [exec.action n] := by
        cases hact : exec.action n with
        | invoke p x =>
          obtain ⟨hstop, hidle⟩ := hNoIgn n p x hact
          exact ⟨(hActN p).mpr hidle, (hHaltN p).trans hstop, trivial⟩
        | respond _ _ => trivial
        | stop _ => trivial
        | perform _ => trivial
        | dummy _ => trivial
      have hwfNext : WellFormedInputs (exec.prefixActions n ++ [exec.action n]) :=
        (wellFormedInputsFrom_append _ _ _ _).mpr ⟨hwfN, hwfStep⟩
      have hAct0 : ∀ q, (fun _ => false) q = false ↔ (exec.state 0).phase q = .idle := fun q =>
        ⟨fun _ => exec.init.2.1 q, fun _ => rfl⟩
      have hHalt0 : ∀ q, (fun _ => false) q = (exec.state 0).stopped q := fun q =>
        (exec.init.2.2 q).symm
      have hrunNext : Execution (canonicalAutomaton spec) (exec.state 0)
          (exec.prefixActions n ++ [exec.action n]) (exec.state (n + 1)) := by
        rw [← exec.prefixActions_succ]
        exact (exec.prefix_execution (n + 1)).2
      obtain ⟨hAct1, hHalt1⟩ := execution_tracks_active_halted hrunNext hAct0 hHalt0 hwfNext
      exact ⟨hwfNext, hAct1, hHalt1⟩
  intro n
  exact (aux n).1

/-- Infinite fair converse (with stops): every infinite well-formed external
trace with an `AtomicTraceWitness` and the wait-free completion property is
realized by a weakly fair, well-formed infinite canonical execution whose
external actions match `tr` exactly (and whose internal steps are `perform` and
`dummy`). -/
theorem realize_atomic_trace {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp}
    (w : AtomicTraceWitness spec tr)
    (complete : TraceWaitFreeComplete tr) :
    ∃ (exec : InfiniteExecution (canonicalAutomaton spec)) (starts : Nat → Nat),
      WeaklyFair spec exec ∧
      WellFormedInfiniteInputs exec ∧
      (∀ k, exec.action (starts k) = (tr k).toCanonical) ∧
      (∀ n, (∀ k, n ≠ starts k) → external (canonicalAutomaton spec) (exec.action n) = false) ∧
      (∀ k, trace (canonicalAutomaton spec) (exec.prefixActions (starts k)) =
        List.ofFn fun i : Fin k => (tr i.val).toCanonical) := by
  classical
  let seq : (k : Nat) → { s : CanonicalState Val Inv Resp // RoundInv spec tr w k s } :=
    Nat.rec ⟨initialState spec, roundInv_zero spec tr w⟩
      (fun k cur => let b := buildRound w k cur.val cur.property; ⟨b.finish, b.inv⟩)
  let builds : ∀ k, RoundBuild spec tr w k (seq k).val :=
    fun k => buildRound w k (seq k).val (seq k).property
  let rounds : ∀ k, Round (canonicalAutomaton spec) (seq k).val (seq (k + 1)).val :=
    fun k => (builds k).round
  have hinit : (canonicalAutomaton spec).initial (seq 0).val := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  let exec := concatRounds hinit rounds
  let len := fun k => (rounds k).actions.length
  have hpos : ∀ k, 0 < len k := fun k => (rounds k).nonempty
  let starts := roundStart len
  have hActionAt : ∀ k, exec.action (starts k) = (tr k).toCanonical := by
    intro k
    have h := concatRounds_action_at hinit rounds k 0 (hpos k)
    simpa [exec, starts, Nat.add_zero] using h.trans (builds k).head_eq
  have hStateAt : ∀ k, exec.state (starts k) = (seq k).val := by
    intro k
    have h := concatRounds_state_at hinit rounds k 0 (hpos k)
    simpa [exec, starts, Nat.add_zero] using h.trans (rounds k).chain.stateAt_zero
  have hInternal : ∀ n, (∀ k, n ≠ starts k) →
      external (canonicalAutomaton spec) (exec.action n) = false := by
    intro n hne
    obtain ⟨hoff, hn⟩ := locate_spec hpos n
    rcases hloc : locate len n with ⟨k, off⟩
    rw [hloc] at hoff hn
    have hgt : 0 < off := by
      cases off with
      | zero => exact (hne k (by simpa [starts] using hn.symm)).elim
      | succ _ => exact Nat.zero_lt_succ _
    have hact : exec.action n = (rounds k).actions.get ⟨off, hoff⟩ := by
      rw [← hn]
      exact concatRounds_action_at hinit rounds k off hoff
    rw [hact]
    exact (builds k).tail_internal off hoff hgt
  have hTrace : ∀ k, trace (canonicalAutomaton spec) (exec.prefixActions (starts k)) =
      List.ofFn fun i : Fin k => (tr i.val).toCanonical :=
    concatRounds_prefix_trace hinit rounds (fun k => (tr k).toCanonical) (fun k => (builds k).trace_eq)
  have hNoIgn : ∀ n p x, exec.action n = .invoke p x →
      (exec.state n).stopped p = false ∧ (exec.state n).phase p = .idle := by
    intro n p x hact
    obtain ⟨hoff, hn⟩ := locate_spec hpos n
    rcases hloc : locate len n with ⟨k, off⟩
    rw [hloc] at hoff hn
    rw [← hn] at hact ⊢
    rw [concatRounds_action_at hinit rounds k off hoff] at hact
    rw [concatRounds_state_at hinit rounds k off hoff]
    exact (builds k).no_ignore off hoff p x hact
  have hFair : WeaklyFair spec exec := by
    intro p t₀ hena
    by_cases hstop : ∃ s, tr s = .stop p
    · obtain ⟨s, hs⟩ := hstop
      let k := max (max t₀ (s + 1)) p
      have hkt0 : t₀ ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hsk : s < k + 1 := by omega
      have hpk : p < k + 1 := by omega
      have hfinStop : (builds k).finish.stopped p = true :=
        ((builds k).inv.stopped_iff p).mpr ⟨s, hsk, hs⟩
      have hmem : CanonicalAction.dummy p ∈ (rounds k).actions :=
        (builds k).dummy_mem p hpk hfinStop
      obtain ⟨off, hoff, hget⟩ := exists_get_of_mem hmem
      refine ⟨starts k + off, ?_, ?_⟩
      · have hkStart : k ≤ starts k := le_roundStart hpos k
        omega
      · rw [concatRounds_action_at hinit rounds k off hoff, hget]
        rfl
    · have hnever : ∀ s, tr s ≠ .stop p := fun s h => hstop ⟨s, h⟩
      have ht0Start : t₀ ≤ starts t₀ := le_roundStart hpos t₀
      have henaT0 : TaskEnabled spec p (seq t₀).val := by
        rw [← hStateAt t₀]
        exact hena (starts t₀) ht0Start
      have hstopFalse : (seq t₀).val.stopped p = false :=
        stopped_false_iff (seq t₀).property (fun t _ => hnever t)
      have hnotIdle : (seq t₀).val.phase p ≠ .idle := fun hidle =>
        not_taskEnabled_of_idle hstopFalse hidle henaT0
      have hexOpen : ∃ i x, OpenBefore tr t₀ i p x := by
        apply Classical.byContradiction
        intro hnone
        exact hnotIdle ((seq t₀).property.phase_idle p (fun i x hi => hnone ⟨i, x, hi⟩))
      obtain ⟨i, x, hiOpen⟩ := hexOpen
      obtain ⟨r, y, hir, htrR⟩ := complete i p x hiOpen.2.1 hnever
      have hrGe : t₀ ≤ r := by
        apply Nat.le_of_not_gt
        intro hlt
        exact hiOpen.2.2 r hir hlt y htrR
      have hrStart : t₀ ≤ starts r := Nat.le_trans hrGe (le_roundStart hpos r)
      refine ⟨starts r, hrStart, ?_⟩
      rw [hActionAt r, htrR]
      rfl
  exact ⟨exec, starts, hFair, wellFormedInfiniteInputs_of_no_ignore hNoIgn,
    hActionAt, hInternal, hTrace⟩

private theorem replayTraceIndices_eq_replayIndices (spec : VariableType Val Inv Resp)
    (stream : Nat → Event Inv Resp) (v : Val) (xs : List Nat) :
    replayTraceIndices spec (fun n => eventToExtAction (stream n)) v xs =
      replayIndices spec.apply stream v xs := by
  induction xs generalizing v with
  | nil => rfl
  | cons i rest ih =>
    cases h : stream i with
    | invoke key x =>
      rcases hres : spec.apply v x with ⟨out, next⟩
      simp only [replayTraceIndices, replayIndices, eventToExtAction, h, hres]
      have htail := ih next
      simp only [eventToExtAction] at htail
      rw [htail]
    | respond key y =>
      simp only [replayTraceIndices, replayIndices, eventToExtAction, h]
      exact ih v

private theorem streamWellFormed_to_traceWellFormed {stream : Nat → Event Inv Resp}
    (wf : StreamWellFormed stream) :
    TraceWellFormed (fun n => eventToExtAction (stream n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s _ _ hst
    cases hs : stream s <;> simp [hs, eventToExtAction] at hst
  · intro r p y hr
    cases hsr : stream r with
    | invoke _ _ => simp [hsr, eventToExtAction] at hr
    | respond key y' =>
      change eventToExtAction (stream r) = _ at hr
      rw [hsr] at hr
      have heq := ExtAction.respond.inj hr
      rcases key with ⟨q, id⟩
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨i, hir, hk, hinv⟩ := wf.2.1 r (by simp [hsr, Event.isInvocation])
      cases hsi : stream i with
      | respond _ _ => rw [hsi] at hinv; cases hinv
      | invoke ki x =>
        rw [hsi, hsr] at hk
        simp only [Event.key] at hk
        subst hk
        have hnoInv : ∀ m, i < m → m < r → ∀ x', eventToExtAction (stream m) ≠ .invoke q x' := by
          intro m him hmr x' hm
          cases hsm : stream m with
          | respond _ _ => rw [hsm] at hm; cases hm
          | invoke km xm =>
            rw [hsm] at hm
            have hp : km.process = q := (ExtAction.invoke.inj hm).1
            obtain ⟨r', hr1, hr2, hrk, hrt⟩ := wf.2.2 i m
              ⟨him, by rw [hsi]; rfl, by rw [hsm]; rfl, by rw [hsi, hsm]; exact hp.symm⟩
            have hreq : r' = r := wf.1 r' r (hrk.trans (by rw [hsi, hsr]; rfl))
              (hrt.trans (by simp [hsr, Event.isInvocation]))
            omega
        have hnoResp : ∀ m, i < m → m < r → ∀ y'', eventToExtAction (stream m) ≠ .respond q y'' := by
          intro m him hmr y'' hm
          cases hsm : stream m with
          | invoke _ _ => rw [hsm] at hm; cases hm
          | respond km ym =>
            rw [hsm] at hm
            have hp : km.process = q := (ExtAction.respond.inj hm).1
            obtain ⟨i', hi'm, hi'k, hi't⟩ := wf.2.1 m (by rw [hsm]; rfl)
            cases hsi' : stream i' with
            | respond _ _ => rw [hsi'] at hi't; cases hi't
            | invoke ki' xi' =>
              rw [hsi', hsm] at hi'k
              simp only [Event.key] at hi'k
              subst ki'
              by_cases hlt : i' < i
              · obtain ⟨r', hr1, hr2, hrk, hrt⟩ := wf.2.2 i' i
                  ⟨hlt, by rw [hsi']; rfl, by rw [hsi]; rfl, by rw [hsi', hsi]; exact hp⟩
                have hreq : r' = m := wf.1 r' m (hrk.trans (by rw [hsi', hsm]; rfl))
                  (hrt.trans (by rw [hsm]; rfl))
                omega
              · by_cases heqi : i' = i
                · subst heqi
                  have hkEq : km = ⟨q, id⟩ := (Event.invoke.inj (hsi'.symm.trans hsi)).1
                  have hreq : m = r := wf.1 m r (by rw [hsm, hsr, hkEq]; rfl)
                    (by rw [hsm, hsr]; rfl)
                  omega
                · exact hnoInv i' (by omega) (Nat.lt_trans hi'm hmr) xi'
                    (by rw [hsi']; simp [eventToExtAction, hp])
        exact ⟨i, x, hir, by simp [hsi, eventToExtAction], hnoResp, hnoInv⟩
  · intro i j p x₁ x₂ hij hi hj
    cases hsi : stream i with
    | respond _ _ => simp [hsi, eventToExtAction] at hi
    | invoke ki xi =>
      cases hsj : stream j with
      | respond _ _ => simp [hsj, eventToExtAction] at hj
      | invoke kj xj =>
        change eventToExtAction (stream i) = _ at hi
        change eventToExtAction (stream j) = _ at hj
        rw [hsi] at hi; rw [hsj] at hj
        have hpi : ki.process = p := (ExtAction.invoke.inj hi).1
        have hpj : kj.process = p := (ExtAction.invoke.inj hj).1
        obtain ⟨r, hr1, hr2, hrk, hrt⟩ := wf.2.2 i j
          ⟨hij, by rw [hsi]; rfl, by rw [hsj]; rfl, by rw [hsi, hsj]; exact hpi.trans hpj.symm⟩
        cases hsr : stream r with
        | invoke _ _ => rw [hsr] at hrt; cases hrt
        | respond kr yr =>
          rw [hsr, hsi] at hrk
          simp only [Event.key] at hrk
          exact ⟨r, yr, hr1, hr2, by simp [hsr, eventToExtAction, hrk, hpi]⟩

private def atomicTraceWitness_of_infinite {spec : VariableType Val Inv Resp}
    {stream : Nat → Event Inv Resp}
    (w : InfiniteIntervalWitness spec.apply spec.init stream) :
    AtomicTraceWitness spec (fun n => eventToExtAction (stream n)) where
  wellFormed := streamWellFormed_to_traceWellFormed w.wellFormed
  blocks := w.blocks
  invocation := by
    intro k i hi
    obtain ⟨hik, key, x, hsi⟩ := w.invocation k i hi
    refine ⟨hik, key.process, x, by rw [hsi]; rfl, ?_, ?_⟩
    · intro s _ hst
      cases hs : stream s <;> simp [hs, eventToExtAction] at hst
    · intro r hir hrk y hr
      cases hsr : stream r with
      | invoke _ _ => simp [hsr, eventToExtAction] at hr
      | respond kr yr =>
        change eventToExtAction (stream r) = _ at hr
        rw [hsr] at hr
        have hp : kr.process = key.process := (ExtAction.respond.inj hr).1
        obtain ⟨i', x', hsi', hmem'⟩ := w.response r kr yr hsr
        have hmemSched : i' ∈ (blockSchedule w.blocks r).map Prod.fst := by
          rw [replayThrough, ← replayTraceIndices_eq_replayIndices] at hmem'
          exact replayTraceIndices_fst_mem hmem'
        have hi'lt : i' < r := by
          have aux : ∀ n j, j ∈ (blockSchedule w.blocks n).map Prod.fst → j < n := by
            intro n
            induction n with
            | zero => intro j hj; simp [blockSchedule] at hj
            | succ n ih =>
              intro j hj
              rw [blockSchedule_map_fst_succ] at hj
              rcases List.mem_append.mp hj with hj | hj
              · exact Nat.lt_succ_of_lt (ih j hj)
              · exact (w.invocation (n + 1) j hj).1
          exact aux r i' hmemSched
        by_cases hlt : i' < i
        · obtain ⟨r', hr1, hr2, hrk', hrt'⟩ := w.wellFormed.2.2 i' i
            ⟨hlt, by rw [hsi']; rfl, by rw [hsi]; rfl, by rw [hsi', hsi]; exact hp⟩
          have hreq : r' = r := w.wellFormed.1 r' r (hrk'.trans (by rw [hsi', hsr]; rfl))
            (hrt'.trans (by simp [hsr, Event.isInvocation]))
          omega
        · by_cases heq : i' = i
          · subst heq
            have hkPos : 1 ≤ k := by omega
            have hpred : k = (k - 1) + 1 := by omega
            have hmemPrev : i' ∈ (blockSchedule w.blocks (k - 1)).map Prod.fst :=
              blockSchedule_mono (by omega) i' hmemSched
            have hnd : ((blockSchedule w.blocks (k - 1)).map Prod.fst ++ w.blocks k).Nodup := by
              have h := w.distinct k
              rw [hpred, blockSchedule_map_fst_succ] at h
              simpa [← hpred] using h
            exact nodup_append_disjoint hnd hmemPrev hi
          · obtain ⟨r₀, hr1, hr2, hrk0, hrt0⟩ := w.wellFormed.2.2 i i'
              ⟨by omega, by rw [hsi]; rfl, by rw [hsi']; rfl, by rw [hsi, hsi']; exact hp.symm⟩
            cases hsr0 : stream r₀ with
            | invoke _ _ => rw [hsr0] at hrt0; cases hrt0
            | respond kr0 yr0 =>
              rw [hsr0, hsi] at hrk0
              simp only [Event.key] at hrk0
              subst kr0
              obtain ⟨i₀, _, hsi0, hmem0⟩ := w.response r₀ key yr0 hsr0
              have hi0eq : i₀ = i := w.wellFormed.1 i₀ i (by rw [hsi0, hsi]; rfl)
                (by rw [hsi0, hsi]; rfl)
              subst hi0eq
              have hmemSched0 : i₀ ∈ (blockSchedule w.blocks r₀).map Prod.fst := by
                rw [replayThrough, ← replayTraceIndices_eq_replayIndices] at hmem0
                exact replayTraceIndices_fst_mem hmem0
              have hpred : k = (k - 1) + 1 := by omega
              have hmemPrev : i₀ ∈ (blockSchedule w.blocks (k - 1)).map Prod.fst :=
                blockSchedule_mono (by omega) i₀ hmemSched0
              have hnd : ((blockSchedule w.blocks (k - 1)).map Prod.fst ++ w.blocks k).Nodup := by
                have h := w.distinct k
                rw [hpred, blockSchedule_map_fst_succ] at h
                simpa [← hpred] using h
              exact nodup_append_disjoint hnd hmemPrev hi
  distinct := w.distinct
  response := by
    intro r p y hr
    cases hsr : stream r with
    | invoke _ _ => simp [hsr, eventToExtAction] at hr
    | respond key y' =>
      change eventToExtAction (stream r) = _ at hr
      rw [hsr] at hr
      have heq := ExtAction.respond.inj hr
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨i, x, hsi, hmem⟩ := w.response r key y' hsr
      have hmem' : (i, y') ∈
          (replayTraceThrough spec (fun n => eventToExtAction (stream n)) w.blocks r).1 := by
        simpa [replayTraceThrough, replayThrough, replayTraceIndices_eq_replayIndices] using hmem
      have hiltr : i < r := by
        have hms := replayTraceIndices_fst_mem hmem'
        have aux : ∀ n j, j ∈ (blockSchedule w.blocks n).map Prod.fst → j < n := by
          intro n
          induction n with
          | zero => intro j hj; simp [blockSchedule] at hj
          | succ n ih =>
            intro j hj
            rw [blockSchedule_map_fst_succ] at hj
            rcases List.mem_append.mp hj with hj | hj
            · exact Nat.lt_succ_of_lt (ih j hj)
            · exact (w.invocation (n + 1) j hj).1
        exact aux r i hms
      obtain ⟨i₁, x₁, hi₁r, hti₁, hnoResp, hnoInv⟩ :=
        (streamWellFormed_to_traceWellFormed w.wellFormed).2.1 r key.process y' (by simp [hsr, eventToExtAction])
      have hiEq : i = i₁ := by
        cases hsi₁ : stream i₁ with
        | respond _ _ => simp [hsi₁, eventToExtAction] at hti₁
        | invoke k₁ x₁' =>
          change eventToExtAction (stream i₁) = _ at hti₁
          rw [hsi₁] at hti₁
          have hp₁ : k₁.process = key.process := (ExtAction.invoke.inj hti₁).1
          by_cases hlt : i < i₁
          · obtain ⟨r', hr1, hr2, hrk', hrt'⟩ := w.wellFormed.2.2 i i₁
              ⟨hlt, by rw [hsi]; rfl, by rw [hsi₁]; rfl, by rw [hsi, hsi₁]; exact hp₁.symm⟩
            have hreq : r' = r := w.wellFormed.1 r' r (hrk'.trans (by rw [hsi, hsr]; rfl))
              (hrt'.trans (by simp [hsr, Event.isInvocation]))
            omega
          · by_cases hgt : i₁ < i
            · exact (hnoInv i hgt hiltr x (by simp [hsi, eventToExtAction])).elim
            · omega
      subst hiEq
      exact ⟨i, x, hiltr, by simp [hsi, eventToExtAction], hnoResp, hmem'⟩

/-- Infinite fair converse for failure-free streams from finite-prefix
linearizability (reusing `infiniteIntervalWitness_of_linearizable_prefixes`):
every stream whose finite prefixes are linearizable and whose invocations all
complete is realized by a weakly fair, well-formed canonical execution. -/
theorem realize_linearizable_stream {spec : VariableType Val Inv Resp}
    {stream : Nat → Event Inv Resp}
    (prefixes : ∀ n, ∃ ops,
      Linearization (DeterministicStep spec.apply) spec.init (streamPrefix stream n) ops)
    (complete : ∀ i key x, stream i = .invoke key x →
      ∃ r y, i < r ∧ stream r = .respond key y) :
    ∃ (exec : InfiniteExecution (canonicalAutomaton spec)) (starts : Nat → Nat),
      WeaklyFair spec exec ∧
      WellFormedInfiniteInputs exec ∧
      (∀ k, exec.action (starts k) = eventToAction (stream k)) ∧
      (∀ n, (∀ k, n ≠ starts k) → external (canonicalAutomaton spec) (exec.action n) = false) ∧
      (∀ k, trace (canonicalAutomaton spec) (exec.prefixActions (starts k)) =
        List.ofFn fun i : Fin k => eventToAction (stream i.val)) := by
  obtain ⟨w⟩ := infiniteIntervalWitness_of_linearizable_prefixes prefixes
  have hComp : TraceWaitFreeComplete (fun n => eventToExtAction (stream n)) := by
    intro i p x hi _
    cases hsi : stream i with
    | respond _ _ => simp [hsi, eventToExtAction] at hi
    | invoke key xi =>
      change eventToExtAction (stream i) = _ at hi
      rw [hsi] at hi
      have hp : key.process = p := (ExtAction.invoke.inj hi).1
      obtain ⟨r, y, hir, hsr⟩ := complete i key xi hsi
      exact ⟨r, y, hir, by simp [hsr, eventToExtAction, hp]⟩
  obtain ⟨exec, starts, hfair, hwf, hact, hint, htr⟩ :=
    realize_atomic_trace (atomicTraceWitness_of_infinite w) hComp
  have hconv : ∀ e : Event Inv Resp, (eventToExtAction e).toCanonical = eventToAction e := by
    intro e; cases e <;> rfl
  refine ⟨exec, starts, hfair, hwf, fun k => by simpa [hconv] using hact k, hint, fun k => ?_⟩
  simpa [hconv] using htr k

/-! ## 7. Concrete Test: Stopped Port and Read Observing Unreturned Write -/

/-- The interface conditions through the first `n` external events. -/
def TraceWellFormedThrough (tr : Nat → ExtAction Inv Resp) (n : Nat) : Prop :=
  (∀ s j p, j < n → tr s = .stop p → s < j →
    (∀ x, tr j ≠ .invoke p x) ∧ (∀ y, tr j ≠ .respond p y)) ∧
  (∀ r p y, r < n → tr r = .respond p y →
    ∃ i x, i < r ∧ tr i = .invoke p x ∧
      (∀ m, i < m → m < r → ∀ y', tr m ≠ .respond p y') ∧
      (∀ m, i < m → m < r → ∀ x', tr m ≠ .invoke p x')) ∧
  (∀ i j p x₁ x₂, j < n → i < j → tr i = .invoke p x₁ → tr j = .invoke p x₂ →
    ∃ r y, i < r ∧ r < j ∧ tr r = .respond p y)

private theorem traceWellFormed_of_through {tr : Nat → ExtAction Inv Resp}
    (wf : ∀ n, TraceWellFormedThrough tr n) : TraceWellFormed tr := by
  refine ⟨?_, ?_, ?_⟩
  · intro s j p hs hj
    exact (wf (j + 1)).1 s j p (Nat.lt_succ_self _) hs hj
  · intro r p y hr
    exact (wf (r + 1)).2.1 r p y (Nat.lt_succ_self _) hr
  · intro i j p x₁ x₂ hij hi hj
    exact (wf (j + 1)).2.2 i j p x₁ x₂ (Nat.lt_succ_self _) hij hi hj

/-- A finite stop-aware linearization, represented by invocation indices and
their effect cuts. Replay determines responses from the sequential variable
type. The stop at external index `s` occurs after cut `s` and before cut `s+1`. -/
structure AtomicTracePrefix (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (n : Nat) (placements : List (Nat × Nat)) : Prop where
  wellFormed : TraceWellFormedThrough tr n
  ordered : placements.Pairwise (fun a b => a.2 ≤ b.2)
  distinct : (placements.map Prod.fst).Nodup
  invocation : ∀ a ∈ placements, a.1 < a.2 ∧ a.2 ≤ n ∧ ∃ p x,
    tr a.1 = .invoke p x ∧
    (∀ s, s < a.2 → tr s ≠ .stop p) ∧
    (∀ r, a.1 < r → r < a.2 → ∀ y, tr r ≠ .respond p y)
  response : ∀ r p y, r < n → tr r = .respond p y →
    ∃ i x, i < r ∧ tr i = .invoke p x ∧
      (∀ m, i < m → m < r → ∀ y', tr m ≠ .respond p y') ∧
      (i, y) ∈ (replayTraceIndices spec tr spec.init ((scheduleThrough r placements).map Prod.fst)).1

/-- Restriction retains effects at the terminal cut and drops later effects. -/
theorem AtomicTracePrefix.restrict {tr : Nat → ExtAction Inv Resp}
    {spec : VariableType Val Inv Resp} {m n : Nat} {xs : List (Nat × Nat)}
    (le : m ≤ n) (w : AtomicTracePrefix spec tr n xs) :
    AtomicTracePrefix spec tr m (scheduleThrough m xs) := by
  have sub := scheduleThrough_sublist m xs
  refine ⟨⟨?_, ?_, ?_⟩, w.ordered.sublist sub, w.distinct.sublist (sub.map _), ?_, ?_⟩
  · intro s j p hj
    exact w.wellFormed.1 s j p (Nat.lt_of_lt_of_le hj le)
  · intro r p y hr
    exact w.wellFormed.2.1 r p y (Nat.lt_of_lt_of_le hr le)
  · intro i j p x₁ x₂ hj
    exact w.wellFormed.2.2 i j p x₁ x₂ (Nat.lt_of_lt_of_le hj le)
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_scheduleThrough.mp ha
    obtain ⟨h₁, _, rest⟩ := w.invocation a ha
    exact ⟨h₁, hb, rest⟩
  · intro r p y hr he
    rw [scheduleThrough_twice (Nat.le_of_lt hr)]
    exact w.response r p y (Nat.lt_of_lt_of_le hr le) he

/-- Stop-aware linearizations of all finite prefixes yield one coherent
witness for the infinite external trace. The finite witnesses can be chosen
independently, and no globally consistent choice is assumed. -/
theorem atomicTraceWitness_of_finite_prefixes {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp}
    (prefixes : ∀ n, ∃ xs, AtomicTracePrefix spec tr n xs) :
    Nonempty (AtomicTraceWitness spec tr) := by
  obtain ⟨blocks, zero, nodes⟩ := exists_blockSchedule_of_prefixes
    (AtomicTracePrefix spec tr) (fun le hw => hw.restrict le)
    (fun hw a ha => ⟨(hw.invocation a ha).1, (hw.invocation a ha).2.1⟩)
    (fun hw => hw.distinct) (fun hw => hw.ordered) prefixes
  refine ⟨⟨traceWellFormed_of_through (fun n => (nodes n).wellFormed), blocks, ?_, ?_, ?_⟩⟩
  · intro k i hi
    cases k with
    | zero => exact (zero i hi).elim
    | succ k =>
      have hm : (i, k + 1) ∈ blockSchedule blocks (k + 1) := by
        rw [blockSchedule]
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩))
      obtain ⟨hb, _, rest⟩ := (nodes (k + 1)).invocation (i, k + 1) hm
      exact ⟨hb, rest⟩
  · intro n
    exact (nodes n).distinct
  · intro r p y hr
    obtain ⟨i, x, hi, he, no, hs⟩ := (nodes (r + 1)).response r p y (Nat.lt_succ_self _) hr
    rw [scheduleThrough_blockSchedule blocks (Nat.le_succ r)] at hs
    exact ⟨i, x, hi, he, no, hs⟩

/-- The fair stop-aware converse from finite-prefix linearizations and the
completion of calls at ports that never stop. -/
theorem realize_stop_aware_prefixes {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp}
    (prefixes : ∀ n, ∃ xs, AtomicTracePrefix spec tr n xs)
    (complete : TraceWaitFreeComplete tr) :
    ∃ (exec : InfiniteExecution (canonicalAutomaton spec)) (starts : Nat → Nat),
      WeaklyFair spec exec ∧ WellFormedInfiniteInputs exec ∧
      (∀ k, exec.action (starts k) = (tr k).toCanonical) ∧
      (∀ n, (∀ k, n ≠ starts k) → external (canonicalAutomaton spec) (exec.action n) = false) ∧
      (∀ k, trace (canonicalAutomaton spec) (exec.prefixActions (starts k)) =
        List.ofFn fun i : Fin k => (tr i.val).toCanonical) := by
  obtain ⟨w⟩ := atomicTraceWitness_of_finite_prefixes prefixes
  exact realize_atomic_trace w complete

/-- Every invocation at a port that has not stopped in the first `n` events
has its response within those events. -/
def TraceCompleteThrough (tr : Nat → ExtAction Inv Resp) (n : Nat) : Prop :=
  ∀ i p x, i < n → tr i = .invoke p x → (∀ s < n, tr s ≠ .stop p) →
    ∃ r y, i < r ∧ r < n ∧ tr r = .respond p y

private def paddedStops (tr : Nat → ExtAction Inv Resp) (n p : Nat) :
    Nat → ExtAction Inv Resp :=
  fun i => if i < n then tr i else .stop p

private theorem paddedStops_eq {tr : Nat → ExtAction Inv Resp} {n p i : Nat}
    (h : i < n) : paddedStops tr n p i = tr i := ite_eq_left h

private theorem paddedStops_invocation {tr : Nat → ExtAction Inv Resp} {n q i p : Nat}
    {x : Inv} (h : paddedStops tr n q i = .invoke p x) : i < n := by
  by_cases hn : i < n
  · exact hn
  · simp [paddedStops, hn] at h

private theorem paddedStops_response {tr : Nat → ExtAction Inv Resp} {n q i p : Nat}
    {y : Resp} (h : paddedStops tr n q i = .respond p y) : i < n := by
  by_cases hn : i < n
  · exact hn
  · simp [paddedStops, hn] at h

private theorem replayTraceIndices_congr (spec : VariableType Val Inv Resp)
    {tr₁ tr₂ : Nat → ExtAction Inv Resp} (xs : List Nat) (v : Val)
    (same : ∀ i ∈ xs, tr₁ i = tr₂ i) :
    replayTraceIndices spec tr₁ v xs = replayTraceIndices spec tr₂ v xs := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    have rest : ∀ j ∈ xs, tr₁ j = tr₂ j :=
      fun j hj => same j (List.mem_cons_of_mem _ hj)
    simp only [replayTraceIndices, same i (by simp)]
    cases tr₂ i <;> simp only [ih _ rest]

private theorem paddedStops_wellFormed {tr : Nat → ExtAction Inv Resp} {n : Nat}
    (wf : TraceWellFormedThrough tr n) (q : Nat) :
    TraceWellFormed (paddedStops tr n q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s j p hs hj
    constructor
    · intro x hi
      have hjn := paddedStops_invocation hi
      exact (wf.1 s j p hjn ((paddedStops_eq (Nat.lt_trans hj hjn)).symm.trans hs) hj).1 x
        ((paddedStops_eq hjn).symm.trans hi)
    · intro y hr
      have hjn := paddedStops_response hr
      exact (wf.1 s j p hjn ((paddedStops_eq (Nat.lt_trans hj hjn)).symm.trans hs) hj).2 y
        ((paddedStops_eq hjn).symm.trans hr)
  · intro r p y he
    have hr := paddedStops_response he
    obtain ⟨i, x, hi, hcall, noRsp, noCall⟩ :=
      wf.2.1 r p y hr ((paddedStops_eq hr).symm.trans he)
    refine ⟨i, x, hi, (paddedStops_eq (Nat.lt_trans hi hr)).trans hcall, ?_, ?_⟩
    · intro m hm hmr y' hs
      exact noRsp m hm hmr y' ((paddedStops_eq (Nat.lt_trans hmr hr)).symm.trans hs)
    · intro m hm hmr x' hs
      exact noCall m hm hmr x' ((paddedStops_eq (Nat.lt_trans hmr hr)).symm.trans hs)
  · intro i j p x₁ x₂ hlt hi hj
    have hjn := paddedStops_invocation hj
    obtain ⟨r, y, hr₁, hr₂, hr⟩ := wf.2.2 i j p x₁ x₂ hjn hlt
      ((paddedStops_eq (Nat.lt_trans hlt hjn)).symm.trans hi) ((paddedStops_eq hjn).symm.trans hj)
    exact ⟨r, y, hr₁, hr₂, (paddedStops_eq (Nat.lt_trans hr₂ hjn)).trans hr⟩

private theorem paddedStops_witness {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} {n : Nat} {xs : List (Nat × Nat)}
    (witness : AtomicTracePrefix spec tr n xs) (q : Nat) :
    Nonempty (AtomicTraceWitness spec (paddedStops tr n q)) := by
  obtain ⟨blocks, mem, flatten⟩ :=
    blocks_of_placements witness.ordered (fun p hp => (witness.invocation p hp).1)
  refine ⟨⟨paddedStops_wellFormed witness.wellFormed q, blocks, ?_, ?_, ?_⟩⟩
  · intro k i hb
    obtain ⟨hi, hk, p, x, he, noStop, noReply⟩ := witness.invocation (i, k) ((mem k i).mp hb)
    refine ⟨hi, p, x, (paddedStops_eq (Nat.lt_of_lt_of_le hi hk)).trans he, ?_, ?_⟩
    · intro s hs ht
      exact noStop s hs ((paddedStops_eq (Nat.lt_of_lt_of_le hs hk)).symm.trans ht)
    · intro r hir hr y ht
      exact noReply r hir hr y ((paddedStops_eq (Nat.lt_of_lt_of_le hr hk)).symm.trans ht)
  · intro m
    rw [flatten]
    exact witness.distinct.sublist ((scheduleThrough_sublist m xs).map _)
  · intro r p y he
    have hr := paddedStops_response he
    obtain ⟨i, x, hi, hiEq, noReply, hmem⟩ := witness.response r p y hr
      ((paddedStops_eq hr).symm.trans he)
    refine ⟨i, x, hi, (paddedStops_eq (Nat.lt_trans hi hr)).trans hiEq, ?_, ?_⟩
    · intro m him hmr y' hwrong
      exact noReply m him hmr y' ((paddedStops_eq (Nat.lt_trans hmr hr)).symm.trans hwrong)
    · unfold replayTraceThrough
      rw [flatten, replayTraceIndices_congr spec _ _ (tr₂ := tr)]
      · exact hmem
      · intro j hj
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
        have hb := (mem_scheduleThrough.mp ha).2
        exact paddedStops_eq (Nat.lt_of_lt_of_le
          (witness.invocation a (mem_scheduleThrough.mp ha).1).1 (Nat.le_trans hb (Nat.le_of_lt hr)))

/-- Realize a finite stopped trace up to its terminal state. No artificial
stop from the padding is included in this prefix. -/
private theorem realize_completed_stop_prefix {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} {n : Nat} {xs : List (Nat × Nat)}
    (witness : AtomicTracePrefix spec tr n xs)
    (complete : TraceCompleteThrough tr n)
    {q s : Nat} (hstop : s < n) (stopEvent : tr s = .stop q) :
    ∃ (exec : InfiniteExecution (canonicalAutomaton spec)) (length : Nat),
      (∀ m, m ≤ length → WellFormedInputs (exec.prefixActions m)) ∧
      trace (canonicalAutomaton spec) (exec.prefixActions length) =
        List.ofFn (fun i : Fin n => (tr i.val).toCanonical) ∧
      (exec.state length).stopped q = true ∧
      (∀ p, (exec.state length).stopped p = false → (exec.state length).phase p = .idle) := by
  obtain ⟨w⟩ := paddedStops_witness witness q
  let ext := paddedStops tr n q
  let seq : (k : Nat) → {state : CanonicalState Val Inv Resp // RoundInv spec ext w k state} :=
    Nat.rec ⟨initialState spec, roundInv_zero spec ext w⟩
      (fun k cur => let r := buildRound w k cur.val cur.property; ⟨r.finish, r.inv⟩)
  let builds : ∀ k, RoundBuild spec ext w k (seq k).val :=
    fun k => buildRound w k (seq k).val (seq k).property
  let rounds : ∀ k, Round (canonicalAutomaton spec) (seq k).val (seq (k + 1)).val :=
    fun k => (builds k).round
  have hinit : (canonicalAutomaton spec).initial (seq 0).val := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  let exec := concatRounds hinit rounds
  let length := roundStart (fun k => (rounds k).actions.length) n
  have stateAt : exec.state length = (seq n).val := by
    have h := concatRounds_state_at hinit rounds n 0 (rounds n).nonempty
    simpa [length, exec] using h.trans (rounds n).chain.stateAt_zero
  have noIgnore : ∀ k p x, exec.action k = .invoke p x →
      (exec.state k).stopped p = false ∧ (exec.state k).phase p = .idle := by
    intro k p x he
    let len := fun j => (rounds j).actions.length
    have hpos : ∀ j, 0 < len j := fun j => (rounds j).nonempty
    obtain ⟨hoff, hk⟩ := locate_spec hpos k
    rcases hloc : locate len k with ⟨j, off⟩
    rw [hloc] at hoff hk
    change off < (rounds j).actions.length at hoff
    change roundStart len j + off = k at hk
    subst k
    rw [concatRounds_action_at hinit rounds j off hoff] at he
    rw [concatRounds_state_at hinit rounds j off hoff]
    exact (builds j).no_ignore off hoff p x he
  refine ⟨exec, length, fun m _ => wellFormedInfiniteInputs_of_no_ignore noIgnore m, ?_, ?_, ?_⟩
  · have eq := concatRounds_prefix_trace hinit rounds (fun k => (ext k).toCanonical)
      (fun k => (builds k).trace_eq) n
    rw [eq]
    congr 1
    funext i
    rw [show ext i.val = tr i.val from paddedStops_eq i.isLt]
  · rw [stateAt]
    exact ((seq n).property.stopped_iff q).mpr ⟨s, hstop, (paddedStops_eq hstop).trans stopEvent⟩
  · intro p hp
    rw [stateAt] at hp ⊢
    apply (seq n).property.phase_idle p
    intro i x openCall
    have noStop : ∀ t < n, tr t ≠ .stop p := by
      intro t ht hs
      have hs' := ((seq n).property.stopped_iff p).mpr ⟨t, ht, (paddedStops_eq ht).trans hs⟩
      rw [hp] at hs'
      cases hs'
    obtain ⟨k, y, h_after, h_bound, hr⟩ := complete i p x openCall.1
      ((paddedStops_eq openCall.1).symm.trans openCall.2.1) noStop
    exact openCall.2.2 k h_after h_bound y ((paddedStops_eq h_bound).trans hr)

private def tri : Nat → Nat
  | 0 => 0
  | r + 1 => tri r + (r + 1)

private theorem le_tri : ∀ r, r ≤ tri r
  | 0 => Nat.le_refl 0
  | r + 1 => by have := le_tri r; simp only [tri]; omega

private def dovetailStep : Nat × Nat → Nat × Nat
  | (r, i) => if i < r then (r, i + 1) else (r + 1, 0)

private def dovetailPair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => dovetailStep (dovetailPair n)

private theorem dovetailPair_tri_add : ∀ r i, i ≤ r → dovetailPair (tri r + i) = (r, i) := by
  intro r
  induction r with
  | zero =>
    intro i hi
    have h0 : i = 0 := by omega
    subst i
    rfl
  | succ r ih =>
    intro i hi
    induction i with
    | zero =>
      have hprev := ih r (Nat.le_refl r)
      rw [show tri (r + 1) + 0 = (tri r + r) + 1 by simp only [tri]; omega]
      simp [dovetailPair, hprev, dovetailStep]
    | succ i ihi =>
      have hprev := ihi (by omega)
      rw [show tri (r + 1) + (i + 1) = (tri (r + 1) + i) + 1 by omega]
      have hlt : i < r + 1 := by omega
      simp [dovetailPair, hprev, dovetailStep, hlt]

private theorem dovetail_hits (p k : Nat) : ∃ m, k ≤ m ∧ (dovetailPair m).2 = p := by
  refine ⟨tri (p + k) + p, ?_, ?_⟩
  · have := le_tri (p + k); omega
  · rw [dovetailPair_tri_add (p + k) p (by omega)]

private def dummyPort (sEnd : CanonicalState Val Inv Resp) (p0 k : Nat) : Nat :=
  let p := (dovetailPair k).2
  if sEnd.stopped p = true then p else p0

private theorem dummyPort_stopped (sEnd : CanonicalState Val Inv Resp)
    {p0 : Nat} (hp0 : sEnd.stopped p0 = true) (k : Nat) :
    sEnd.stopped (dummyPort sEnd p0 k) = true := by
  dsimp only [dummyPort]
  split
  · assumption
  · exact hp0

private theorem sliceActions_eq_of_action_eq {A : Automaton S Act}
    (exec : InfiniteExecution A) :
    ∀ (acts : List Act) (start : Nat),
      (∀ i (h : i < acts.length), exec.action (start + i) = acts.get ⟨i, h⟩) →
      exec.sliceActions start acts.length = acts
  | [], _, _ => rfl
  | a :: as, start, h => by
    simp only [List.length_cons, InfiniteExecution.sliceActions]
    have h0 : exec.action start = a := by simpa using h 0 (Nat.zero_lt_succ _)
    rw [h0]; congr 1
    apply sliceActions_eq_of_action_eq exec as (start + 1)
    intro i hi
    rw [show start + 1 + i = start + (i + 1) by omega]
    exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem trace_append_dummy (spec : VariableType Val Inv Resp)
    (as : List (CanonicalAction Inv Resp)) (p : Nat) :
    trace (canonicalAutomaton spec) (as ++ [.dummy p]) =
      trace (canonicalAutomaton spec) as := by
  simp [trace, List.filter_append, external, canonicalAutomaton, canonicalRole]

private def fairDummyContinuationExec {spec : VariableType Val Inv Resp}
    {s0 sEnd : CanonicalState Val Inv Resp} {acts : List (CanonicalAction Inv Resp)}
    (hinit : (canonicalAutomaton spec).initial s0)
    (chain : StepChain (canonicalAutomaton spec) s0 acts sEnd)
    (p0 : Nat) (hp0 : sEnd.stopped p0 = true) :
    InfiniteExecution (canonicalAutomaton spec) where
  state n := if h : n ≤ acts.length then chain.stateAt n h else sEnd
  action n :=
    if h : n < acts.length then acts.get ⟨n, h⟩
    else .dummy (dummyPort sEnd p0 (n - acts.length))
  init := by rw [dite_eq_left (Nat.zero_le _), chain.stateAt_zero]; exact hinit
  step n := by
    by_cases hlt : n < acts.length
    · have hle : n ≤ acts.length := Nat.le_of_lt hlt
      have hsucc : n + 1 ≤ acts.length := hlt
      rw [dite_eq_left hle, dite_eq_left hlt, dite_eq_left hsucc]
      exact chain.stepAt n hlt
    · have hnot : ¬(n + 1 ≤ acts.length) := by omega
      rw [dite_eq_right hlt, dite_eq_right hnot]
      by_cases hle : n ≤ acts.length
      · rw [dite_eq_left hle,
          chain.stateAt_congr (by omega : n = acts.length) hle (Nat.le_refl _),
          chain.stateAt_end]
        exact CanonicalStep.dummy (dummyPort_stopped sEnd hp0 (n - acts.length))
      · rw [dite_eq_right hle]
        exact CanonicalStep.dummy (dummyPort_stopped sEnd hp0 (n - acts.length))

private theorem nonempty_stepChain_of_execution {A : Automaton S Act}
    {s t : S} {as : List Act} (h : Execution A s as t) :
    Nonempty (StepChain A s as t) := by
  induction h with
  | nil s => exact ⟨.nil s⟩
  | cons hstep _ ih => obtain ⟨c⟩ := ih; exact ⟨.cons hstep c⟩

theorem fair_dummy_continuation_of_stepChain {spec : VariableType Val Inv Resp}
    {s0 sEnd : CanonicalState Val Inv Resp} {acts : List (CanonicalAction Inv Resp)}
    (hinit : (canonicalAutomaton spec).initial s0)
    (chain : StepChain (canonicalAutomaton spec) s0 acts sEnd)
    (hwf : WellFormedInputs acts)
    (hstopped : ∃ p0, sEnd.stopped p0 = true)
    (hidle : ∀ p, sEnd.stopped p = false → sEnd.phase p = .idle) :
    ∃ exec : InfiniteExecution (canonicalAutomaton spec),
      exec.prefixActions acts.length = acts ∧
      (∀ n, acts.length ≤ n → ∃ p, exec.action n = .dummy p) ∧
      WeaklyFair spec exec ∧
      (∀ n, acts.length ≤ n →
        trace (canonicalAutomaton spec) (exec.prefixActions n) =
          trace (canonicalAutomaton spec) acts) ∧
      WellFormedInfiniteInputs exec := by
  obtain ⟨p0, hp0⟩ := hstopped
  let exec := fairDummyContinuationExec hinit chain p0 hp0
  have hstate : ∀ n, acts.length ≤ n → exec.state n = sEnd := by
    intro n hn; dsimp only [exec, fairDummyContinuationExec]
    by_cases hle : n ≤ acts.length
    · rw [dite_eq_left hle,
        chain.stateAt_congr (by omega : n = acts.length) hle (Nat.le_refl _),
        chain.stateAt_end]
    · rw [dite_eq_right hle]
  have hpref : exec.prefixActions acts.length = acts := by
    apply sliceActions_eq_of_action_eq
    intro i hi; rw [Nat.zero_add]; dsimp only [exec, fairDummyContinuationExec]; rw [dite_eq_left hi]
  have hdummy : ∀ n, acts.length ≤ n → ∃ p, exec.action n = .dummy p := by
    intro n hn; refine ⟨dummyPort sEnd p0 (n - acts.length), ?_⟩
    dsimp only [exec, fairDummyContinuationExec]; rw [dite_eq_right (by omega)]
  have hfair : WeaklyFair spec exec := by
    intro p k hen
    cases hs : sEnd.stopped p with
    | false =>
      have hen' := hen (k + acts.length) (by omega)
      rw [hstate (k + acts.length) (by omega)] at hen'
      exact (not_taskEnabled_of_idle hs (hidle p hs) hen').elim
    | true =>
      obtain ⟨j, hkj, hj⟩ := dovetail_hits p k
      refine ⟨acts.length + j, by omega, ?_⟩
      dsimp only [exec, fairDummyContinuationExec]
      rw [dite_eq_right (by omega), show acts.length + j - acts.length = j by omega]
      simp [dummyPort, hj, hs, inPortTask]
  have htrace : ∀ n, acts.length ≤ n →
      trace (canonicalAutomaton spec) (exec.prefixActions n) =
        trace (canonicalAutomaton spec) acts := by
    have aux : ∀ k, trace (canonicalAutomaton spec) (exec.prefixActions (acts.length + k)) =
        trace (canonicalAutomaton spec) acts := by
      intro k; induction k with
      | zero => simp [hpref]
      | succ k ih =>
        rw [show acts.length + (k + 1) = (acts.length + k) + 1 by omega, exec.prefixActions_succ]
        obtain ⟨p, hp⟩ := hdummy (acts.length + k) (by omega)
        rw [hp, trace_append_dummy, ih]
    intro n hn; rw [show n = acts.length + (n - acts.length) by omega]; exact aux (n - acts.length)
  have hwfInf : WellFormedInfiniteInputs exec := by
    have aux : ∀ k, WellFormedInputs (exec.prefixActions (acts.length + k)) := by
      intro k; induction k with
      | zero => simpa [hpref] using hwf
      | succ k ih =>
        rw [show acts.length + (k + 1) = (acts.length + k) + 1 by omega, exec.prefixActions_succ]
        obtain ⟨p, hp⟩ := hdummy (acts.length + k) (by omega)
        rw [hp]; exact (wellFormedInputsFrom_append _ _ _ _).mpr ⟨ih, trivial⟩
    intro n
    by_cases hn : n ≤ acts.length
    · have hsplit : exec.prefixActions acts.length =
          exec.prefixActions n ++ exec.sliceActions n (acts.length - n) := by
        simpa [InfiniteExecution.prefixActions, Nat.add_sub_of_le hn] using
          exec.sliceActions_append 0 n (acts.length - n)
      rw [hpref] at hsplit; rw [hsplit] at hwf
      exact ((wellFormedInputsFrom_append _ _ _ _).mp hwf).1
    · rw [show n = acts.length + (n - acts.length) by omega]; exact aux (n - acts.length)
  exact ⟨exec, hpref, hdummy, hfair, htrace, hwfInf⟩

theorem fair_dummy_continuation {spec : VariableType Val Inv Resp}
    {s0 sEnd : CanonicalState Val Inv Resp} {acts : List (CanonicalAction Inv Resp)}
    (hinitExec : InitialExecution (canonicalAutomaton spec) s0 acts sEnd)
    (hwf : WellFormedInputs acts)
    (hstopped : ∃ p0, sEnd.stopped p0 = true)
    (hidle : ∀ p, sEnd.stopped p = false → sEnd.phase p = .idle) :
    ∃ exec : InfiniteExecution (canonicalAutomaton spec),
      exec.prefixActions acts.length = acts ∧
      (∀ n, acts.length ≤ n → ∃ p, exec.action n = .dummy p) ∧
      WeaklyFair spec exec ∧
      (∀ n, acts.length ≤ n →
        trace (canonicalAutomaton spec) (exec.prefixActions n) =
          trace (canonicalAutomaton spec) acts) ∧
      WellFormedInfiniteInputs exec := by
  obtain ⟨chain⟩ := nonempty_stepChain_of_execution hinitExec.2
  exact fair_dummy_continuation_of_stepChain hinitExec.1 chain hwf hstopped hidle

/-- A complete finite stop-aware trace extends to a fair execution with
exactly that external trace. Stopped ports take dummy steps after the trace. -/
theorem fair_realize_finite_stopped_trace {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} {n : Nat} {xs : List (Nat × Nat)}
    (witness : AtomicTracePrefix spec tr n xs)
    (complete : TraceCompleteThrough tr n)
    {q s : Nat} (hstop : s < n) (stopEvent : tr s = .stop q) :
    ∃ (exec : InfiniteExecution (canonicalAutomaton spec)) (length : Nat),
      WeaklyFair spec exec ∧ WellFormedInfiniteInputs exec ∧
      (∀ k, length ≤ k → ∃ p, exec.action k = .dummy p) ∧
      (∀ k, length ≤ k → trace (canonicalAutomaton spec) (exec.prefixActions k) =
        List.ofFn (fun i : Fin n => (tr i.val).toCanonical)) := by
  obtain ⟨finiteRun, len, wf, ht, hs, idle⟩ :=
    realize_completed_stop_prefix witness complete hstop stopEvent
  obtain ⟨exec, _, dummy, fair, traceEq, wellFormed⟩ :=
    fair_dummy_continuation (finiteRun.prefix_execution len) (wf len (Nat.le_refl _)) ⟨q, hs⟩ idle
  have hlen : (finiteRun.prefixActions len).length = len := by
    have sliceLen : ∀ k s, (finiteRun.sliceActions s k).length = k := by
      intro k
      induction k with
      | zero => intro s; rfl
      | succ k ih => intro s; simp [InfiniteExecution.sliceActions, ih]
    exact sliceLen len 0
  rw [hlen] at dummy traceEq
  exact ⟨exec, len, fair, wellFormed, dummy, fun k hk => (traceEq k hk).trans ht⟩

namespace RegisterTest

/-- Atomic read/write register variable type (`some v` writes `v`, `none` reads). -/
def registerSpec : VariableType Nat (Option Nat) Nat where
  init := 0
  apply state input :=
    let next := input.getD state
    (next, next)

/-- Scenario:
1. Port 0 invokes write `7`.
2. Port 2 invokes a read, receives `stop 2`, and executes `dummy 2`.
3. Port 0 executes `perform 0` (writing `7`), leaving its response unreturned.
4. Port 1 invokes a read, executes `perform 1`, and returns `7`. -/
def testActions : List (CanonicalAction (Option Nat) Nat) :=
  [ .invoke 0 (some 7)
  , .invoke 2 none
  , .stop 2
  , .dummy 2
  , .perform 0
  , .invoke 1 none
  , .perform 1
  , .respond 1 7 ]

private def s0 : CanonicalState Nat (Option Nat) Nat := initialState registerSpec
private def s1 : CanonicalState Nat (Option Nat) Nat :=
  { s0 with phase := updateFn s0.phase 0 (.invoked (some 7)) }
private def s2 : CanonicalState Nat (Option Nat) Nat :=
  { s1 with phase := updateFn s1.phase 2 (.invoked none) }
private def s3 : CanonicalState Nat (Option Nat) Nat :=
  { s2 with stopped := updateFn s2.stopped 2 true }
private def s4 : CanonicalState Nat (Option Nat) Nat :=
  { s3 with val := 7, phase := updateFn s3.phase 0 (.responded 7) }
private def s5 : CanonicalState Nat (Option Nat) Nat :=
  { s4 with phase := updateFn s4.phase 1 (.invoked none) }
private def s6 : CanonicalState Nat (Option Nat) Nat :=
  { s5 with val := 7, phase := updateFn s5.phase 1 (.responded 7) }
private def s7 : CanonicalState Nat (Option Nat) Nat :=
  { s6 with phase := updateFn s6.phase 1 .idle }

theorem test_execution :
    InitialExecution (canonicalAutomaton registerSpec) s0 testActions s7 := by
  refine ⟨⟨rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  exact
    .cons (CanonicalStep.invoke_ok rfl rfl)
      (.cons (CanonicalStep.invoke_ok rfl rfl)
        (.cons CanonicalStep.stop
          (.cons (CanonicalStep.dummy rfl)
            (.cons (CanonicalStep.perform rfl rfl rfl)
              (.cons (CanonicalStep.invoke_ok rfl rfl)
                (.cons (CanonicalStep.perform rfl rfl rfl)
                  (.cons (CanonicalStep.respond rfl rfl) (.nil _))))))))

theorem test_wfInputs : WellFormedInputs testActions := by
  simp [WellFormedInputs, WellFormedInputsFrom, testActions, updateFn]

theorem test_history :
    actionHistory testActions =
      [ .invoke ⟨0, 0⟩ (some 7)
      , .invoke ⟨2, 0⟩ none
      , .invoke ⟨1, 0⟩ none
      , .respond ⟨1, 0⟩ 7 ] := rfl

theorem test_final_state :
    s7.val = 7 ∧
    s7.phase 0 = .responded 7 ∧
    s7.phase 1 = .idle ∧
    s7.phase 2 = .invoked none ∧
    s7.stopped 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Applying `finite_safety` yields a valid `IntervalWitness` whose cuts match
the exact `perform` steps (`port 0` at cut `2`, `port 1` at cut `3`; stopped
`port 2` omitted) and whose replay ends at value `7`. -/
theorem test_safety :
    ∃ points : List (Placed (actionHistory testActions)),
      IntervalWitness (DeterministicStep registerSpec.apply) 0 (actionHistory testActions) points ∧
      ReplayTo registerSpec 0 (points.map Prod.fst) 7 ∧
      points.map (fun q => (q.1.key.process, q.2)) = [(0, 2), (1, 3)] :=
  finite_safety test_execution test_wfInputs

theorem test_linearizable :
    ∃ ops : List (Chosen (actionHistory testActions)),
      Linearization (DeterministicStep registerSpec.apply) 0 (actionHistory testActions) ops :=
  finite_linearizable test_execution test_wfInputs

end RegisterTest

end DistributedAlgorithms.SharedMemory.CanonicalObject

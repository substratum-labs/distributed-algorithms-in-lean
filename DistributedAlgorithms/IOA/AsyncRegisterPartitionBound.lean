import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.RegisterPrecedence.FinitePrecedence

/-!
# Chapter 17 — §17.3.1 Majority Partition Impossibility (`n ≤ 2f`, Lynch Theorem 17.5)

No asynchronous point-to-point network protocol on `n ≥ 2` processes tolerating `f` stopping
failures with `n ≤ 2 * f` can implement even a single-writer single-reader (SWSR) wait-free
atomic read/write register over a domain with two distinct values `v0 ≠ v1`.

## Proof Structure (Split-Brain Partition Gluing)
1. **Finite Network Executions (`FinExec P`)**:
   We formalize finite executions of `PointToPoint.network P` on the complete graph `Fin n`,
   together with `FinExec.toPath` embedding them into `IOA.Path` and `historyOf` extracting the
   `AtomicHistory.History (RegInput Val) (RegOutput Val)`.
2. **Stop-Stripping Indistinguishability (`strip_stops_on_silent`)**:
   If every step of a finite execution satisfies `SilentSet Q` (nodes in `Q` only ever receive
   `.stop q` and never send, receive, invoke, respond, or take internal steps), stripping all
   `.stop q` events yields a **failure-free** finite execution of `PointToPoint.network P`
   with identical states on `Qᶜ` and all FIFO channels, initial states preserved on `Q`, and
   identical external history.
3. **Partition Gluing (`partition_glue`)**:
   Given two failure-free finite executions `eP` (active only in `Pset`) and `eQ` (active only
   in `Qset`) starting from the same initial configuration `s0` with `Disjoint Pset Qset`,
   concatenating `eP` and `eQ` (keeping `eP`'s final states on `Pset` and all channels `(p, _)`
   with `p ∈ Pset`, while stepping `Qset` and channels `(q, _)` with `q ∈ Qset` along `eQ`)
   yields a valid failure-free execution of `PointToPoint.network P` whose external history is
   `historyOf eP ++ historyOf eQ`. Cross-partition messages remain buffered in FIFO queues.
4. **Linearizability Contradiction (`majority_partition_impossibility`)**:
   Partition `Fin n` into `Pset = {i | i.val < n / 2}` and `Qset = Psetᶜ` (`|Pset| ≤ f`,
   `|Qset| ≤ f`, `w = 0 ∈ Pset`, `rd = n / 2 ∈ Qset`).
   - Run `w.write(v1)` in `Pset` alone while `Qset` crashes; strip stops → failure-free `eP`.
   - Run `rd.read()` in `Qset` alone while `Pset` crashes; strip stops → failure-free `eQ`.
     By linearizability of `eQ` (which has no writes), `rd` must return `v0`.
   - Glue `eP` followed by `eQ` → failure-free `ePQ` where `rd.read()` starts strictly after
     `w.write(v1)` completes, yet returns `v0`. By `AtomicHistory.Linearization` (`RealTime` +
     `Replay`), `rd` must return `v1`, contradicting `v0 ≠ v1`.
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.PartitionBound

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

abbrev RegInput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Input Val
abbrev RegOutput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Output Val
abbrev HistEvent (Val : Type) :=
  DistributedAlgorithms.SharedMemory.AtomicHistory.Event (RegInput Val) (RegOutput Val)

/-- Complete directed graph on `Fin n`. -/
def completeTopo (n : Nat) : Topology (Fin n) (Fin n × Fin n) where
  source := Prod.fst
  target := Prod.snd

abbrev NetAct (n : Nat) (M Val Local : Type) :=
  PointToPoint.Action (Fin n) (Fin n × Fin n) M (RegInput Val) (RegOutput Val) Local

abbrev NetConfig (n : Nat) (State : Fin n → Type) (M : Type) :=
  (c : Component (Fin n) (Fin n × Fin n)) → LocalState State M c

/-! ## §17.3.1.1 Finite Executions of `PointToPoint.network P` -/

/-- Step validity for a list of `(action, nextState)` pairs starting at `s`. -/
def ValidSteps {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local) :
    NetConfig n State M → List (NetAct n M Val Local × NetConfig n State M) → Prop
  | _, [] => True
  | s, (a, s') :: tl => (PointToPoint.network P).step s a s' ∧ ValidSteps P s' tl

/-- Last state reached by a finite list of steps starting at `s`. -/
def lastStateOf {α β : Type} (s : α) : List (β × α) → α
  | [] => s
  | (_, s') :: tl => lastStateOf s' tl

/-- A finite execution of `PointToPoint.network P`. -/
structure FinExec {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local) where
  start : NetConfig n State M
  steps : List (NetAct n M Val Local × NetConfig n State M)
  init : (PointToPoint.network P).initial start
  valid : ValidSteps P start steps

/-- Embed a finite execution `FinExec P` into a standard `IOA.Path`. -/
def FinExec.toPath {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    (e : FinExec P) : Path (NetConfig n State M) (NetAct n M Val Local) where
  start := e.start
  events :=
    { get? := fun k => e.steps[k]?
      noHoles := by
        intro i j hij hj
        rw [Option.isSome_iff_exists] at hj ⊢
        obtain ⟨x, hx⟩ := hj
        have hLt : j < e.steps.length := (List.getElem?_eq_some_iff.mp hx).1
        have hILt : i < e.steps.length := Nat.lt_trans hij hLt
        exact ⟨e.steps[i]'hILt, List.getElem?_eq_getElem hILt⟩ }

private lemma validSteps_step_at {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {s : NetConfig n State M} {l : List (NetAct n M Val Local × NetConfig n State M)}
    (hV : ValidSteps P s l) {k : Nat} {a : NetAct n M Val Local} {s' : NetConfig n State M}
    (hGet : l[k]? = some (a, s')) :
    (PointToPoint.network P).step
      (match k with | 0 => s | m + 1 => match l[m]? with | some p => p.2 | none => s)
      a s' := by
  induction k generalizing s l with
  | zero =>
    cases l with
    | nil => cases hGet
    | cons hd tl =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      rcases hd with ⟨a0, s0⟩
      cases hGet
      exact hV.1
  | succ k ih =>
    cases l with
    | nil => cases hGet
    | cons hd tl =>
      simp only [List.getElem?_cons_succ] at hGet
      rcases hd with ⟨a0, s0⟩
      have hRec := ih hV.2 hGet
      cases k with
      | zero => simpa using hRec
      | succ m =>
        simp only [List.getElem?_cons_succ]
        cases hm : tl[m]? with
        | none =>
          exfalso
          have hLt := (List.getElem?_eq_some_iff.mp hGet).1
          rw [List.getElem?_eq_none_iff] at hm
          omega
        | some p => simpa [hm] using hRec

/-- Every `FinExec P` embeds as a genuine `Path.IsExecution (PointToPoint.network P)`. -/
theorem FinExec.toPath_isExecution {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    (e : FinExec P) : e.toPath.IsExecution (PointToPoint.network P) := by
  refine ⟨e.init, fun k a s' hEv => ?_⟩
  have hStep := validSteps_step_at e.valid hEv
  cases k with
  | zero => exact hStep
  | succ m =>
    have hLt : m + 1 < e.steps.length := (List.getElem?_eq_some_iff.mp hEv).1
    have hMLt : m < e.steps.length := Nat.lt_of_succ_lt hLt
    have hM : e.steps[m]? = some (e.steps[m]'hMLt) := List.getElem?_eq_getElem hMLt
    simpa [Path.stateAt, FinExec.toPath, hM] using hStep

/-- No `.stop` action occurs in `steps`. -/
def NoStopsList {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (steps : List (NetAct n M Val Local × NetConfig n State M)) : Prop :=
  ∀ p ∈ steps, ∀ i : Fin n, p.1 ≠ .stop i

/-! ## §17.3.1.2 External Register History Extraction -/

/-- Advance per-process operation sequence numbers after a list of steps (incrementing on `.respond`). -/
def seqAfter {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (seq : Fin n → Nat) : List (NetAct n M Val Local × NetConfig n State M) → (Fin n → Nat)
  | [] => seq
  | (a, _) :: tl =>
    match a with
    | .respond i _ => seqAfter (Function.update seq i (seq i + 1)) tl
    | _ => seqAfter seq tl

/-- External register history extracted from a list of network steps starting at sequence counter `seq`. -/
def historyOfSteps {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (seq : Fin n → Nat) : List (NetAct n M Val Local × NetConfig n State M) → History (RegInput Val) (RegOutput Val)
  | [] => []
  | (a, _) :: tl =>
    match a with
    | .invoke i inp => .invoke ⟨i.val, seq i⟩ inp :: historyOfSteps seq tl
    | .respond i out => .respond ⟨i.val, seq i⟩ out :: historyOfSteps (Function.update seq i (seq i + 1)) tl
    | _ => historyOfSteps seq tl

/-- External register history of a finite execution starting from sequence counter `0`. -/
def FinExec.history {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    (e : FinExec P) : History (RegInput Val) (RegOutput Val) :=
  historyOfSteps (fun _ => 0) e.steps

private lemma historyOfSteps_append {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (seq : Fin n → Nat) (l1 l2 : List (NetAct n M Val Local × NetConfig n State M)) :
    historyOfSteps seq (l1 ++ l2) = historyOfSteps seq l1 ++ historyOfSteps (seqAfter seq l1) l2 := by
  induction l1 generalizing seq with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    cases a <;> simp [historyOfSteps, seqAfter, ih]

private lemma historyOfSteps_map_state {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (seq : Fin n → Nat) (f : NetConfig n State M → NetConfig n State M)
    (l : List (NetAct n M Val Local × NetConfig n State M)) :
    historyOfSteps seq (l.map (fun p => (p.1, f p.2))) = historyOfSteps seq l := by
  induction l generalizing seq with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    cases a <;> simp [historyOfSteps, ih]

/-! ## §17.3.1.3 Silent Sets & Stop-Stripping Indistinguishability -/

/-- Action `a` is silent on `Q`: no node in `Q` sends, receives, invokes, responds, or takes
an internal step; only `.stop q` (`q ∈ Q`) may mention a node of `Q`. -/
def SilentAction {n : Nat} {M Val Local : Type} (Q : Finset (Fin n)) :
    NetAct n M Val Local → Prop
  | .invoke i _ => i ∉ Q
  | .respond i _ => i ∉ Q
  | .internal i _ => i ∉ Q
  | .send e _ => e.1 ∉ Q
  | .receive e _ => e.2 ∉ Q
  | .stop i => i ∈ Q

/-- Every step in `steps` is silent on `Q`. -/
def SilentOn {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (Q : Finset (Fin n)) (steps : List (NetAct n M Val Local × NetConfig n State M)) : Prop :=
  ∀ p ∈ steps, SilentAction Q p.1

/-- Action `a` is strictly active outside `Q` (silent on `Q` AND not a `.stop`). -/
def ActiveOutside {n : Nat} {M Val Local : Type} (Q : Finset (Fin n)) :
    NetAct n M Val Local → Prop
  | .invoke i _ => i ∉ Q
  | .respond i _ => i ∉ Q
  | .internal i _ => i ∉ Q
  | .send e _ => e.1 ∉ Q
  | .receive e _ => e.2 ∉ Q
  | .stop _ => False

/-- Replace the local states of all nodes `q ∈ Q` with their initial state in `s0`, leaving
nodes outside `Q` and all FIFO channels unchanged. -/
def resetQ {n : Nat} {State : Fin n → Type} {M : Type}
    (Q : Finset (Fin n)) (s0 s : NetConfig n State M) : NetConfig n State M
  | .inl i => if i ∈ Q then s0 (.inl i) else s (.inl i)
  | .inr e => s (.inr e)

private lemma role_absent_on_Q_of_activeOutside {n : Nat} {M Val Local : Type}
    {Q : Finset (Fin n)} {a : NetAct n M Val Local} (hAct : ActiveOutside Q a)
    {q : Fin n} (hq : q ∈ Q) :
    PointToPoint.role (completeTopo n) (.inl q) a = .absent := by
  cases a with
  | invoke i _ =>
    have hne : q ≠ i := fun h => hAct (h ▸ hq)
    simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hne]
  | respond i _ =>
    have hne : q ≠ i := fun h => hAct (h ▸ hq)
    simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hne]
  | internal i _ =>
    have hne : q ≠ i := fun h => hAct (h ▸ hq)
    simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hne]
  | send e _ =>
    have hne : q ≠ e.1 := fun h => hAct (h ▸ hq)
    simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne]
  | receive e _ =>
    have hne : q ≠ e.2 := fun h => hAct (h ▸ hq)
    simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne]
  | stop _ => exact False.elim hAct

private lemma role_absent_outside_Q_of_stop {n : Nat} {M Val Local : Type}
    {Q : Finset (Fin n)} {q : Fin n} (hq : q ∈ Q) {i : Fin n} (hi : i ∉ Q) :
    PointToPoint.role (completeTopo n) (.inl i) (.stop q : NetAct n M Val Local) = .absent := by
  have hne : q ≠ i := fun h => hi (h ▸ hq)
  simp [PointToPoint.role, PointToPoint.control, listener, hne]

private lemma resetQ_step_of_stop {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Q : Finset (Fin n)} {s0 s s' : NetConfig n State M} {q : Fin n} (hq : q ∈ Q)
    (hStep : (PointToPoint.network P).step s (.stop q) s') :
    resetQ Q s0 s' = resetQ Q s0 s := by
  funext c
  cases c with
  | inl i =>
    by_cases hi : i ∈ Q
    · simp [resetQ, hi]
    · simp only [resetQ, hi, ↓reduceIte]
      have hI := hStep.2 (.inl i)
      have hAbs : (family P (.inl i)).role (.stop q) = .absent := by
        rw [family_role]; exact role_absent_outside_Q_of_stop hq hi
      simpa [Participates, hAbs] using hI
  | inr e =>
    simp only [resetQ]
    have hE := hStep.2 (.inr e)
    have hAbs : (family P (.inr e)).role (.stop q) = .absent := by
      simp [family, fifo, LabeledFIFO.channel, port]
    simpa [Participates, hAbs] using hE

private lemma resetQ_step_of_activeOutside {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Q : Finset (Fin n)} {s0 s s' : NetConfig n State M} {a : NetAct n M Val Local}
    (hAct : ActiveOutside Q a)
    (hStep : (PointToPoint.network P).step s a s') :
    (PointToPoint.network P).step (resetQ Q s0 s) a (resetQ Q s0 s') := by
  refine ⟨hStep.1, fun c => ?_⟩
  cases c with
  | inl i =>
    by_cases hi : i ∈ Q
    · have hAbs : (family P (.inl i)).role a = .absent := by
        rw [family_role]; exact role_absent_on_Q_of_activeOutside hAct hi
      simp [Participates, hAbs, resetQ, hi]
    · simp only [resetQ, hi, ↓reduceIte]
      exact hStep.2 (.inl i)
  | inr e =>
    simp only [resetQ]
    exact hStep.2 (.inr e)

/-- Filter out all `.stop` steps and reset `Q` states to `s0`. -/
def stripSteps {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (Q : Finset (Fin n)) (s0 : NetConfig n State M) :
    List (NetAct n M Val Local × NetConfig n State M) →
    List (NetAct n M Val Local × NetConfig n State M)
  | [] => []
  | (a, s') :: tl =>
    match a with
    | .stop _ => stripSteps Q s0 tl
    | _ => (a, resetQ Q s0 s') :: stripSteps Q s0 tl

private lemma stripSteps_valid {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    (Q : Finset (Fin n)) (s0 : NetConfig n State M) :
    ∀ {s : NetConfig n State M} {l : List (NetAct n M Val Local × NetConfig n State M)},
      ValidSteps P s l → SilentOn Q l →
      ValidSteps P (resetQ Q s0 s) (stripSteps Q s0 l)
  | _, [], _, _ => trivial
  | s, (a, s') :: tl, hV, hSil => by
    have hSilHd : SilentAction Q a := hSil (a, s') List.mem_cons_self
    have hSilTl : SilentOn Q tl := fun p hp => hSil p (List.mem_cons_of_mem _ hp)
    cases a with
    | stop q =>
      simp only [stripSteps]
      rw [← resetQ_step_of_stop hSilHd hV.1]
      exact stripSteps_valid Q s0 hV.2 hSilTl
    | invoke i x =>
      exact ⟨resetQ_step_of_activeOutside hSilHd hV.1, stripSteps_valid Q s0 hV.2 hSilTl⟩
    | respond i y =>
      exact ⟨resetQ_step_of_activeOutside hSilHd hV.1, stripSteps_valid Q s0 hV.2 hSilTl⟩
    | internal i d =>
      exact ⟨resetQ_step_of_activeOutside hSilHd hV.1, stripSteps_valid Q s0 hV.2 hSilTl⟩
    | send e m =>
      exact ⟨resetQ_step_of_activeOutside hSilHd hV.1, stripSteps_valid Q s0 hV.2 hSilTl⟩
    | receive e m =>
      exact ⟨resetQ_step_of_activeOutside hSilHd hV.1, stripSteps_valid Q s0 hV.2 hSilTl⟩

private lemma stripSteps_activeOutside {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (Q : Finset (Fin n)) (s0 : NetConfig n State M)
    {l : List (NetAct n M Val Local × NetConfig n State M)} (hSil : SilentOn Q l) :
    ∀ p ∈ stripSteps Q s0 l, ActiveOutside Q p.1 := by
  induction l with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    have hHd := hSil (a, s') List.mem_cons_self
    have hTl := fun p hp => hSil p (List.mem_cons_of_mem _ hp)
    cases a with
    | stop _ => exact ih hTl
    | invoke _ _ | respond _ _ | internal _ _ | send _ _ | receive _ _ =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hHd
      · exact ih hTl p hmem

private lemma stripSteps_history {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (Q : Finset (Fin n)) (s0 : NetConfig n State M) (seq : Fin n → Nat)
    (l : List (NetAct n M Val Local × NetConfig n State M)) :
    historyOfSteps seq (stripSteps Q s0 l) = historyOfSteps seq l := by
  induction l generalizing seq with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    cases a <;> simp [stripSteps, historyOfSteps, ih]

private lemma resetQ_self {n : Nat} {State : Fin n → Type} {M : Type}
    (Q : Finset (Fin n)) (s0 : NetConfig n State M) :
    resetQ Q s0 s0 = s0 := by
  funext c; cases c <;> simp [resetQ]

/-- **Lemma 1 (Stop-Stripping Indistinguishability)**:
Stripping all `.stop q` (`q ∈ Q`) events from any finite execution silent on `Q` produces a
valid failure-free finite execution of `PointToPoint.network P` from the exact same `start`
configuration, active strictly outside `Q`, with identical external register history. -/
theorem strip_stops_on_silent {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    (Q : Finset (Fin n)) (e : FinExec P) (hSil : SilentOn Q e.steps) :
    ∃ e' : FinExec P,
      e'.start = e.start ∧
      (∀ p ∈ e'.steps, ActiveOutside Q p.1) ∧
      NoStopsList e'.steps ∧
      e'.history = e.history := by
  have hValid : ValidSteps P e.start (stripSteps Q e.start e.steps) := by
    have h := stripSteps_valid Q e.start e.valid hSil
    rwa [resetQ_self] at h
  refine ⟨⟨e.start, stripSteps Q e.start e.steps, e.init, hValid⟩, rfl,
    stripSteps_activeOutside Q e.start hSil, ?_, stripSteps_history Q e.start (fun _ => 0) e.steps⟩
  intro p hp i hEq
  have hAct := stripSteps_activeOutside Q e.start hSil p hp
  rw [hEq] at hAct
  exact hAct

/-! ## §17.3.1.4 Partition Gluing (`eP ++ eQ`) -/

/-- Combine a `Pset`-configuration `sP` with a `Qset`-configuration `sQ`:
nodes in `Qset` and FIFO channels `(q, _)` sourced in `Qset` come from `sQ`;
nodes outside `Qset` and FIFO channels `(p, _)` sourced outside `Qset` come from `sP`. -/
def glueConfig {n : Nat} {State : Fin n → Type} {M : Type}
    (Q : Finset (Fin n)) (sP sQ : NetConfig n State M) : NetConfig n State M
  | .inl i => if i ∈ Q then sQ (.inl i) else sP (.inl i)
  | .inr e => if e.1 ∈ Q then sQ (.inr e) else sP (.inr e)

private lemma activeOutside_preserves_Q_and_Q_channels {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Q : Finset (Fin n)} {s s' : NetConfig n State M} {a : NetAct n M Val Local}
    (hAct : ActiveOutside Q a)
    (hStep : (PointToPoint.network P).step s a s') :
    (∀ q ∈ Q, s' (.inl q) = s (.inl q)) ∧
    (∀ e : Fin n × Fin n, e.1 ∈ Q → s (.inr e) = ([] : List M) → s' (.inr e) = ([] : List M)) := by
  constructor
  · intro q hq
    have hQ := hStep.2 (.inl q)
    have hAbs : (family P (.inl q)).role a = .absent := by
      rw [family_role]; exact role_absent_on_Q_of_activeOutside hAct hq
    simpa [Participates, hAbs] using hQ
  · intro e he1 hEmpty
    have hE := hStep.2 (.inr e)
    cases a with
    | send d m =>
      have hne : d ≠ e := fun h => hAct (h ▸ he1)
      have hAbs : (family P (.inr e)).role (.send d m) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port, hne]
      simpa [Participates, hAbs, hEmpty] using hE
    | receive d m =>
      by_cases hde : d = e
      · subst hde
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
        rcases hE with ⟨p, hp, hEqS⟩
        cases Option.some.inj hp
        simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS
        rw [hEmpty] at hEqS; cases hEqS
      · have hAbs : (family P (.inr e)).role (.receive d m) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port, hde]
        simpa [Participates, hAbs, hEmpty] using hE
    | invoke _ _ | respond _ _ | internal _ _ | stop _ =>
      simpa [Participates, family, fifo, LabeledFIFO.channel, port, hEmpty] using hE

private lemma activeOutside_lastState_preserves_Q {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Q : Finset (Fin n)} :
    ∀ {s : NetConfig n State M} {l : List (NetAct n M Val Local × NetConfig n State M)},
      ValidSteps P s l → (∀ p ∈ l, ActiveOutside Q p.1) →
      (∀ e : Fin n × Fin n, e.1 ∈ Q → s (.inr e) = ([] : List M)) →
      (∀ q ∈ Q, lastStateOf s l (.inl q) = s (.inl q)) ∧
      (∀ e : Fin n × Fin n, e.1 ∈ Q → lastStateOf s l (.inr e) = ([] : List M))
  | _, [], _, _, hEmp => ⟨fun _ _ => rfl, hEmp⟩
  | s, (a, s') :: tl, hV, hAct, hEmp => by
    have hHd := hAct (a, s') List.mem_cons_self
    have hTl := fun p hp => hAct p (List.mem_cons_of_mem _ hp)
    have ⟨hQ', hE'⟩ := activeOutside_preserves_Q_and_Q_channels hHd hV.1
    have ⟨hQ'', hE''⟩ := activeOutside_lastState_preserves_Q hV.2 hTl (fun e he => hE' e he (hEmp e he))
    exact ⟨fun q hq => (hQ'' q hq).trans (hQ' q hq), hE''⟩

private lemma init_channels_empty {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {s0 : NetConfig n State M} (hInit : (PointToPoint.network P).initial s0)
    (e : Fin n × Fin n) : s0 (.inr e) = ([] : List M) :=
  hInit (.inr e)

private lemma glueConfig_eq_sP_when_Q_initial {n : Nat} {State : Fin n → Type} {M : Type}
    {Q : Finset (Fin n)} {sP s0 : NetConfig n State M}
    (hQ : ∀ q ∈ Q, sP (.inl q) = s0 (.inl q))
    (hE : ∀ e : Fin n × Fin n, e.1 ∈ Q → sP (.inr e) = s0 (.inr e)) :
    glueConfig Q sP s0 = sP := by
  funext c
  cases c with
  | inl i =>
    by_cases hi : i ∈ Q
    · simp [glueConfig, hi, hQ i hi]
    · simp [glueConfig, hi]
  | inr e =>
    by_cases he : e.1 ∈ Q
    · simp [glueConfig, he, hE e he]
    · simp [glueConfig, he]

private lemma glue_step_for_Q {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Pset Qset : Finset (Fin n)} (hDisj : Disjoint Pset Qset) (hCover : ∀ i : Fin n, i ∈ Pset ∨ i ∈ Qset)
    (sP : NetConfig n State M)
    {s s' : NetConfig n State M} {a : NetAct n M Val Local}
    (hActQ : ActiveOutside Pset a)
    (hEmptyP : ∀ e : Fin n × Fin n, e.1 ∈ Pset → s (.inr e) = ([] : List M))
    (hStep : (PointToPoint.network P).step s a s') :
    (PointToPoint.network P).step (glueConfig Qset sP s) a (glueConfig Qset sP s') := by
  have hQ_iff : ∀ i : Fin n, i ∈ Qset ↔ i ∉ Pset := fun i => by
    constructor
    · intro hq hp; exact Finset.disjoint_left.mp hDisj hp hq
    · intro hnp; rcases hCover i with hp | hq
      · exact absurd hp hnp
      · exact hq
  refine ⟨hStep.1, fun c => ?_⟩
  cases c with
  | inl i =>
    by_cases hi : i ∈ Qset
    · simp only [glueConfig, hi, ↓reduceIte]
      exact hStep.2 (.inl i)
    · have hiP : i ∈ Pset := by rcases hCover i with hp | hq; exact hp; exact absurd hq hi
      have hAbs : (family P (.inl i)).role a = .absent := by
        rw [family_role]; exact role_absent_on_Q_of_activeOutside hActQ hiP
      simp [Participates, hAbs, glueConfig, hi]
  | inr e =>
    by_cases he : e.1 ∈ Qset
    · simp only [glueConfig, he, ↓reduceIte]
      exact hStep.2 (.inr e)
    · have heP : e.1 ∈ Pset := by rcases hCover e.1 with hp | hq; exact hp; exact absurd hq he
      simp only [glueConfig, he, ↓reduceIte]
      -- No step of `eQ` can send on `e` (since `e.1 ∈ Pset`) or receive on `e` (since `s (.inr e) = []`!).
      cases a with
      | send d m =>
        have hne : d ≠ e := fun h => hActQ (h ▸ heP)
        have hAbs : (family P (.inr e)).role (.send d m) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port, hne]
        simp [Participates, hAbs]
      | receive d m =>
        have hne : d ≠ e := by
          intro hEq; subst hEq
          have hE := hStep.2 (.inr d)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩
          cases Option.some.inj hp
          simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS
          rw [hEmptyP d heP] at hEqS; cases hEqS
        have hAbs : (family P (.inr e)).role (.receive d m) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port, hne]
        simp [Participates, hAbs]
      | invoke _ _ | respond _ _ | internal _ _ | stop _ =>
        simp [Participates, family, fifo, LabeledFIFO.channel, port]

private lemma validSteps_append {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {s : NetConfig n State M}
    {l1 l2 : List (NetAct n M Val Local × NetConfig n State M)}
    (h1 : ValidSteps P s l1) (h2 : ValidSteps P (lastStateOf s l1) l2) :
    ValidSteps P s (l1 ++ l2) := by
  induction l1 generalizing s with
  | nil => exact h2
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    exact ⟨h1.1, ih h1.2 h2⟩

private lemma validSteps_glue_Q {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Pset Qset : Finset (Fin n)} (hDisj : Disjoint Pset Qset) (hCover : ∀ i : Fin n, i ∈ Pset ∨ i ∈ Qset)
    (sP : NetConfig n State M) :
    ∀ {s : NetConfig n State M} {l : List (NetAct n M Val Local × NetConfig n State M)},
      ValidSteps P s l →
      (∀ p ∈ l, ActiveOutside Pset p.1) →
      (∀ e : Fin n × Fin n, e.1 ∈ Pset → s (.inr e) = ([] : List M)) →
      ValidSteps P (glueConfig Qset sP s) (l.map (fun p => (p.1, glueConfig Qset sP p.2)))
  | _, [], _, _, _ => trivial
  | s, (a, s') :: tl, hV, hAct, hEmp => by
    have hHd := hAct (a, s') List.mem_cons_self
    have hTl := fun p hp => hAct p (List.mem_cons_of_mem _ hp)
    have hStep' := glue_step_for_Q hDisj hCover sP hHd hEmp hV.1
    have hEmp' : ∀ e : Fin n × Fin n, e.1 ∈ Pset → s' (.inr e) = ([] : List M) :=
      fun e he => (activeOutside_preserves_Q_and_Q_channels hHd hV.1).2 e he (hEmp e he)
    exact ⟨hStep', validSteps_glue_Q hDisj hCover sP hV.2 hTl hEmp'⟩

/-- **Lemma 2 (Split-Brain Partition Gluing)**:
Given two failure-free executions `eP` (active only in `Pset`) and `eQ` (active only in `Qset`)
from the same initial configuration `s0` where `Pset` and `Qset` partition `Fin n`,
there is a valid failure-free execution `ePQ` of `PointToPoint.network P` whose external history
is `historyOfSteps (fun _ => 0) eP.steps ++ historyOfSteps (seqAfter (fun _ => 0) eP.steps) eQ.steps`
(and if `eP` only acts on `Pset` and `eQ` only acts on `Qset`, `seqAfter` on `Qset` is still `0`,
so the history is literally `eP.history ++ eQ.history`!). -/
private lemma seqAfter_activeOutside {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (Q : Finset (Fin n)) (seq : Fin n → Nat)
    {l : List (NetAct n M Val Local × NetConfig n State M)}
    (hAct : ∀ p ∈ l, ActiveOutside Q p.1) :
    ∀ q ∈ Q, seqAfter seq l q = seq q := by
  induction l generalizing seq with
  | nil => intro _ _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    have hHd := hAct (a, s') List.mem_cons_self
    have hTl := fun p hp => hAct p (List.mem_cons_of_mem _ hp)
    cases a with
    | respond i y =>
      intro q hq
      have hne : q ≠ i := fun h => hHd (h ▸ hq)
      simp only [seqAfter]
      rw [ih (Function.update seq i (seq i + 1)) hTl q hq, Function.update_of_ne hne]
    | invoke _ _ | internal _ _ | send _ _ | receive _ _ | stop _ =>
      exact ih seq hTl

private lemma historyOfSteps_congr_active {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (Pset : Finset (Fin n)) (seq1 seq2 : Fin n → Nat)
    {l : List (NetAct n M Val Local × NetConfig n State M)}
    (hAct : ∀ p ∈ l, ActiveOutside Pset p.1)
    (hEq : ∀ i ∉ Pset, seq1 i = seq2 i) :
    historyOfSteps seq1 l = historyOfSteps seq2 l := by
  induction l generalizing seq1 seq2 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    have hHd := hAct (a, s') List.mem_cons_self
    have hTl := fun p hp => hAct p (List.mem_cons_of_mem _ hp)
    cases a with
    | invoke i inp =>
      simp only [historyOfSteps, hEq i hHd]
      congr 1; exact ih seq1 seq2 hTl hEq
    | respond i out =>
      simp only [historyOfSteps, hEq i hHd]
      congr 1
      apply ih _ _ hTl
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hEq j hj]
    | internal _ _ | send _ _ | receive _ _ | stop _ =>
      exact ih seq1 seq2 hTl hEq

theorem partition_glue {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Pset Qset : Finset (Fin n)} (hDisj : Disjoint Pset Qset) (hCover : ∀ i : Fin n, i ∈ Pset ∨ i ∈ Qset)
    (eP eQ : FinExec P) (hSameStart : eP.start = eQ.start)
    (hActP : ∀ p ∈ eP.steps, ActiveOutside Qset p.1)
    (hActQ : ∀ p ∈ eQ.steps, ActiveOutside Pset p.1) :
    ∃ ePQ : FinExec P,
      NoStopsList ePQ.steps ∧
      ePQ.history = eP.history ++ eQ.history := by
  let sP := lastStateOf eP.start eP.steps
  have hEmp0 : ∀ e : Fin n × Fin n, eP.start (.inr e) = ([] : List M) := init_channels_empty (P := P) eP.init
  have hEmp0Q : ∀ e : Fin n × Fin n, eQ.start (.inr e) = ([] : List M) := init_channels_empty (P := P) eQ.init
  have ⟨hPresQ, hPresE⟩ :=
    activeOutside_lastState_preserves_Q eP.valid hActP (fun e _ => hEmp0 e)
  have hGlueStart : glueConfig Qset sP eQ.start = sP := by
    apply glueConfig_eq_sP_when_Q_initial
    · intro q hq; rw [← hSameStart]; exact hPresQ q hq
    · intro e he; simp only [sP]; rw [hPresE e he, hEmp0Q e]
  let gluedQ := eQ.steps.map (fun p => (p.1, glueConfig Qset sP p.2))
  have hValidQ : ValidSteps P sP gluedQ := by
    rw [← hGlueStart]
    exact validSteps_glue_Q hDisj hCover sP eQ.valid hActQ (fun e _ => hEmp0Q e)
  have hValidPQ : ValidSteps P eP.start (eP.steps ++ gluedQ) :=
    validSteps_append eP.valid hValidQ
  refine ⟨⟨eP.start, eP.steps ++ gluedQ, eP.init, hValidPQ⟩, ?_, ?_⟩
  · intro p hp i hEq
    rcases List.mem_append.mp hp with hp1 | hp2
    · have := hActP p hp1; rw [hEq] at this; exact this
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
      have := hActQ q hq; rw [hEq] at this; exact this
  · simp only [FinExec.history, historyOfSteps_append, gluedQ, historyOfSteps_map_state]
    congr 1
    apply historyOfSteps_congr_active Pset _ _ hActQ
    intro i hiNotP
    have hiQ : i ∈ Qset := by rcases hCover i with hp | hq; exact absurd hp hiNotP; exact hq
    exact seqAfter_activeOutside Qset (fun _ => 0) hActP i hiQ

/-! ## §17.3.1.5 Linearizability Contradiction Lemmas -/

/-- If `Replay registerStep s ops` runs over a list of operations none of which is a `.write`,
then every `.read` in `ops` returns `.value s` and the state remains `s`. -/
private lemma replay_no_writes {Val : Type} {h : History (RegInput Val) (RegOutput Val)}
    {s : Val} {ops : List (Chosen h)}
    (hRep : Replay registerStep s ops)
    (hNoW : ∀ op ∈ ops, ∀ v, op.input ≠ .write v) :
    ∀ op ∈ ops, op.input = .read → op.output = .value s := by
  induction ops generalizing s with
  | nil => intro _ hp; cases hp
  | cons a tl ih =>
    obtain ⟨next, hStep, hTl⟩ := hRep
    have hA : a.input = .read := by
      cases hIn : a.input with
      | read => rfl
      | write v => exact absurd hIn (hNoW a List.mem_cons_self v)
    rw [hA] at hStep
    simp only [registerStep, transition, Prod.mk.injEq] at hStep
    obtain ⟨hOut, hNext⟩ := hStep
    subst hNext
    intro op hop hIn
    rcases List.mem_cons.mp hop with rfl | hmem
    · exact hOut.symm
    · exact ih hTl (fun o ho => hNoW o (List.mem_cons_of_mem _ ho)) op hmem hIn

/-- **Lemma 3 (Solo Read Returns `v0`)**:
If a history `h` has no `.write` invocations and contains a completed `.read` returning `.value out`,
then any `Linearization registerStep v0 h ops` forces `out = v0`. -/
lemma read_alone_returns_v0 {Val : Type} {v0 out : Val}
    {h : History (RegInput Val) (RegOutput Val)}
    (hNoWrites : ∀ idx : Fin h.length, ∀ k v, h.get idx ≠ .invoke k (.write v))
    {rIdx : Fin h.length} {k : Key}
    (hResp : h.get rIdx = .respond k (.value out))
    {ops : List (Chosen h)} (hLin : Linearization registerStep v0 h ops) :
    out = v0 := by
  obtain ⟨⟨_, hValid, _, hCovers⟩, hRep, _⟩ := hLin
  have hMem : some rIdx ∈ ops.map Chosen.response :=
    hCovers rIdx (by rw [hResp]; rfl)
  obtain ⟨op, hop, hOpR⟩ := List.mem_map.mp hMem
  have hV := hValid op hop
  have hNoW : ∀ a ∈ ops, ∀ v, a.input ≠ .write v := by
    intro a ha v hIn
    have hVa := hValid a ha
    exact hNoWrites a.invocation a.key v (by rw [hVa.1, hIn])
  have hOpIn : op.input = .read := by
    cases hI : op.input with
    | read => rfl
    | write v => exact absurd hI (hNoW op hop v)
  have hOutV0 := replay_no_writes hRep hNoW op hop hOpIn
  have hV2 := hV.2; rw [hOpR] at hV2
  have hEqResp := hV2.2.symm.trans hResp
  have hOutEq : op.output = .value out := by injection hEqResp
  have hValEq : Output.value out = Output.value v0 := hOutEq.symm.trans hOutV0
  injection hValEq

/-- Helper: if `opW` appears strictly before `opR` in `ops` (via `List.Pairwise` or splitting `ops`),
`opW.input = .write v1`, `opR.input = .read`, and no operation in `ops` other than `opW` is a write,
then `Replay registerStep s ops` forces `opR.output = .value v1`. -/
private lemma replay_write_before_read {Val : Type} {h : History (RegInput Val) (RegOutput Val)}
    {s v1 : Val} {l1 l2 : List (Chosen h)} {opW opR : Chosen h}
    (hRep : Replay registerStep s (l1 ++ opW :: l2))
    (hW : opW.input = .write v1)
    (hRMem : opR ∈ l2)
    (hR : opR.input = .read)
    (hNoOtherW : ∀ a ∈ l2, ∀ v, a.input ≠ .write v) :
    opR.output = .value v1 := by
  induction l1 generalizing s with
  | nil =>
    obtain ⟨next, hStep, hTl⟩ := hRep
    rw [hW] at hStep
    simp only [registerStep, transition, Prod.mk.injEq] at hStep
    obtain ⟨_, hNext⟩ := hStep
    subst hNext
    exact replay_no_writes hTl hNoOtherW opR hRMem hR
  | cons x xs ih =>
    obtain ⟨next, _, hTl⟩ := hRep
    exact ih hTl

/-- Extract `l1, l2` splitting `ops` at `opW` when `opW ∈ ops`, `opR ∈ ops`, and `RealTime`
orders `opW` before `opR`. -/
private lemma list_split_ordered {α : Type} {R : α → α → Prop} {l : List α}
    (hPw : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hNotBA : ¬ R b a) (hne : a ≠ b) :
    ∃ l1 l2, l = l1 ++ a :: l2 ∧ b ∈ l2 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hPw
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact ⟨[], xs, rfl, hb'⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (hPw.1 a ha') hNotBA
      · obtain ⟨l1, l2, hEq, hb2⟩ := ih hPw.2 ha' hb'
        exact ⟨x :: l1, l2, by simp [hEq], hb2⟩

/-- **Lemma 4 (Completed Write Followed by Read Returns `v1`)**:
In `h = h1 ++ h2`, if `h1` contains a completed `.write v1` (with response in `h1`),
`h2` contains a completed `.read` returning `.value out` (with invocation and response in `h2`),
and no other `.write` invocation occurs anywhere in `h1 ++ h2`, then any
`Linearization registerStep v0 (h1 ++ h2) ops` forces `out = v1`. -/
lemma write_then_read_returns_v1 {Val : Type} {v0 v1 out : Val}
    {h1 h2 : History (RegInput Val) (RegOutput Val)}
    {kW kR : Key}
    {iW rW : Fin h1.length}
    (hInvW : h1.get iW = .invoke kW (.write v1))
    (hRespW : h1.get rW = .respond kW .ack)
    {iR rR : Fin h2.length}
    (hInvR : h2.get iR = .invoke kR .read)
    (hRespR : h2.get rR = .respond kR (.value out))
    (hUniqueWrite : ∀ idx : Fin (h1 ++ h2).length, ∀ k v,
      (h1 ++ h2).get idx = .invoke k (.write v) → idx.val = iW.val)
    {ops : List (Chosen (h1 ++ h2))}
    (hLin : Linearization registerStep v0 (h1 ++ h2) ops) :
    out = v1 := by
  obtain ⟨⟨hWF, hValid, hNodup, hCovers⟩, hRep, hRT⟩ := hLin
  let rW' : Fin (h1 ++ h2).length := ⟨rW.val, by simp; omega⟩
  let rR' : Fin (h1 ++ h2).length := ⟨h1.length + rR.val, by simp⟩
  have hGetRW : (h1 ++ h2).get rW' = .respond kW .ack := by
    simpa [rW', List.get_eq_getElem, List.getElem_append_left rW.isLt] using hRespW
  have hGetRR : (h1 ++ h2).get rR' = .respond kR (.value out) := by
    simp [rR', List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [List.get_eq_getElem] using hRespR
  have hMemW : some rW' ∈ ops.map Chosen.response := hCovers rW' (by rw [hGetRW]; rfl)
  have hMemR : some rR' ∈ ops.map Chosen.response := hCovers rR' (by rw [hGetRR]; rfl)
  obtain ⟨opW, hopW, hOpWR⟩ := List.mem_map.mp hMemW
  obtain ⟨opR, hopR, hOpRR⟩ := List.mem_map.mp hMemR
  have hVW := hValid opW hopW
  have hVR := hValid opR hopR
  have hVW2 := hVW.2; rw [hOpWR] at hVW2
  have hVR2 := hVR.2; rw [hOpRR] at hVR2
  -- Identify `opW.invocation = iW'` and `opW.input = .write v1`.
  have hKW : opW.key = kW := by
    have hEq := hVW2.2.symm.trans hGetRW; injection hEq
  let iW' : Fin (h1 ++ h2).length := ⟨iW.val, by simp; omega⟩
  have hGetIW : (h1 ++ h2).get iW' = .invoke kW (.write v1) := by
    simp [iW', List.get_eq_getElem, List.getElem_append_left iW.isLt]
    simpa [List.get_eq_getElem] using hInvW
  have hInvWEq : opW.invocation = iW' :=
    hWF.1 opW.invocation iW' (by rw [hVW.1, hGetIW, hKW]; rfl) (by rw [hVW.1, hGetIW]; rfl)
  have hWInput : opW.input = .write v1 := by
    have hEq := (hInvWEq ▸ hVW.1).symm.trans hGetIW; injection hEq
  -- Identify `opR.invocation = iR'` and `opR.input = .read`, `opR.output = .value out`.
  have hKR : opR.key = kR := by
    have hEq := hVR2.2.symm.trans hGetRR; injection hEq
  let iR' : Fin (h1 ++ h2).length := ⟨h1.length + iR.val, by simp⟩
  have hGetIR : (h1 ++ h2).get iR' = .invoke kR .read := by
    simp [iR', List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [List.get_eq_getElem] using hInvR
  have hInvREq : opR.invocation = iR' :=
    hWF.1 opR.invocation iR' (by rw [hVR.1, hGetIR, hKR]; rfl) (by rw [hVR.1, hGetIR]; rfl)
  have hRInput : opR.input = .read := by
    have hEq := (hInvREq ▸ hVR.1).symm.trans hGetIR; injection hEq
  have hROut : opR.output = .value out := by
    have hEq := hVR2.2.symm.trans hGetRR; injection hEq
  -- Since `rW'.val < h1.length ≤ iR'.val`, `opW` strictly precedes `opR` in real time!
  have hPrec : RealTime (h1 ++ h2) opW opR := by
    refine ⟨rW', ⟨by rw [hGetRW, hKW]; rfl, by rw [hGetRW]; rfl⟩, ?_⟩
    rw [hInvREq]
    have hRLt : rW.val < h1.length := rW.isLt
    show rW.val < h1.length + iR.val
    omega
  have hNotRev : ¬ (¬ RealTime (h1 ++ h2) opW opR) := fun h => h hPrec
  have hNeWR : opW ≠ opR := fun h => by subst h; rw [hWInput] at hRInput; cases hRInput
  obtain ⟨l1, l2, hOpsEq, hRInL2⟩ :=
    list_split_ordered hRT hopW hopR hNotRev hNeWR
  -- No operation in `l2` can be a `.write` (by `hUniqueWrite` and `hNodup`).
  have hNoOtherW : ∀ a ∈ l2, ∀ v, a.input ≠ .write v := by
    intro a ha v hIn
    have haOps : a ∈ ops := by rw [hOpsEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
    have hVa := hValid a haOps
    have hIdxEq : a.invocation.val = iW.val :=
      hUniqueWrite a.invocation a.key v (by rw [hVa.1, hIn])
    have hInvEq : a.invocation = opW.invocation := Fin.ext (by rw [hInvWEq]; exact hIdxEq)
    rw [hOpsEq, List.map_append, List.map_cons, List.nodup_append] at hNodup
    have hNodTail := (List.nodup_cons.mp hNodup.2.1).1
    exact hNodTail (List.mem_map.mpr ⟨a, ha, hInvEq⟩)
  rw [hOpsEq] at hRep
  have hOutV1 := replay_write_before_read hRep hWInput hRInL2 hRInput hNoOtherW
  have hEq : Output.value out = Output.value v1 := hROut.symm.trans hOutV1
  injection hEq

/-! ## §17.3.1.6 Main Impossibility Theorem (`n ≤ 2f`, Lynch Theorem 17.5) -/

/-- Specification of an `f`-resilient wait-free atomic register protocol `P` on `n` processes
(even for a single fixed writer `w` and a single fixed reader `rd`):
1. **Atomicity (Safety)**: Every failure-free finite execution `e : FinExec P` whose external
   history is `WellFormed` admits an `AtomicHistory.Linearization registerStep v0 e.history ops`.
2. **`f`-Crash Solo Termination (Liveness)**: From a common initial configuration `s0`,
   for any crash set `F` with `|F| ≤ f`:
   - if `w ∉ F`, there is a finite execution silent on `F` in which only `w` invokes `.write v1`
     and receives `.respond w .ack` (so `e.history = [.invoke ⟨w, 0⟩ (.write v1), .respond ⟨w, 0⟩ .ack]`);
   - if `rd ∉ F`, there is a finite execution silent on `F` in which only `rd` invokes `.read`
     and receives `.respond rd (.value out)` (so `e.history = [.invoke ⟨rd, 0⟩ .read, .respond ⟨rd, 0⟩ (.value out)]`). -/
structure ImplementsSWSRAtomicRegister {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    (P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local)
    (v0 v1 : Val) (w rd : Fin n) (f : Nat) : Prop where
  atomic : ∀ e : FinExec P, NoStopsList e.steps → WellFormed e.history →
    ∃ ops : List (Chosen e.history), Linearization registerStep v0 e.history ops
  commonInit : ∃ s0 : NetConfig n State M,
    (∀ F : Finset (Fin n), F.card ≤ f → w ∉ F →
      ∃ e : FinExec P, e.start = s0 ∧ SilentOn F e.steps ∧
        e.history = [.invoke ⟨w.val, 0⟩ (.write v1), .respond ⟨w.val, 0⟩ .ack]) ∧
    (∀ F : Finset (Fin n), F.card ≤ f → rd ∉ F →
      ∃ e : FinExec P, ∃ out : Val, e.start = s0 ∧ SilentOn F e.steps ∧
        e.history = [.invoke ⟨rd.val, 0⟩ .read, .respond ⟨rd.val, 0⟩ (.value out)])

private lemma wellFormed_two_event_history {Val : Type} (k : Key) (inp : RegInput Val) (out : RegOutput Val) :
    WellFormed ([Event.invoke k inp, Event.respond k out] : History (RegInput Val) (RegOutput Val)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i1 i2 _ hInv
    fin_cases i1 <;> fin_cases i2 <;> simp [Event.isInvocation] at hInv ⊢
  · intro rIdx hResp
    fin_cases rIdx
    · simp [Event.isInvocation] at hResp
    · exact ⟨⟨0, by simp⟩, by simp, rfl, rfl⟩
  · intro i1 i2 ⟨hLt, hI1, hI2, _⟩
    fin_cases i1 <;> fin_cases i2 <;> simp [Event.isInvocation] at hLt hI1 hI2

private lemma wellFormed_four_event_history {n : Nat} {Val : Type} {w rd : Fin n} (hne : w ≠ rd)
    (v1 out : Val) :
    WellFormed ([Event.invoke ⟨w.val, 0⟩ (.write v1), Event.respond ⟨w.val, 0⟩ .ack,
                 Event.invoke ⟨rd.val, 0⟩ .read, Event.respond ⟨rd.val, 0⟩ (.value out)] :
      History (RegInput Val) (RegOutput Val)) := by
  have hNeVal : w.val ≠ rd.val := fun h => hne (Fin.ext h)
  refine ⟨?_, ?_, ?_⟩
  · intro i1 i2 hK hInv
    fin_cases i1 <;> fin_cases i2 <;> simp [Event.isInvocation, Event.key] at hK hInv ⊢ <;>
      first | exact absurd hK hNeVal | exact absurd hK.symm hNeVal
  · intro rIdx hResp
    fin_cases rIdx
    · simp [Event.isInvocation] at hResp
    · exact ⟨⟨0, by simp⟩, by simp, rfl, rfl⟩
    · simp [Event.isInvocation] at hResp
    · exact ⟨⟨2, by simp⟩, by simp, rfl, rfl⟩
  · intro i1 i2 ⟨hLt, hI1, hI2, hProc⟩
    fin_cases i1 <;> fin_cases i2 <;> simp [Event.isInvocation, Event.key] at hLt hI1 hI2 hProc
    exact absurd hProc hNeVal

/-- **§17.3.1 Majority Partition Impossibility (`n ≤ 2f`, Lynch Theorem 17.5 — SWSR Form)**:
For `n ≥ 2`, `n ≤ 2 * f`, `v0 ≠ v1`, and distinct writer/reader `w ≠ rd`, NO asynchronous
point-to-point network protocol on `Fin n` can implement an `f`-resilient wait-free atomic
register! -/
theorem swsr_partition_impossibility {n f : Nat} {State : Fin n → Type} {M Val Local : Type}
    (hn : 2 ≤ n) (hf : n ≤ 2 * f)
    {v0 v1 : Val} (hNeVal : v0 ≠ v1)
    {w rd : Fin n} (hNeWR : w ≠ rd)
    (P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local) :
    ¬ ImplementsSWSRAtomicRegister P v0 v1 w rd f := by
  intro hImpl
  -- Partition `Fin n` into two disjoint subsets `Pset` and `Qset` with `w ∈ Pset`, `rd ∈ Qset`,
  -- `Pset.card ≤ f`, and `Qset.card ≤ f`!
  let others := (Finset.univ : Finset (Fin n)).erase w |>.erase rd
  have hOthersCard : others.card = n - 2 := by
    have h1 : ((Finset.univ : Finset (Fin n)).erase w).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
    have hRdMem : rd ∈ (Finset.univ : Finset (Fin n)).erase w :=
      Finset.mem_erase.mpr ⟨hNeWR.symm, Finset.mem_univ rd⟩
    rw [Finset.card_erase_of_mem hRdMem, h1]; omega
  obtain ⟨S, hSSub, hSCard⟩ := Finset.exists_subset_card_eq (s := others) (n := n / 2 - 1) (by omega)
  let Pset : Finset (Fin n) := insert w S
  let Qset : Finset (Fin n) := Finset.univ \ Pset
  have hwNotS : w ∉ S := fun hw => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSSub hw)).2).1 rfl
  have hrdNotS : rd ∉ S := fun hr => (Finset.mem_erase.mp (hSSub hr)).1 rfl
  have hwP : w ∈ Pset := Finset.mem_insert_self w S
  have hrdNotP : rd ∉ Pset := by
    intro hMem
    rcases Finset.mem_insert.mp hMem with hEq | hInS
    · exact hNeWR hEq.symm
    · exact hrdNotS hInS
  have hrdQ : rd ∈ Qset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ rd, hrdNotP⟩
  have hwNotQ : w ∉ Qset := fun h => (Finset.mem_sdiff.mp h).2 hwP
  have hDisj : Disjoint Pset Qset := disjoint_sdiff_self_right
  have hCover : ∀ i : Fin n, i ∈ Pset ∨ i ∈ Qset := fun i => by
    by_cases hi : i ∈ Pset
    · exact Or.inl hi
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
  have hPCard : Pset.card ≤ f := by
    rw [Finset.card_insert_of_notMem hwNotS, hSCard]; omega
  have hQCard : Qset.card ≤ f := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hwNotS, hSCard]
    omega
  -- Obtain the two `f`-crash solo executions from the common initial state `s0`.
  obtain ⟨s0, hSoloW, hSoloR⟩ := hImpl.commonInit
  obtain ⟨eW_raw, hStartW, hSilW, hHistW⟩ := hSoloW Qset hQCard hwNotQ
  obtain ⟨eR_raw, out, hStartR, hSilR, hHistR⟩ := hSoloR Pset hPCard hrdNotP
  -- Strip `.stop` events from both executions.
  obtain ⟨eP, hStartP, hActP, _, hHistP⟩ := strip_stops_on_silent Qset eW_raw hSilW
  obtain ⟨eQ, hStartQ, hActQ, hNoStopQ, hHistQ⟩ := strip_stops_on_silent Pset eR_raw hSilR
  have hHistP' : eP.history = [.invoke ⟨w.val, 0⟩ (.write v1), .respond ⟨w.val, 0⟩ .ack] :=
    hHistP.trans hHistW
  have hHistQ' : eQ.history = [.invoke ⟨rd.val, 0⟩ .read, .respond ⟨rd.val, 0⟩ (.value out)] :=
    hHistQ.trans hHistR
  -- Step 1: By linearizability of `eQ` alone, `out = v0`.
  have hWFQ : WellFormed eQ.history := by
    rw [hHistQ']; exact wellFormed_two_event_history ⟨rd.val, 0⟩ .read (.value out)
  obtain ⟨opsQ, hLinQ⟩ := hImpl.atomic eQ hNoStopQ hWFQ
  have hOutV0 : out = v0 := by
    have hEx : ∃ ops, Linearization registerStep v0
        ([Event.invoke ⟨rd.val, 0⟩ .read, Event.respond ⟨rd.val, 0⟩ (.value out)] : History (RegInput Val) (RegOutput Val)) ops :=
      hHistQ' ▸ ⟨opsQ, hLinQ⟩
    obtain ⟨opsQ', hLinQ'⟩ := hEx
    exact read_alone_returns_v0
      (hNoWrites := fun idx k v hEq => by fin_cases idx <;> simp at hEq)
      (rIdx := ⟨1, by simp⟩) (k := ⟨rd.val, 0⟩) rfl hLinQ'
  -- Step 2: Glue `eP` followed by `eQ` into a single failure-free execution `ePQ`.
  have hSameStart : eP.start = eQ.start := by rw [hStartP, hStartW, hStartQ, hStartR]
  obtain ⟨ePQ, hNoStopPQ, hHistPQ⟩ := partition_glue hDisj hCover eP eQ hSameStart hActP hActQ
  have hHistPQ' : ePQ.history =
      [.invoke ⟨w.val, 0⟩ (.write v1), .respond ⟨w.val, 0⟩ .ack] ++
      [.invoke ⟨rd.val, 0⟩ .read, .respond ⟨rd.val, 0⟩ (.value out)] := by
    rw [hHistPQ, hHistP', hHistQ']
  -- Step 3: By linearizability of `ePQ`, `out = v1`.
  have hWFPQ : WellFormed ePQ.history := by
    rw [hHistPQ']; exact wellFormed_four_event_history hNeWR v1 out
  obtain ⟨opsPQ, hLinPQ⟩ := hImpl.atomic ePQ hNoStopPQ hWFPQ
  have hOutV1 : out = v1 := by
    have hEx : ∃ ops, Linearization registerStep v0
        ([Event.invoke ⟨w.val, 0⟩ (.write v1), Event.respond ⟨w.val, 0⟩ .ack] ++
         [Event.invoke ⟨rd.val, 0⟩ .read, Event.respond ⟨rd.val, 0⟩ (.value out)] : History (RegInput Val) (RegOutput Val)) ops :=
      hHistPQ' ▸ ⟨opsPQ, hLinPQ⟩
    obtain ⟨opsPQ', hLinPQ'⟩ := hEx
    exact write_then_read_returns_v1
      (iW := ⟨0, by simp⟩) (rW := ⟨1, by simp⟩) rfl rfl
      (iR := ⟨0, by simp⟩) (rR := ⟨1, by simp⟩) rfl rfl
      (hUniqueWrite := fun idx k v hEq => by fin_cases idx <;> simp at hEq ⊢)
      hLinPQ'
  exact hNeVal (hOutV0.symm.trans hOutV1)

/-- **§17.3.1 Majority Partition Impossibility (`n ≤ 2f`, Lynch Theorem 17.5 — General MWMR Form)**:
For `n ≥ 2`, `n ≤ 2 * f`, and `v0 ≠ v1`, no asynchronous point-to-point network protocol on `Fin n`
can implement an `f`-resilient wait-free MWMR atomic register. -/
theorem majority_partition_impossibility {n f : Nat} {State : Fin n → Type} {M Val Local : Type}
    (hn : 2 ≤ n) (hf : n ≤ 2 * f)
    {v0 v1 : Val} (hNeVal : v0 ≠ v1)
    (P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local)
    (hAll : ∀ w rd : Fin n, w ≠ rd → ImplementsSWSRAtomicRegister P v0 v1 w rd f) :
    False := by
  let w : Fin n := ⟨0, by omega⟩
  let rd : Fin n := ⟨1, by omega⟩
  have hNe : w ≠ rd := by intro h; have := congrArg Fin.val h; simp [w, rd] at this
  exact swsr_partition_impossibility hn hf hNeVal hNe P (hAll w rd hNe)


end DistributedAlgorithms.SharedMemoryVsNetworks.PartitionBound

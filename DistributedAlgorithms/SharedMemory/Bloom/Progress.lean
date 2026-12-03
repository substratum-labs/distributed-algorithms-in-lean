import DistributedAlgorithms.SharedMemory.Bloom.Simulation
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

namespace DistributedAlgorithms.SharedMemory.Bloom

open AtomicHistory RegisterPrecedence
open scoped BigOperators

section

def WriterPhase.accessesLeft : WriterPhase Tag Val → Nat
  | .sample _ => 2
  | .publish .. => 1
  | _ => 0

def ReaderPhase.accessesLeft : ReaderPhase Tag Val → Nat
  | .first => 3
  | .second _ => 2
  | .reread .. => 1
  | _ => 0

def Protocol.accessesLeft (s : Protocol Tag Val readers) : Port readers → Nat
  | .inl p => (s.writer p).accessesLeft
  | .inr p => (s.reader p).accessesLeft

def Action.accessCost : Action Val → Nat
  | .external _ => 0
  | _ => 1

def Label.costFor (owner : Port readers) (step : Label readers Val) : Nat :=
  if step.1 = owner then step.2.accessCost else 0

def Action.isInvocation : Action Val → Bool
  | .external (.invoke ..) => true
  | _ => false

private theorem Step.spend {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {p owner action} (step : Step rules Val readers p s action t)
    (noInvoke : p = owner → action.isInvocation = false) :
    t.accessesLeft owner + Label.costFor owner (p, action) = s.accessesLeft owner := by
  cases owner <;> cases step <;> simp [Protocol.accessesLeft, Label.costFor, Action.accessCost]
  all_goals try
    split
    · subst_vars
      simp_all [Action.isInvocation, WriterPhase.accessesLeft, ReaderPhase.accessesLeft]
    · simp_all [Function.update_of_ne, ne_comm]
  case inl.invokeWrite q value p idle =>
    by_cases same : q = p
    · subst q
      have impossible := noInvoke rfl
      simp [Action.isInvocation] at impossible
    · simp [same]
  case inl.replyWrite q p ready =>
    by_cases same : q = p
    · subst q
      simp [ready, WriterPhase.accessesLeft]
    · simp [same]
  case inr.invokeRead q p idle =>
    by_cases same : q = p
    · subst q
      have impossible := noInvoke rfl
      simp [Action.isInvocation] at impossible
    · simp [same]
  case inr.replyRead q p value ready =>
    by_cases same : q = p
    · subst q
      simp [ready, ReaderPhase.accessesLeft]
    · simp [same]

theorem Run.spend {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
    (run : Run rules s word t) (owner : Port readers)
    (noInvoke : ∀ label ∈ word, label.1 = owner → label.2.isInvocation = false) :
    t.accessesLeft owner + (word.map (Label.costFor owner)).sum = s.accessesLeft owner := by
  induction run with
  | nil => simp
  | cons step tail ih =>
    have first := step.spend (noInvoke _ List.mem_cons_self)
    have rest := ih (fun label member => noInvoke label (List.mem_cons_of_mem _ member))
    simp only [List.map_cons, List.sum_cons]
    omega

def operationAccesses : Input Val → Nat
  | .write _ => 2
  | .read => 3

private theorem Step.invoke_credit {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {owner key input} (invoked : Step rules Val readers owner s (.external (.invoke key input)) t) :
    t.accessesLeft owner = operationAccesses input := by
  cases invoked <;> simp [Protocol.accessesLeft, WriterPhase.accessesLeft, ReaderPhase.accessesLeft,
    operationAccesses]

private theorem Step.reply_credit {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {owner key output} (replied : Step rules Val readers owner s (.external (.respond key output)) t) :
    s.accessesLeft owner = 0 := by
  cases replied with
  | replyWrite ready => simp [Protocol.accessesLeft, ready, WriterPhase.accessesLeft]
  | replyRead ready => simp [Protocol.accessesLeft, ready, ReaderPhase.accessesLeft]

theorem Run.completed_accesses {rules : Rules Tag}
    {before s t after : Protocol Tag Val readers} {word owner key input output}
    (invoked : Step rules Val readers owner before (.external (.invoke key input)) s)
    (run : Run rules s word t)
    (noInvoke : ∀ label ∈ word, label.1 = owner → label.2.isInvocation = false)
    (replied : Step rules Val readers owner t (.external (.respond key output)) after) :
    (word.map (Label.costFor owner)).sum = operationAccesses input := by
  simpa only [invoked.invoke_credit, replied.reply_credit, Nat.zero_add] using run.spend owner noInvoke

end

section

instance : Fintype Writer where
  elems := {.first, .second}
  complete p := by cases p <;> simp

def WriterPhase.instructions : WriterPhase Tag Val → Nat
  | .idle => 0
  | .sample _ => 3
  | .publish .. => 2
  | .ready => 1

def ReaderPhase.instructions : ReaderPhase Tag Val → Nat
  | .idle => 0
  | .first => 4
  | .second _ => 3
  | .reread .. => 2
  | .ready _ => 1

def Protocol.instructions (s : Protocol Tag Val readers) : Port readers → Nat
  | .inl p => (s.writer p).instructions
  | .inr p => (s.reader p).instructions

abbrev Protocol.pending (s : Protocol Tag Val readers) (p : Port readers) := 0 < s.instructions p

theorem Step.other_local {rules : Rules Tag} {s t : Protocol Tag Val readers} {p q a}
    (step : Step rules Val readers p s a t) (other : q ≠ p) :
    t.instructions q = s.instructions q ∧ t.serial q = s.serial q := by
  cases q <;> cases step <;> simp_all [Protocol.instructions, Function.update_of_ne]

/-- A step of a pending port is either its matching reply or one of the
remaining primitive instructions of the same call. -/
theorem Step.pending_step {rules : Rules Tag} {s t : Protocol Tag Val readers} {p a}
    (step : Step rules Val readers p s a t) (active : s.pending p) :
    t.instructions p + 1 = s.instructions p ∧
      ((∃ out, a = .external (.respond (key s p) out)) ∨
        (t.pending p ∧ t.serial p = s.serial p)) := by
  cases step <;> simp_all [Protocol.instructions, WriterPhase.instructions, ReaderPhase.instructions]

theorem Step.invoke_local {rules : Rules Tag} {s t : Protocol Tag Val readers} {p k input}
    (step : Step rules Val readers p s (.external (.invoke k input)) t) :
    s.instructions p = 0 ∧ t.pending p ∧ key t p = k ∧ k = key s p := by
  cases step <;> simp_all [Protocol.instructions, WriterPhase.instructions, ReaderPhase.instructions, key]

theorem Step.reply_local {rules : Rules Tag} {s t : Protocol Tag Val readers} {p k out}
    (step : Step rules Val readers p s (.external (.respond k out)) t) :
    s.pending p ∧ t.instructions p = 0 ∧ k = key s p ∧ t.serial p = s.serial p + 1 := by
  cases step <;> simp_all [Protocol.instructions, WriterPhase.instructions, ReaderPhase.instructions]

theorem Step.internal_local {rules : Rules Tag} {s t : Protocol Tag Val readers} {p a}
    (step : Step rules Val readers p s a t) (internal : ∀ e, a ≠ .external e) :
    t.pending p ∧ t.serial p = s.serial p ∧ t.instructions p + 1 = s.instructions p := by
  cases step <;> simp_all [Protocol.instructions, WriterPhase.instructions, ReaderPhase.instructions]

private theorem key_eq_of_serial {s t : Protocol Tag Val readers} {p : Port readers}
    (same : t.serial p = s.serial p) : key t p = key s p := by
  unfold key
  rw [same]

/-- A continuously pending caller receives steps from every sufficiently
late point in the execution. Other ports have no fairness premise. -/
def InfiniteRun.PortWeakFair {rules : Rules Tag} (run : InfiniteRun rules Val readers) (p : Port readers) : Prop :=
  ∀ lo, (∀ i ≥ lo, (run.state i).pending p) → ∃ i ≥ lo, (run.label i).1 = p

private theorem InfiniteRun.no_reply_keeps_pending {rules : Rules Tag} (run : InfiniteRun rules Val readers)
    {p : Port readers} {lo : Nat} {k : Key} (active : (run.state lo).pending p)
    (call : key (run.state lo) p = k)
    (noReply : ∀ i ≥ lo, ∀ out, run.label i ≠ (p, .external (.respond k out))) :
    ∀ i ≥ lo, (run.state i).pending p ∧ key (run.state i) p = k ∧
      (run.state (i + 1)).instructions p + (if (run.label i).1 = p then 1 else 0) =
        (run.state i).instructions p := by
  have next {i : Nat} (after : lo ≤ i) (busy : (run.state i).pending p) (same : key (run.state i) p = k) :
      (run.state (i + 1)).pending p ∧ key (run.state (i + 1)) p = k ∧
      (run.state (i + 1)).instructions p + (if (run.label i).1 = p then 1 else 0) =
        (run.state i).instructions p := by
    have step := run.step i
    by_cases own : (run.label i).1 = p
    · rw [own] at step
      obtain ⟨spent, reply | ⟨still, serial⟩⟩ := step.pending_step busy
      · obtain ⟨out, replied⟩ := reply
        rw [same] at replied
        exact (noReply i after out (Prod.ext own replied)).elim
      · exact ⟨still, (key_eq_of_serial serial).trans same, by simpa only [ite_eq_left own] using spent⟩
    · have unchanged := step.other_local (Ne.symm own)
      exact ⟨by change 0 < (run.state (i + 1)).instructions p; rwa [unchanged.1],
        (key_eq_of_serial unchanged.2).trans same,
        by rw [ite_eq_right own, Nat.add_zero, unchanged.1]⟩
  have stays (d : Nat) : (run.state (lo + d)).pending p ∧ key (run.state (lo + d)) p = k := by
    induction d with
    | zero => exact ⟨active, call⟩
    | succ d ih =>
      obtain ⟨newBusy, newKey, _⟩ := next (Nat.le_add_right lo d) ih.1 ih.2
      exact ⟨newBusy, newKey⟩
  intro i after
  have atI := stays (i - lo)
  rw [Nat.add_sub_of_le after] at atI
  exact ⟨atI.1, atI.2, (next after atI.1 atI.2).2.2⟩

theorem InfiniteRun.pending_completes {rules : Rules Tag} (run : InfiniteRun rules Val readers)
    (p : Port readers) (fair : run.PortWeakFair p) (lo : Nat) (active : (run.state lo).pending p) :
    ∃ i ≥ lo, ∃ out, run.label i = (p, .external (.respond (key (run.state lo) p) out)) := by
  classical
  by_contra! never
  have all := run.no_reply_keeps_pending active rfl never
  let credit (i : Nat) := (run.state i).instructions p
  have nonincrease (i j : Nat) (lower : lo ≤ i) (ordered : i ≤ j) : credit j ≤ credit i := by
    induction ordered with
    | refl => exact Nat.le_refl _
    | @step k bound ih =>
      have spent := (all k (lower.trans bound)).2.2
      change credit (k + 1) + _ = credit k at spent
      change credit (k + 1) ≤ credit i
      omega
  let attained (remaining : Nat) := ∃ i ≥ lo, credit i = remaining
  have someCredit : ∃ r, attained r := ⟨credit lo, lo, Nat.le_refl _, rfl⟩
  obtain ⟨minimumTime, lower, minimal⟩ := Nat.find_spec someCredit
  obtain ⟨j, later, scheduled⟩ := fair minimumTime (fun i iLater => (all i (lower.trans iLater)).1)
  have dropped := (all j (lower.trans later)).2.2
  rw [ite_eq_left scheduled] at dropped
  have before := nonincrease minimumTime j lower later
  have minimum := Nat.find_min' someCredit
    (show attained (credit (j + 1)) from ⟨j + 1, by omega, rfl⟩)
  change credit (j + 1) + 1 = credit j at dropped
  omega

theorem InfiniteRun.wait_free {rules : Rules Tag} (run : InfiniteRun rules Val readers)
    {i : Nat} {p : Port readers} {k : Key} {input : Input Val} (fair : run.PortWeakFair p)
    (invoked : run.label i = (p, .external (.invoke k input))) :
    ∃ j > i, ∃ out, run.label j = (p, .external (.respond k out)) := by
  have step := run.step i
  rw [invoked] at step
  obtain ⟨_, active, matched, _⟩ := Step.invoke_local step
  obtain ⟨j, later, out, response⟩ := run.pending_completes p fair (i + 1) active
  rw [matched] at response
  exact ⟨j, later, out, response⟩

end

section

def Rules.ReadEnabled (r : Rules Tag) : Prop :=
  ∀ a b, ∃ p, r.permits a b p

theorem integer_read_enabled : integer.ReadEnabled := by
  intro a b
  by_cases h : a = b + 1
  · refine ⟨.first, fun _ => rfl, fun reverse => ?_⟩
    omega
  · exact ⟨.second, fun exactOrder => (h exactOrder).elim, fun _ => rfl⟩

theorem boolean_read_enabled : boolean.ReadEnabled :=
  fun a b => ⟨chooseBool a b, rfl⟩

theorem Step.enabled {rules : Rules Tag} (read : rules.ReadEnabled)
    (s : Protocol Tag Val readers) (p : Port readers) (active : s.pending p) :
    ∃ a t, Step rules Val readers p s a t := by
  cases p with
  | inl p =>
    cases phase : s.writer p with
    | idle => simp [Protocol.instructions, phase, WriterPhase.instructions] at active
    | sample value => exact ⟨_, _, .sampleWrite phase⟩
    | publish value peer => exact ⟨_, _, .publish phase⟩
    | ready => exact ⟨_, _, .replyWrite phase⟩
  | inr p =>
    cases phase : s.reader p with
    | idle => simp [Protocol.instructions, phase, ReaderPhase.instructions] at active
    | first => exact ⟨_, _, .sampleFirst phase⟩
    | second left => exact ⟨_, _, .sampleSecond phase⟩
    | reread left right =>
      obtain ⟨actor, legal⟩ := read left right
      exact ⟨_, _, .reread phase legal⟩
    | ready value => exact ⟨_, _, .replyRead phase⟩

theorem Run.append {rules : Rules Tag} {s u t : Protocol Tag Val readers} {xs ys}
    (first : Run rules s xs u) (second : Run rules u ys t) : Run rules s (xs ++ ys) t := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

theorem Run.other_credit {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
    (run : Run rules s word t) (p : Port readers)
    (silent : ∀ label ∈ word, label.1 ≠ p) : t.instructions p = s.instructions p := by
  induction run with
  | nil => rfl
  | cons step tail ih =>
    exact (ih (fun label mem => silent label (List.mem_cons_of_mem _ mem))).trans
      (step.other_local (Ne.symm (silent _ List.mem_cons_self))).1

/-- Run the already pending operation of one port to completion without
starting any new operation. -/
theorem Run.drain_port {rules : Rules Tag} (reads : rules.ReadEnabled)
    (s : Protocol Tag Val readers) (p : Port readers) :
    ∃ word t, Run rules s word t ∧ t.instructions p = 0 ∧
      word.length = s.instructions p ∧
      ∀ label ∈ word, label.1 = p ∧ label.2.isInvocation = false := by
  induction ec : s.instructions p using Nat.strong_induction_on generalizing s with
  | ind count ih =>
    by_cases empty : count = 0
    · exact ⟨[], s, .nil _, ec.trans empty, by simp [empty], by simp⟩
    · have active : s.pending p := by change 0 < s.instructions p; omega
      obtain ⟨a, mid, step⟩ := Step.enabled reads s p active
      have spends := (step.pending_step active).1
      have smaller : mid.instructions p < count := by omega
      obtain ⟨word, t, run, done, length, owned⟩ := ih _ smaller mid rfl
      refine ⟨(p,a) :: word, t, .cons step run, done, ?_, ?_⟩
      · simpa only [List.length_cons, length, ec] using spends
      · intro label member
        rcases List.mem_cons.mp member with same | later
        · subst label
          refine ⟨rfl, ?_⟩
          cases a with
          | external e =>
            cases e with
            | respond _ _ => rfl
            | invoke _ _ =>
              have idle := step.invoke_local.1
              change 0 < s.instructions p at active
              omega
          | readTag | readValue | writeCell => rfl
        · exact owned label later

theorem Run.drain_ports {rules : Rules Tag} (reads : rules.ReadEnabled)
    (ports : List (Port readers)) (s : Protocol Tag Val readers) :
    ∃ word t, Run rules s word t ∧ (∀ p ∈ ports, t.instructions p = 0) ∧
      ∀ label ∈ word, label.2.isInvocation = false := by
  induction ports generalizing s with
  | nil => exact ⟨[], s, .nil _, by simp, by simp⟩
  | cons p rest ih =>
    obtain ⟨left, mid, first, done, noStarts⟩ := ih s
    obtain ⟨right, t, second, pDone, _, owner⟩ := Run.drain_port reads mid p
    refine ⟨left ++ right, t, first.append second, ?_, ?_⟩
    · intro q member
      rcases List.mem_cons.mp member with same | tail
      · subst q
        exact pDone
      · by_cases same : q = p
        · simpa [same] using pDone
        · have retained := second.other_credit q (fun label present eq => same (eq.symm.trans (owner label present).1))
          exact retained.trans (done q tail)
    · intro label present
      rcases List.mem_append.mp present with old | recent
      · exact noStarts label old
      · exact (owner label recent).2

end

section

instance [Finite Tag] [Finite Val] : Finite (Register Tag Val) :=
  Finite.of_injective (fun r => (r.tag, r.value)) (by
    intro a b same
    cases a
    cases b
    cases same
    rfl)

instance [Finite Tag] [Finite Val] : Finite (WriterPhase Tag Val) := by
  let encode : WriterPhase Tag Val → Sum Bool (Sum Val (Val × Tag))
    | .idle => .inl false
    | .ready => .inl true
    | .sample value => .inr (.inl value)
    | .publish value tag => .inr (.inr (value, tag))
  exact Finite.of_injective encode (by intro a b same; cases a <;> cases b <;> simp_all [encode])

instance [Finite Tag] [Finite Val] : Finite (ReaderPhase Tag Val) := by
  let encode : ReaderPhase Tag Val → Sum Bool (Sum Tag (Sum (Tag × Tag) Val))
    | .idle => .inl false
    | .first => .inl true
    | .second tag => .inr (.inl tag)
    | .reread a b => .inr (.inr (.inl (a, b)))
    | .ready value => .inr (.inr (.inr value))
  exact Finite.of_injective encode (by intro a b same; cases a <;> cases b <;> simp_all [encode])

/-- Serial numbers are assigned to events for history bookkeeping.
The operational configuration stores the two actual registers and
only the writer and reader control data. -/
structure Configuration (Val : Type) (readers : Nat) where
  cell : Writer → Register Bool Val
  writer : Writer → WriterPhase Bool Val
  reader : Fin readers → ReaderPhase Bool Val

def Protocol.configuration (s : Protocol Bool Val readers) : Configuration Val readers :=
  ⟨s.cell, s.writer, s.reader⟩

theorem shared_cells : Fintype.card Writer = 2 := by decide

theorem finite_configurations [Finite Val] : Finite (Configuration Val readers) :=
  Finite.of_injective (fun s => (s.cell, s.writer, s.reader)) (by
    intro a b same
    cases a
    cases b
    cases same
    rfl)

inductive Instruction (Val : Type) where
  | invoke (input : Input Val)
  | reply (output : Output Val)
  | readTag (source : Writer)
  | writeCell (target : Writer)
  | readValue (source : Writer)

def Action.instruction : Action Val → Instruction Val
  | .external (.invoke _ input) => .invoke input
  | .external (.respond _ out) => .reply out
  | .readTag source => .readTag source
  | .writeCell target => .writeCell target
  | .readValue source => .readValue source

/-- Renaming event serials leaves the enabled operational transitions,
their primitive accesses, and their returned payloads unchanged. -/
theorem Step.configuration_invariant {s t alternate : Protocol Bool Val readers} {p a}
    (step : Step boolean Val readers p s a t)
    (same : alternate.configuration = s.configuration) :
    ∃ other next, Step boolean Val readers p alternate other next ∧
      other.instruction = a.instruction ∧ next.configuration = t.configuration := by
  obtain ⟨cells, writers, readersEq⟩ := Configuration.mk.injEq _ _ _ _ _ _ |>.mp same
  cases step with
  | invokeWrite idle =>
    exact ⟨_, _, .invokeWrite (by rw [writers]; exact idle), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩
  | sampleWrite phase =>
    exact ⟨_, _, .sampleWrite (by rw [writers]; exact phase), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩
  | publish phase =>
    exact ⟨_, _, .publish (by rw [writers]; exact phase), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩
  | replyWrite ready =>
    exact ⟨_, _, .replyWrite (by rw [writers]; exact ready), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩
  | invokeRead idle =>
    exact ⟨_, _, .invokeRead (by rw [readersEq]; exact idle), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩
  | sampleFirst phase =>
    exact ⟨_, _, .sampleFirst (by rw [readersEq]; exact phase), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩
  | sampleSecond phase =>
    exact ⟨_, _, .sampleSecond (by rw [readersEq]; exact phase), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩
  | reread phase choice =>
    refine ⟨_, _, .reread (by rw [readersEq]; exact phase) choice, rfl, ?_⟩
    simp [Protocol.configuration, cells, writers, readersEq]
  | replyRead ready =>
    exact ⟨_, _, .replyRead (by rw [readersEq]; exact ready), rfl, by simp [Protocol.configuration, cells, writers, readersEq]⟩

end

end DistributedAlgorithms.SharedMemory.Bloom

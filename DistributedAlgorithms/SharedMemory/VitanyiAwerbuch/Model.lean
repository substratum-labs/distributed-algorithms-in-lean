import DistributedAlgorithms.SharedMemory.RegisterPrecedence
import Mathlib.Data.Fintype.Prod

namespace DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

open AtomicHistory RegisterPrecedence

structure Record (Val : Type) where
  stamp : Nat
  writer : Nat
  value : Val

def Record.tag (r : Record Val) : Nat × Nat := (r.stamp, r.writer)

def Record.before (a b : Record Val) : Prop :=
  a.stamp < b.stamp ∨ (a.stamp = b.stamp ∧ a.writer < b.writer)

instance (a b : Record Val) : Decidable (a.before b) := by
  unfold Record.before
  infer_instance

def Record.later (a b : Record Val) : Record Val :=
  if a.before b then b else a

def Record.phantom (initial : Val) : Record Val := ⟨0, 0, initial⟩

def selected (p : Fin n) (input : Input Val) (seen : Record Val) : Record Val :=
  match input with
  | .read => seen
  | .write v => ⟨seen.stamp + 1, p.val, v⟩

def response (input : Input Val) (item : Record Val) : Output Val :=
  match input with
  | .read => .value item.value
  | .write _ => .ack

/-- Each pending operation samples its own row and then writes its own
column. A propagation phase retains the single record chosen after the
last sample. -/
inductive Phase (n : Nat) (Val : Type) where
  | idle
  | collect (input : Input Val) (next : Fin n) (best : Record Val)
  | propagate (input : Input Val) (next : Fin n) (item : Record Val)
  | reply (output : Output Val)

structure State (m readers : Nat) (Val : Type) where
  initial : Val
  cell : Fin (m + readers) → Fin (m + readers) → Record Val
  phase : Fin (m + readers) → Phase (m + readers) Val
  serial : Fin (m + readers) → Nat

/-- A cell address consists of its reader and writer ports. -/
theorem cell_count (m readers : Nat) :
    Fintype.card (Fin (m + readers) × Fin (m + readers)) = (m + readers) ^ 2 := by
  simp [pow_two]

def State.start (initial : Val) : State m readers Val :=
  ⟨initial, fun _ _ => Record.phantom initial, fun _ => .idle, fun _ => 0⟩

def State.key (s : State m readers Val) (p : Fin (m + readers)) : Key :=
  ⟨p.val, s.serial p⟩

def allowed (m : Nat) (p : Fin n) : Input Val → Prop
  | .read => m ≤ p.val
  | .write _ => p.val < m

inductive Access (n : Nat) (Val : Type) where
  | external (event : Event (Input Val) (Output Val))
  | load (reader writer : Fin n) (item : Record Val)
  | store (reader writer : Fin n) (item : Record Val)

def State.afterLoad (s : State m readers Val) (p : Fin (m + readers))
    (input : Input Val) (j : Fin (m + readers)) (best : Record Val) : Phase (m + readers) Val :=
  let best := best.later (s.cell p j)
  if h : j.val + 1 < m + readers then
    .collect input ⟨j.val + 1, h⟩ best
  else
    .propagate input ⟨0, Nat.zero_lt_of_lt p.isLt⟩ (selected p input best)

def State.afterStore (input : Input Val) (i : Fin n)
    (item : Record Val) : Phase n Val :=
  if h : i.val + 1 < n then
    .propagate input ⟨i.val + 1, h⟩ item
  else
    .reply (response input item)

/-- Each load observes one cell. Each store changes one cell. Only its row
owner can load a cell and only its column owner can store to it. -/
inductive Move {m readers : Nat} {Val : Type} (p : Fin (m + readers)) :
    State m readers Val → Access (m + readers) Val → State m readers Val → Prop where
  | invoke {s input} (idle : s.phase p = .idle) (role : allowed m p input) :
      Move p s (.external (.invoke (s.key p) input))
        {s with phase := Function.update s.phase p (.collect input ⟨0, Nat.zero_lt_of_lt p.isLt⟩ (Record.phantom s.initial))}
  | load {s input j best} (ready : s.phase p = .collect input j best) :
      Move p s (.load p j (s.cell p j))
        {s with phase := Function.update s.phase p (s.afterLoad p input j best)}
  | store {s input i item} (ready : s.phase p = .propagate input i item) :
      Move p s (.store i p item)
        {s with
          cell := Function.update s.cell i (Function.update (s.cell i) p item)
          phase := Function.update s.phase p (State.afterStore input i item)}
  | reply {s output} (ready : s.phase p = .reply output) :
      Move p s (.external (.respond (s.key p) output))
        {s with
          serial := Function.update s.serial p (s.serial p + 1)
          phase := Function.update s.phase p .idle}

def Phase.accessesLeft : Phase n Val → Nat
  | .idle | .reply _ => 0
  | .collect _ next _ => (n - next.val) + n
  | .propagate _ next _ => n - next.val

def Phase.busy : Phase n Val → Prop
  | .idle => False
  | _ => True

theorem Move.enabled {s : State m readers Val} {p : Fin (m + readers)}
    (pending : (s.phase p).busy) : ∃ a s', Move p s a s' := by
  cases h : s.phase p with
  | idle => simp [h, Phase.busy] at pending
  | collect input j best => exact ⟨_, _, .load h⟩
  | propagate input i item => exact ⟨_, _, .store h⟩
  | reply out => exact ⟨_, _, .reply h⟩

theorem Move.load_owner {s t : State m readers Val} {p i j : Fin (m + readers)} {item}
    (step : Move p s (.load i j item) t) : p = i ∧ item = s.cell i j ∧ t.cell = s.cell := by
  cases step
  exact ⟨rfl, rfl, rfl⟩

theorem Move.store_owner {s t : State m readers Val} {p i j : Fin (m + readers)} {item}
    (step : Move p s (.store i j item) t) :
    p = j ∧ t.cell = Function.update s.cell i (Function.update (s.cell i) j item) := by
  cases step
  exact ⟨rfl, rfl⟩

theorem Move.other_phase {s t : State m readers Val} {p q : Fin (m + readers)} {a}
    (step : Move p s a t) (different : q ≠ p) : t.phase q = s.phase q := by
  cases step <;> simp [Function.update_of_ne different]

def Access.localCost : Access n Val → Nat
  | .external _ => 0
  | .load .. | .store .. => 1

theorem Move.spend_load {s t : State m readers Val} {p i j : Fin (m + readers)} {item}
    (step : Move p s (.load i j item) t) :
    (t.phase p).accessesLeft + 1 = (s.phase p).accessesLeft := by
  cases step with
  | load ready =>
    rw [ready]
    simp only [Function.update_self, State.afterLoad]
    split <;> simp [Phase.accessesLeft]
    all_goals have := j.isLt; have := p.isLt; omega

theorem Move.spend_store {s t : State m readers Val} {p i j : Fin (m + readers)} {item}
    (step : Move p s (.store i j item) t) :
    (t.phase p).accessesLeft + 1 = (s.phase p).accessesLeft := by
  cases step with
  | store ready =>
    rw [ready]
    simp only [Function.update_self, State.afterStore]
    split <;> simp [Phase.accessesLeft]
    all_goals have := i.isLt; omega

abbrev Label (n : Nat) (Val : Type) := Fin n × Access n Val

inductive Run {m readers : Nat} {Val : Type} :
    State m readers Val → List (Label (m + readers) Val) → State m readers Val → Prop where
  | nil (s) : Run s [] s
  | cons (move : Move q s a mid) (tail : Run mid word t) : Run s ((q, a) :: word) t

def accessCost (p : Fin n) (label : Label n Val) : Nat :=
  if label.1 = p then label.2.localCost else 0

/-- In a segment without a new invocation on this port, all recorded own
loads and stores spend exactly their credit. Other ports cannot spend it. -/
theorem Run.accesses_spend_credit {s t : State m readers Val} {word}
    (run : Run s word t) (p : Fin (m + readers))
    (noNewInvocation : ∀ k v, (p, .external (.invoke k v)) ∉ word) :
    (t.phase p).accessesLeft + (word.map (accessCost p)).sum =
      (s.phase p).accessesLeft := by
  induction run with
  | nil => simp
  | @cons q start a mid rest finish move tail ih =>
    have later := ih (fun k v member => noNewInvocation k v (List.mem_cons_of_mem _ member))
    suffices charged : (mid.phase p).accessesLeft + accessCost p (q, a) =
        (start.phase p).accessesLeft by
      simp only [List.map_cons, List.sum_cons]
      omega
    by_cases same : q = p
    · subst q
      cases move with
      | invoke idle allowed =>
        exact (noNewInvocation _ _ List.mem_cons_self).elim
      | load ready =>
        have step := Move.spend_load (Move.load ready)
        simpa [accessCost, Access.localCost] using step
      | store ready =>
        have step := Move.spend_store (Move.store ready)
        simpa [accessCost, Access.localCost] using step
      | reply ready =>
        simp [ready, Function.update_self, accessCost, Access.localCost, Phase.accessesLeft]
    · rw [move.other_phase (Ne.symm same)]
      simp [accessCost, same]

private theorem Move.invoke_budget {start s : State m readers Val}
    {p : Fin (m + readers)} {k : Key} {v : Input Val}
    (called : Move p start (.external (.invoke k v)) s) :
    (s.phase p).accessesLeft = 2 * (m + readers) := by
  cases called
  simp [Phase.accessesLeft, Nat.two_mul]

private theorem Move.reply_budget {t finish : State m readers Val}
    {p : Fin (m + readers)} {k : Key} {out : Output Val}
    (replied : Move p t (.external (.respond k out)) finish) :
    (t.phase p).accessesLeft = 0 := by
  cases replied with
  | reply ready => simp [ready, Phase.accessesLeft]

/-- A matching invocation and reply, with no additional invocation on
the port in between, use exactly one pass over the row and one pass over
the column. This counts the accesses in the execution itself. -/
theorem Run.completed_accesses {start s t finish : State m readers Val} {word}
    {p : Fin (m + readers)} {k : Key} {v : Input Val} {out : Output Val}
    (called : Move p start (.external (.invoke k v)) s) (run : Run s word t)
    (noNewInvocation : ∀ k v, (p, .external (.invoke k v)) ∉ word)
    (replied : Move p t (.external (.respond k out)) finish) :
    (word.map (accessCost p)).sum = 2 * (m + readers) := by
  simpa [called.invoke_budget, replied.reply_budget] using run.accesses_spend_credit p noNewInvocation

def Record.atMost (a b : Record Val) : Prop :=
  a.stamp < b.stamp ∨ (a.stamp = b.stamp ∧ a.writer ≤ b.writer)

theorem Record.atMost_refl (a : Record Val) : a.atMost a := by
  simp [Record.atMost]

theorem Record.atMost_trans {a b c : Record Val}
    (ab : a.atMost b) (bc : b.atMost c) : a.atMost c := by
  unfold Record.atMost at *
  omega

theorem Record.atMost_of_before {a b : Record Val} (lt : a.before b) : a.atMost b := by
  unfold Record.before at lt
  unfold Record.atMost
  omega

theorem Record.atMost_of_not_before {a b : Record Val} (notLt : ¬ a.before b) : b.atMost a := by
  unfold Record.before at notLt
  unfold Record.atMost
  omega

theorem Record.left_atMost_later (a b : Record Val) : a.atMost (a.later b) := by
  unfold Record.later
  split
  · exact Record.atMost_of_before ‹_›
  · exact Record.atMost_refl _

theorem Record.right_atMost_later (a b : Record Val) : b.atMost (a.later b) := by
  unfold Record.later
  split
  · exact Record.atMost_refl _
  · exact Record.atMost_of_not_before ‹_›

theorem selected_atLeast (p : Fin n) (input : Input Val) (sample : Record Val) :
    sample.atMost (selected p input sample) := by
  cases input
  · exact sample.atMost_refl
  · exact Or.inl (Nat.lt_succ_self _)

theorem selected_write_fresh (p : Fin n) (sample cell : Record Val) (value : Val)
    (seen : cell.atMost sample) : cell.before (selected p (.write value) sample) := by
  unfold Record.atMost at seen
  apply Or.inl
  change cell.stamp < sample.stamp + 1
  omega

/-- The cell in a column belongs to the column owner, whose primitive
store changes at most one row. -/
theorem Move.other_column {s t : State m readers Val} {a : Access (m + readers) Val}
    {p q : Fin (m + readers)} (step : Move p s a t)
    (different : q ≠ p) (row : Fin (m + readers)) : t.cell row q = s.cell row q := by
  cases step with
  | store ready =>
    rename_i input i item
    by_cases sameRow : row = i
    · subst row
      simp [different]
    · simp [sameRow]
  | invoke | load | reply => rfl

def State.column (s : State m readers Val) (p : Fin (m + readers)) :
    Fin (m + readers) → Record Val := fun row => s.cell row p

/-- Between operations, a column is uniform. While writing it, its prefix
contains the new record and its remaining cells retain a common old record.
The sampled maximum includes the diagonal as soon as it has been sampled. -/
def ColumnOK {n : Nat} (p : Fin n) (phase : Phase n Val) (column : Fin n → Record Val) : Prop :=
  match phase with
  | .idle | .reply _ => ∀ row, column row = column p
  | .collect _ next best =>
      (∀ row, column row = column p) ∧ (p.val < next.val → (column p).atMost best)
  | .propagate _ next item =>
      ∃ old, old.atMost item ∧
        ∀ row, column row = if row.val < next.val then item else old

theorem start_column_ok (initial : Val) (p : Fin (m + readers)) :
    ColumnOK p ((State.start initial).phase p) ((State.start initial).column p) := by
  intro row
  rfl

private theorem diagonal_seen {s : State m readers Val} {p j : Fin (m + readers)}
    {best : Record Val} (earlier : p.val < j.val → (s.cell p p).atMost best)
    (sampled : p.val ≤ j.val) : (s.cell p p).atMost (best.later (s.cell p j)) := by
  rcases Nat.lt_or_eq_of_le sampled with prior | same
  · exact Record.atMost_trans (earlier prior) (best.left_atMost_later _)
  · have sameCell : p = j := Fin.ext same
    subst j
    exact best.right_atMost_later _

theorem Move.column_ok {s t : State m readers Val} {a : Access (m + readers) Val}
    {p q : Fin (m + readers)} (move : Move p s a t)
    (before : ColumnOK q (s.phase q) (s.column q)) :
    ColumnOK q (t.phase q) (t.column q) := by
  by_cases same : q = p
  · subst q
    cases move with
    | invoke idle role =>
      rw [idle] at before
      simpa [Function.update_self, ColumnOK, State.column] using before
    | reply ready =>
      rw [ready] at before
      simpa [Function.update_self, ColumnOK, State.column] using before
    | load ready =>
      rename_i input j best
      rw [ready] at before
      obtain ⟨uniform, scanned⟩ := before
      simp only [Function.update_self, State.afterLoad]
      split
      · refine ⟨uniform, ?_⟩
        intro prior
        exact diagonal_seen scanned (Nat.le_of_lt_succ prior)
      · rename_i last
        have atOrBefore : p.val ≤ j.val := by have := p.isLt; omega
        refine ⟨s.cell p p, Record.atMost_trans (diagonal_seen scanned atOrBefore) (selected_atLeast ..), ?_⟩
        intro row
        simpa [State.column] using uniform row
    | store ready =>
      rename_i input i item
      rw [ready] at before
      obtain ⟨old, lower, rows⟩ := before
      simp only [Function.update_self, State.afterStore]
      have updated (row : Fin (m + readers)) :
          Function.update s.cell i (Function.update (s.cell i) p item) row p =
            if row.val < i.val + 1 then item else old := by
        by_cases equal : row = i
        · subst row
          simp
        · have different : row.val ≠ i.val := fun equalVal => equal (Fin.ext equalVal)
          have samePrefix : row.val < i.val + 1 ↔ row.val < i.val := by omega
          simpa [equal, State.column, samePrefix] using rows row
      split
      · exact ⟨old, lower, updated⟩
      · rename_i last
        intro row
        have written (r : Fin (m + readers)) : r.val < i.val + 1 := by have := r.isLt; omega
        have updateValue (r : Fin (m + readers)) :
            Function.update s.cell i (Function.update (s.cell i) p item) r p = item := by
          simpa only [ite_true, written r] using updated r
        exact (updateValue row).trans (updateValue p).symm
  · rw [move.other_phase same, show t.column q = s.column q from funext (move.other_column same)]
    exact before

theorem Run.column_ok {s t : State m readers Val} {word} (run : Run s word t)
    (p : Fin (m + readers)) (before : ColumnOK p (s.phase p) (s.column p)) :
    ColumnOK p (t.phase p) (t.column p) := by
  induction run with
  | nil => exact before
  | cons step _ ih => exact ih (step.column_ok before)

theorem Move.cell_monotone {s t : State m readers Val} {a : Access (m + readers) Val}
    {p : Fin (m + readers)} (move : Move p s a t)
    (valid : ColumnOK p (s.phase p) (s.column p)) (row col : Fin (m + readers)) :
    (s.cell row col).atMost (t.cell row col) := by
  by_cases target : col = p
  · subst col
    cases move with
    | store ready =>
      rename_i input i item
      rw [ready] at valid
      obtain ⟨old, increasing, cells⟩ := valid
      by_cases updated : row = i
      · subst row
        have current : s.cell i p = old := by simpa [State.column] using cells i
        simpa [current] using increasing
      · simpa [updated] using (s.cell row p).atMost_refl
    | invoke | load | reply => exact (s.cell row p).atMost_refl
  · rw [move.other_column target]
    exact (s.cell row col).atMost_refl

theorem Run.cell_monotone {s t : State m readers Val} {word} (run : Run s word t)
    (valid : ∀ p, ColumnOK p (s.phase p) (s.column p)) (row col : Fin (m + readers)) :
    (s.cell row col).atMost (t.cell row col) := by
  induction run with
  | nil => exact Record.atMost_refl _
  | cons step tail ih =>
    exact Record.atMost_trans (step.cell_monotone (valid _) row col)
      (ih (fun p => step.column_ok (valid p)))

/-- An idle port has no outstanding instructions. An active port has
its remaining primitive accesses followed by one reply instruction. -/
def Phase.instructionsLeft : Phase n Val → Nat
  | .idle => 0
  | .reply _ => 1
  | localPhase@(.collect ..) | localPhase@(.propagate ..) =>
      localPhase.accessesLeft + 1

theorem Phase.instructions_of_busy {phase : Phase n Val} (pending : phase.busy) :
    phase.instructionsLeft = phase.accessesLeft + 1 := by
  cases phase <;> simp_all [Phase.instructionsLeft, Phase.accessesLeft, Phase.busy]

theorem Phase.idle_of_no_instructions {phase : Phase n Val}
    (empty : phase.instructionsLeft = 0) : phase = .idle := by
  cases phase <;> simp_all [Phase.instructionsLeft]

/-- A pending port can take a step that spends exactly one instruction,
independently of the activity at every other port. -/
theorem Move.enabled_spending {s : State m readers Val} {p : Fin (m + readers)}
    (pending : (s.phase p).busy) :
    ∃ a t, Move p s a t ∧ (t.phase p).instructionsLeft + 1 = (s.phase p).instructionsLeft := by
  cases h : s.phase p with
  | idle => simp [h, Phase.busy] at pending
  | collect input j best =>
    have action := Move.load h
    refine ⟨_, _, action, ?_⟩
    have charge := action.spend_load
    have stillPending : (s.afterLoad p input j best).busy := by
      unfold State.afterLoad
      split <;> trivial
    simp only [Function.update_self, Phase.instructions_of_busy stillPending] at charge ⊢
    simp only [Phase.instructionsLeft]
    rw [h] at charge
    omega
  | propagate input i item =>
    have action := Move.store h
    refine ⟨_, _, action, ?_⟩
    have charge := action.spend_store
    have stillPending : (State.afterStore input i item).busy := by
      unfold State.afterStore
      split <;> trivial
    simp only [Function.update_self, Phase.instructions_of_busy stillPending] at charge ⊢
    simp only [Phase.instructionsLeft]
    rw [h] at charge
    omega
  | reply out =>
    exact ⟨_, _, Move.reply h, by simp [Phase.instructionsLeft]⟩

/-- A finite run can drain a selected port by scheduling only that port.
The exhibited extension uses exactly its remaining own instructions. -/
theorem Run.drain_port (s : State m readers Val) (p : Fin (m + readers)) :
    ∃ word t, Run s word t ∧ t.phase p = .idle ∧
      word.length = (s.phase p).instructionsLeft ∧
      ∀ label ∈ word, label.1 = p ∧ ∀ k v, label.2 ≠ .external (.invoke k v) := by
  induction eqCount : (s.phase p).instructionsLeft using Nat.strong_induction_on generalizing s with
  | ind count ih =>
    by_cases empty : count = 0
    · have idle := Phase.idle_of_no_instructions (eqCount.trans empty)
      exact ⟨[], s, .nil s, idle, by simp [empty], by simp⟩
    · have pending : (s.phase p).busy := by
        cases phase : s.phase p <;> simp [Phase.busy]
        rw [phase] at eqCount
        exact (empty eqCount.symm).elim
      obtain ⟨a, mid, move, decrease⟩ := Move.enabled_spending pending
      have smaller : (mid.phase p).instructionsLeft < count := by omega
      obtain ⟨word, t, run, idle, length, own⟩ := ih _ smaller mid rfl
      refine ⟨(p,a) :: word, t, .cons move run, idle, ?_, ?_⟩
      · simpa only [List.length_cons, length, eqCount] using decrease
      · intro label member
        rcases List.mem_cons.mp member with rfl | later
        · refine ⟨rfl, ?_⟩
          intro k v equation
          change a = .external (.invoke k v) at equation
          subst a
          cases move with
          | invoke idle _ => simp [idle, Phase.busy] at pending
        · exact own label later

theorem Run.append {s mid t : State m readers Val} {left right}
    (first : Run s left mid) (second : Run mid right t) : Run s (left ++ right) t := by
  induction first with
  | nil => exact second
  | cons move _ ih => exact .cons move (ih second)

theorem Run.phase_eq_of_no_own_step {s t : State m readers Val} {word}
    (run : Run s word t) (p : Fin (m + readers))
    (silent : ∀ label ∈ word, label.1 ≠ p) : t.phase p = s.phase p := by
  induction run with
  | nil => rfl
  | cons move tail ih =>
    exact (ih (fun label member => silent label (List.mem_cons_of_mem _ member))).trans
      (move.other_phase (Ne.symm (silent _ List.mem_cons_self)))

/-- Append a finite suffix that drains any listed ports without starting
new calls. A port that has already been drained stays idle. -/
theorem Run.drain_ports (ports : List (Fin (m + readers))) (s : State m readers Val) :
    ∃ suffix t, Run s suffix t ∧ (∀ p ∈ ports, t.phase p = .idle) ∧
      ∀ label ∈ suffix, ∀ k v, label.2 ≠ .external (.invoke k v) := by
  induction ports generalizing s with
  | nil => exact ⟨[], s, .nil s, by simp, by simp⟩
  | cons p ports ih =>
    obtain ⟨rest, mid, ran, idle, noInvoke⟩ := ih s
    obtain ⟨word, t, finished, pIdle, _, own⟩ := Run.drain_port mid p
    refine ⟨rest ++ word, t, ran.append finished, ?_, ?_⟩
    · intro q member
      rcases List.mem_cons.mp member with same | tailMember
      · subst q
        exact pIdle
      · by_cases same : q = p
        · simpa [same] using pIdle
        · exact (finished.phase_eq_of_no_own_step q (fun label present =>
            fun eq => same (eq.symm.trans (own label present).1))).trans (idle q tailMember)
    · intro label present k v
      rcases List.mem_append.mp present with earlier | later
      · exact noInvoke label earlier k v
      · exact (own label later).2 k v

end DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

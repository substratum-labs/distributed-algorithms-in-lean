import DistributedAlgorithms.IOA.DecisionNetwork

/-! Time until every process has decided (Lynch, §8.6, Example 8.6.1). -/
namespace DistributedAlgorithms.IOA.DecisionNetwork

open scoped NNReal ENNReal

variable {I V Y : Type} [DecidableEq I] [Fintype I] [Nonempty V]
variable {f : (I → V) → Y} {r : Path (State I V) (Action I V Y)}

/-- A first init is selected by its process, regardless of the input value. -/
def IsInit (i : I) : Action I V Y → Prop
  | .init j _ => j = i
  | _ => False

def IsDecision (i : I) (a : Action I V Y) : Prop := owner a = some (.decide i)

abbrev AllInitialized (r : Path (State I V) (Action I V Y)) :=
  ∀ i, ∃ n, r.EventAt (IsInit i) n

abbrev AllDecided (r : Path (State I V) (Action I V Y)) :=
  ∀ i, ∃ n, r.EventAt (IsDecision i) n

noncomputable def lastFirstInit [Nonempty I] (inputs : AllInitialized r) : r.EventOccurrence :=
  Path.latestOccurrence fun i => Path.firstOccurrence (inputs i)

noncomputable def lastFirstDecision [Nonempty I] (seen : AllDecided r) : r.EventOccurrence :=
  Path.latestOccurrence fun i => Path.firstOccurrence (seen i)

/-- Finite positive process and channel deadlines are compatible with every
fixed fair path, regardless of the sizes of its gaps in event count. -/
theorem clock_nonempty (run : r.IsFairExecution (tasks f)) (ℓ d : Duration) :
    Nonempty (Path.Clock run (bounds ℓ d)) := by
  let small := min ℓ.val d.val
  let tick : Duration := ⟨small / 2, half_pos (lt_min ℓ.property d.property)⟩
  apply Path.clock_nonempty_of_finite_tasks run (bounds ℓ d) tick
  intro c b hb
  have sum : tick.val + tick.val = small := add_halves _
  rw [sum]
  rcases c with e | e | i
  · cases hb; exact min_le_left ..
  · cases hb; exact min_le_right ..
  · cases hb; exact min_le_left ..

omit [Fintype I] [Nonempty V] in
private theorem filled_init {s t : State I V} {a i} (step : Step f s a t)
    (hi : IsInit i a) : Filled t (i,i) := by
  cases step with
  | init j v =>
    change j = i at hi
    subst j
    exact ⟨v, Function.update_self ..⟩
  | send | deliver | decide => contradiction

omit [Fintype I] [Nonempty V] in
private theorem queued_send {s t : State I V} {a e} (step : Step f s a t)
    (hs : owner a = some (.send e)) : t.queue e ≠ [] := by
  cases step with
  | send other v own =>
    have eq : other = e := Sum.inl.inj (Option.some.inj hs)
    subst other
    simp [State.enqueue]
  | init | deliver | decide => simp [owner, Task.send, Task.deliver, Task.decide] at hs

omit [Fintype I] [Nonempty V] in
private theorem filled_delivery {s t : State I V} {a e} (step : Step f s a t)
    (hd : owner a = some (.deliver e)) : Filled t (e.val.2,e.val.1) := by
  cases step with
  | deliver other v tail head =>
    have eq : other = e := Sum.inl.inj (Sum.inr.inj (Option.some.inj hd))
    subst other
    exact ⟨v, Function.update_self ..⟩
  | init | send | decide => simp [owner, Task.send, Task.deliver, Task.decide] at hd

omit [Fintype I] [Nonempty V] in
private theorem filled_later (legal : r.Legal (automaton f)) {key n m} (le : n ≤ m)
    (h : Filled (r.stateAt n) key) : Filled (r.stateAt m) key :=
  Path.preserves_from legal (fun st => filled_step st) le h

variable [Nonempty I] (run : r.IsFairExecution (tasks f)) (inputs : AllInitialized r)

include run in
private theorem own_at_reference (i : I) :
    Filled (r.stateAt ((lastFirstInit inputs).val+1)) (i,i) := by
  obtain ⟨a,s,he,hi⟩ := Path.firstOccurrence_spec (inputs i)
  have filled := filled_init (run.1.2 _ _ _ he) hi
  have le := (Path.latestOccurrence_spec (fun j => Path.firstOccurrence (inputs j))).2 i
  apply filled_later run.1.2 (Nat.succ_le_succ le)
  rwa [Path.poststate he]

variable {ℓ d : Duration}

omit [Nonempty I] in
/-- Starting with a filled own slot, one send deadline and one FIFO deadline
suffice to fill the peer slot. The delivery may pop any older head. -/
theorem peer_filled_by (T : Path.Clock run (bounds ℓ d)) (e : Channel I) (n : ℕ)
    (own : Filled (r.stateAt n) (e.val.1,e.val.1)) :
    ∃ m, n ≤ m ∧ Filled (r.stateAt m) (e.val.2,e.val.1) ∧
      T.val m ≤ T.val n + ℓ.val + d.val := by
  obtain ⟨j, nj, ⟨a,s,he,member⟩, sent⟩ := T.property.service
    (c := Task.send e) (b := ℓ) rfl (fun m le => send_enabled (filled_later run.1.2 le own))
  have queued : (r.stateAt (j+1)).queue e ≠ [] := by
    rw [Path.poststate he]
    exact queued_send (run.1.2 _ _ _ he) member
  obtain ⟨k, jk, ⟨b,t,hk,close⟩, delivered⟩ := T.property.wait
    (.deliver e) (j+1) d rfl (deliver_enabled queued)
  refine ⟨k+1, (nj.trans (Nat.le_succ j)).trans (jk.trans (Nat.le_succ k)), ?_,
    delivered.trans (add_le_add_left sent _)⟩
  rw [Path.poststate hk]
  rcases close with member | off
  · exact filled_delivery (run.1.2 _ _ _ hk) member
  · have invariant : WaitingOrReceived (r.stateAt (k+1)) e :=
      Path.preserves_from run.1.2 (fun st => waitingOrReceived_step st)
        (jk.trans (Nat.le_succ _)) (Or.inl queued : WaitingOrReceived _ e)
    rw [Path.poststate hk] at invariant
    exact invariant.resolve_left fun h => off (deliver_enabled h)

/-- For each receiver choose the latest of the finitely many filling
boundaries. The own entry needs no channel, including in a singleton system. -/
theorem ready_by (T : Path.Clock run (bounds ℓ d)) (i : I) :
    ∃ m, (∀ j, Filled (r.stateAt m) (i,j)) ∧
      T.val m ≤ T.val ((lastFirstInit inputs).val+1) + ℓ.val + d.val := by
  let n := (lastFirstInit inputs).val + 1
  have arrives (j : I) : ∃ m, Filled (r.stateAt m) (i,j) ∧
      T.val m ≤ T.val n + ℓ.val + d.val := by
    by_cases eq : j = i
    · subst j
      exact ⟨n, own_at_reference run inputs i, (le_self_add).trans le_self_add⟩
    · let e : Channel I := ⟨(j,i), eq⟩
      obtain ⟨m, _, value, due⟩ := peer_filled_by run T e n (own_at_reference run inputs j)
      exact ⟨m, value, due⟩
  choose filledAt filled due using arrives
  obtain ⟨j, _, latest⟩ := Finset.univ.exists_max_image filledAt Finset.univ_nonempty
  exact ⟨filledAt j, fun k => filled_later run.1.2 (latest k (Finset.mem_univ k)) (filled k), due j⟩

/-- At least one actual decision per process by the three-stage bound,
on every admissible assignment to the given execution. -/
theorem decision_by (T : Path.Clock run (bounds ℓ d)) (i : I) :
    ∃ k, r.EventAt (IsDecision i) k ∧
      T.val (k+1) ≤ T.val ((lastFirstInit inputs).val+1) + (d.val + 2 * ℓ.val) := by
  obtain ⟨m, full, ready⟩ := ready_by run inputs T i
  obtain ⟨k, _, acts, due⟩ := T.property.service (c := Task.decide i) (b := ℓ) rfl
    (fun _ le => decide_enabled fun j => filled_later run.1.2 le (full j))
  refine ⟨k, acts, (due.trans (add_le_add_left ready ℓ.val)).trans_eq ?_⟩
  rw [two_mul]
  ac_rfl

include run inputs in
/-- First decisions exist on the path itself. Use one admissible clock to
prove occurrence, then forget that clock before taking the supremum. -/
theorem allDecided : AllDecided r := by
  let one : Duration := ⟨1, zero_lt_one⟩
  obtain ⟨T⟩ := clock_nonempty run one one
  intro i
  obtain ⟨k, seen, _⟩ := decision_by run inputs T i
  exact ⟨k, seen⟩

/-- Example 8.6.1. Both endpoints are selected in event order on this path.
An early first decision contributes zero truncated delay. -/
theorem timeToDecide_le (ℓ d : Duration) :
    Path.timeBetween run (bounds ℓ d) (clock_nonempty run ℓ d)
      (lastFirstInit inputs) (lastFirstDecision (allDecided run inputs)) ≤
      ((d.val + 2 * ℓ.val : ℝ≥0) : ℝ≥0∞) := by
  apply (Path.timeBetween_le_iff ..).2
  intro T
  obtain ⟨i,hi⟩ := (Path.latestOccurrence_spec
    (fun j => Path.firstOccurrence (allDecided run inputs j))).1
  change lastFirstDecision (allDecided run inputs) = _ at hi
  rw [hi, ENNReal.coe_le_coe, tsub_le_iff_right]
  obtain ⟨k,seen,due⟩ := decision_by run inputs T i
  have le := Path.firstOccurrence_le (allDecided run inputs i) seen
  exact (T.property.mono (Nat.succ_le_succ le)).trans (due.trans_eq (add_comm ..))

end DistributedAlgorithms.IOA.DecisionNetwork

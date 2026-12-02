import DistributedAlgorithms.IOA.Simulation
import DistributedAlgorithms.IOA.TraceProperty

/-! Reachable-state invariants (Lynch, *Distributed Algorithms*, §8.5.1, p. 216)
and the history-variable method (p. 219). An observer carries the finite visible
history of an execution as an extra state component. -/
namespace DistributedAlgorithms.IOA

namespace Automaton

/-- A state predicate holds at every endpoint of an initialized finite execution. -/
def IsInvariant (A : Automaton S Act) (P : S → Prop) : Prop :=
  ∀ s, A.Reachable s → P s

variable {A : Automaton S Act} {P : S → Prop}

theorem Reachable.step {s a t} (reach : A.Reachable s) (st : A.step s a t) : A.Reachable t := by
  obtain ⟨u, xs, init, run⟩ := reach
  exact ⟨u, xs ++ [a], init, run.snoc st⟩

/-- Induct over individual transitions. Reachability of the prestate lets the
preservation proof use any previously established invariant there. -/
theorem isInvariant_of_step (start : ∀ s, A.initial s → P s)
    (preserve : ∀ {s a t}, A.Reachable s → P s → A.step s a t → P t) : A.IsInvariant P := by
  suffices advance : ∀ {s xs t}, Execution A s xs t → A.Reachable s → P s → P t by
    exact fun _ ⟨s, _, init, run⟩ => advance run ⟨s, [], init, .nil s⟩ (start s init)
  intro s xs t run
  induction run with
  | nil => exact fun _ hs => hs
  | cons st _ ih => exact fun reach hs => ih (reach.step st) (preserve reach hs st)

/-- Every state of a finite or infinite initialized path satisfies the invariant. -/
theorem IsInvariant.stateAt (inv : A.IsInvariant P) {r : Path S Act}
    (run : r.IsExecution A) (n : Nat) : P (r.stateAt n) :=
  inv _ (run.reachable_at n)

/-- Lift a step on the original state and append its visible contribution.
The history starts empty, and the action roles are inherited from the automaton. -/
def withHistory (A : Automaton S Act) : Automaton (S × List Act) Act where
  role := A.role
  initial p := A.initial p.1 ∧ p.2 = []
  step p a q := A.step p.1 a q.1 ∧ q.2 = p.2 ++ trace A [a]
  initialized := by
    obtain ⟨s, hs⟩ := A.initialized
    exact ⟨(s, []), hs, rfl⟩
  step_labeled st := A.step_labeled st.1
  input_enabled p a input := by
    obtain ⟨t, st⟩ := A.input_enabled p.1 a input
    exact ⟨(t, p.2 ++ trace A [a]), st, rfl⟩

/-- The observer preserves enablement at every state/history pair. -/
theorem withHistory_enabled_iff (s : S) (h : List Act) (a : Act) :
    (∃ q, A.withHistory.step (s, h) a q) ↔ ∃ t, A.step s a t :=
  ⟨fun ⟨q, st⟩ => ⟨q.1, st.1⟩, fun ⟨t, st⟩ => ⟨(t, h ++ trace A [a]), st, rfl⟩⟩

/-- Projecting a finite fragment forgets the observer. Lifting it from any
initial history appends exactly the trace of that same fragment. -/
theorem execution_withHistory_iff {p q : S × List Act} {xs : List Act} :
    Execution A.withHistory p xs q ↔ Execution A p.1 xs q.1 ∧ q.2 = p.2 ++ trace A xs := by
  have trace_cons (a : Act) (as : List Act) : trace A (a :: as) = trace A [a] ++ trace A as :=
    List.filter_append (l₁ := [a]) (l₂ := as)
  constructor
  · intro run
    induction run with
    | nil => exact ⟨.nil _, (List.append_nil _).symm⟩
    | cons st _ ih =>
      exact ⟨.cons st.1 ih.1, by rw [ih.2, st.2, List.append_assoc, ← trace_cons]⟩
  · obtain ⟨s, h⟩ := p
    obtain ⟨t, k⟩ := q
    change Execution A s xs t ∧ k = h ++ trace A xs → _
    rintro ⟨run, rfl⟩
    induction run generalizing h with
    | nil => simpa [trace] using (Execution.nil (A := A.withHistory) (_, h))
    | cons st _ ih =>
      rw [trace_cons, ← List.append_assoc]
      exact .cons ⟨st, rfl⟩ (ih _)

/-- A history is reachable at some original endpoint exactly when it is a finite trace. -/
theorem exists_reachable_withHistory_iff (h : List Act) :
    (∃ s, A.withHistory.Reachable (s, h)) ↔ FiniteTrace A h := by
  constructor
  · rintro ⟨t, p, xs, ⟨init, empty⟩, run⟩
    obtain ⟨original, history⟩ := execution_withHistory_iff.mp run
    exact ⟨p.1, t, xs, init, original, by simpa [empty] using history.symm⟩
  · rintro ⟨s, t, xs, init, run, rfl⟩
    exact ⟨t, (s, []), xs, ⟨init, rfl⟩, execution_withHistory_iff.mpr ⟨run, rfl⟩⟩

/-- Any predicate on finite traces can be checked as a reachable-state invariant. -/
theorem withHistory_invariant_iff (Q : List Act → Prop) :
    A.withHistory.IsInvariant (fun p => Q p.2) ↔ ∀ h, FiniteTrace A h → Q h := by
  constructor
  · intro inv h tr
    obtain ⟨s, reach⟩ := (exists_reachable_withHistory_iff h).2 tr
    exact inv (s, h) reach
  · intro allTraces p reach
    exact allTraces p.2 ((exists_reachable_withHistory_iff p.2).1 ⟨p.1, reach⟩)

end Automaton

namespace Word

/-- At a position occupied by a prefix, both words give a retained letter the same rank. -/
private theorem count_eq_of_prefix {u w : Word α} (pre : u ≤ w) (f : α → Option β)
    {i a} (hit : u.get? i = some a) : u.count f i = w.count f i := by
  have agree j (hj : j < i) : u.get? j = w.get? j := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (u.noHoles hj (by simp [hit]))
    exact hb.trans (pre hb).symm
  suffices counts : ∀ j ≤ i, u.count f j = w.count f j from counts i le_rfl
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    rw [count_succ, count_succ, ih (Nat.le_of_succ_le hj), agree j hj]

theorem filterMap_mono (f : α → Option β) : Monotone (fun w : Word α => w.filterMap f) := by
  intro u w pre k b hit
  obtain ⟨i, rfl, image⟩ := (filterMap_get?_iff ..).1 hit
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp image
  rw [count_eq_of_prefix pre f ha]
  exact filterMap_at_count _ _ (by rw [pre ha]; exact hb)

/-- Observing a chain commutes with taking its limit. Each retained letter
and all letters before it already occur together at some stage. -/
theorem isLUB_filterMap (f : α → Option β) {c : Nat → Word α} (inc : Monotone c)
    {w : Word α} (limit : IsLUB (Set.range c) w) :
    IsLUB (Set.range fun n => (c n).filterMap f) (w.filterMap f) := by
  apply isLUB_of_get?_iff
  intro k b
  constructor
  · intro hit
    obtain ⟨i, rfl, image⟩ := (filterMap_get?_iff ..).1 hit
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp image
    obtain ⟨n, hn⟩ := (get?_iff_of_isLUB inc limit i a).1 ha
    rw [← count_eq_of_prefix (limit.1 (Set.mem_range_self n)) f hn]
    exact ⟨n, filterMap_at_count _ _ (by rw [hn]; exact hb)⟩
  · rintro ⟨n, hn⟩
    exact filterMap_mono f (limit.1 (Set.mem_range_self n)) hn

end Word

/-- Cutting the events at any boundary gives a finite trace of the same automaton. -/
theorem Path.IsExecution.finiteTrace_cut {r : Path S Act} {A : Automaton S Act}
    (run : r.IsExecution A) (n : Nat) : FiniteTrace A (trace A ((r.events.finiteCut n).map Prod.fst)) := by
  let q := Path.ofList r.start (r.events.finiteCut n)
  have agree i (hi : i < n) : q.events.get? i = r.events.get? i := by
    simp [q, Path.ofList, Word.ofList, Word.get?_finiteCut, hi]
  have legal : q.Legal A := by
    intro i a t hit
    change (r.events.finiteCut n)[i]? = some (a, t) at hit
    rw [Word.get?_finiteCut] at hit
    split at hit
    next hi =>
      rw [Path.stateAt_eq_of_prefix (r := q) (q := r) rfl i (fun j hj => agree j (hj.trans hi))]
      exact run.2 i a t hit
    next => contradiction
  exact ⟨r.start, _, _, run.1, Path.toExecution legal rfl, rfl⟩

/-- A safety property holds on all ordinary traces iff it holds on the finite
ones. Project the increasing finite execution prefixes before taking their
limit, so an infinite execution may also yield a finite observable word. -/
theorem TraceProperty.finiteTrace_iff_all_traces {P : TraceProperty Act} (safe : P.IsSafety)
    (A : Automaton S Act) :
    (∀ xs, FiniteTrace A xs → P.accepts (Word.ofList xs)) ↔ ∀ w, IsTrace A w → P.accepts w := by
  constructor
  · rintro finite _ ⟨r, run, rfl⟩
    let f (e : Act × S) := Option.guard (external A) e.1
    have obs (q : Path S Act) : q.events.filterMap f = q.observable A := by
      unfold Path.observable Path.actions Word.filter
      rw [Word.filterMap_filterMap]
      rfl
    have stage n : (Word.ofList (r.events.finiteCut n)).filterMap f =
        Word.ofList (trace A ((r.events.finiteCut n).map Prod.fst)) :=
      (obs (Path.ofList r.start _)).trans (Path.observable_of_finite _ A rfl)
    refine safe.limitClosed _ ?_ (fun n => finite _ (run.finiteTrace_cut n)) ?_
    · intro n m le
      simpa only [stage] using Word.filterMap_mono f (r.events.finiteCut_mono le)
    · simpa only [stage, obs r] using
        Word.isLUB_filterMap f r.events.finiteCut_mono r.events.isLUB_finiteCuts
  · exact fun allTraces xs tr => allTraces _ ((isTrace_ofList_iff_finiteTrace A xs).2 tr)

namespace Validity

/-! Lynch, §8.5.3, Example 8.5.2 (p. 218). This validity specification
constrains the value of each decision. Agreement among decisions and
termination are separate requirements for a consensus algorithm. -/

/-- The specification uses the input and output families. An automaton may
use the extra ambient label for an internal transition. -/
inductive Action (V : Type) where
  | init (v : V)
  | decide (v : V)
  | other

def signature (V : Type) : ExternalSignature (Action V) where
  role
    | .init _ => .input
    | .decide _ => .output
    | .other => .absent
  noInternal a := by cases a <;> intro h <;> cases h

/-- Every decision has a strictly earlier input carrying the same value. -/
def EarlierInput (w : Word (Action V)) : Prop :=
  ∀ i v, w.get? i = some (.decide v) → ∃ j < i, w.get? j = some (.init v)

/-- Validity on both finite and infinite words over the external signature. -/
def property (V : Type) : TraceProperty (Action V) where
  sig := signature V
  accepts w := w.Over (signature V).external ∧ EarlierInput w
  accepts_over := And.left

theorem accepts_nil (V : Type) : (property V).accepts (Word.ofList []) :=
  ⟨(Word.over_ofList_iff ..).2 (by simp), fun i _ hit => by simp [Word.ofList] at hit⟩

/-- A prefix containing a decision also contains its earlier witness. In a
chain limit the decision appears at a finite stage, which supplies the witness. -/
theorem property_isSafety (V : Type) : (property V).IsSafety where
  nonempty := ⟨Word.ofList [], accepts_nil V⟩
  prefixClosed := by
    rintro xs w ⟨over, valid⟩ pre
    refine ⟨Word.over_of_prefix pre over, fun i v hit => ?_⟩
    obtain ⟨j, before, input⟩ := valid i v (pre hit)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((Word.ofList xs).noHoles before (by simp [hit]))
    exact ⟨j, before, ha.trans ((pre ha).symm.trans input)⟩
  limitClosed xs inc accepted w limit := by
    constructor
    · intro i a hit
      obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit i a).1 hit
      exact (accepted n).1 i a hn
    · intro i v hit
      obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit i (.decide v)).1 hit
      obtain ⟨j, before, input⟩ := (accepted n).2 i v hn
      exact ⟨j, before, limit.1 (Set.mem_range_self n) input⟩

/-- For Example 8.5.2 the finite proof obligation is validity of the word
recorded at each reachable state of the history extension. -/
theorem finiteTrace_iff_invariant (A : Automaton S (Action V)) :
    (∀ h, FiniteTrace A h → (property V).accepts (Word.ofList h)) ↔
      A.withHistory.IsInvariant (fun p => (property V).accepts (Word.ofList p.2)) :=
  (Automaton.withHistory_invariant_iff (A := A) _).symm

/-- With matching signatures, that same state invariant characterizes
satisfaction of the validity specification on all ordinary traces. -/
theorem satisfies_iff_invariant {A : Automaton S (Action V)} (roles : (signature V).Matches A) :
    (property V).Satisfies A ↔
      A.withHistory.IsInvariant (fun p => (property V).accepts (Word.ofList p.2)) := by
  have both := (TraceProperty.finiteTrace_iff_all_traces (property_isSafety V) A).symm.trans
    (finiteTrace_iff_invariant A)
  exact ⟨fun sat => both.mp sat.2, fun inv => ⟨roles, both.mpr inv⟩⟩

/-- To prove validity for a particular automaton it suffices to preserve it
at one transition from a reachable observer state. Initialization is automatic. -/
theorem satisfies_of_step {A : Automaton S (Action V)} (roles : (signature V).Matches A)
    (preserve : ∀ {s h a t}, A.withHistory.Reachable (s, h) → (property V).accepts (Word.ofList h) →
      A.step s a t → (property V).accepts (Word.ofList (h ++ trace A [a]))) :
    (property V).Satisfies A := by
  apply (satisfies_iff_invariant roles).2
  apply Automaton.isInvariant_of_step
  · rintro ⟨s, h⟩ ⟨_, rfl⟩
    exact accepts_nil V
  · rintro ⟨s, h⟩ a ⟨t, k⟩ reach valid ⟨st, history⟩
    change k = h ++ trace A [a] at history
    subst k
    exact preserve reach valid st

end Validity
end DistributedAlgorithms.IOA

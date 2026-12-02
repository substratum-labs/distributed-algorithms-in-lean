import DistributedAlgorithms.IOA.SimulationCorrespondence

/-! Simulations of I/O automata. Lynch, *Distributed Algorithms*, §8.5.5,
Theorems 8.12 and 8.13. The step obligation allows any finite matching
fragment, including the empty fragment. -/

namespace DistributedAlgorithms.IOA

/-- Reachability by a finite initialized execution. -/
def Automaton.Reachable (A : Automaton S Act) (t : S) : Prop :=
  ∃ s as, InitialExecution A s as t

/-- A forward simulation between automata with the same inputs and outputs.
The step obligation applies to each related pair of reachable prestates. -/
structure IsSimulation (A : Automaton S Act) (B : Automaton T Act) (R : S → T → Prop) : Prop where
  inputs : ∀ a, A.role a = .input ↔ B.role a = .input
  outputs : ∀ a, A.role a = .output ↔ B.role a = .output
  start : ∀ s, A.initial s → ∃ u, B.initial u ∧ R s u
  step : ∀ {s a t u}, A.Reachable s → A.step s a t → B.Reachable u → R s u →
    ∃ as v, Execution B u as v ∧ R t v ∧ trace B as = trace A [a]

variable {A : Automaton S Act} {B : Automaton T Act} {R : S → T → Prop} {r : Path S Act}

theorem Execution.snoc {s t u : S} {xs : List Act} {a : Act}
    (p : Execution A s xs t) (last : A.step t a u) : Execution A s (xs ++ [a]) u := by
  induction p with
  | nil => exact .cons last (.nil _)
  | cons st _ ih => exact .cons st (ih last)

/-- Each finite prefix of an initialized path ends in a reachable state. -/
theorem Path.IsExecution.reachable_at (run : r.IsExecution A) (n : Nat) : A.Reachable (r.stateAt n) := by
  induction n with
  | zero => exact ⟨_, [], run.1, .nil _⟩
  | succ n ih =>
    cases he : r.events.get? n with
    | none => simpa [Path.stateAt, he] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      obtain ⟨s, xs, init, path⟩ := ih
      exact ⟨s, xs ++ [a], init, by simpa [Path.stateAt, he] using path.snoc (run.2 n a t he)⟩

namespace IsSimulation

private theorem prepend_list (xs ys : List α) :
    Word.prepend xs (Word.ofList ys) = Word.ofList (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Word.prepend, ih, List.cons_append, Word.ofList_cons]

/-- After n source positions, the accumulated target prefix is legal and its
endpoint is related to the current source state. -/
private structure Stage (B : Automaton T Act) (R : S → T → Prop) (r : Path S Act)
    (u : T) (n : Nat) where
  events : List (Act × T)
  legal : (Path.ofList u events).Legal B
  related : R (r.stateAt n) ((Path.ofList u events).stateAt events.length)

private def Extends {u : T} {n : Nat} (x : Stage B R r u n) (y : Stage B R r u (n+1)) : Prop :=
  ∃ block, y.events = x.events ++ block ∧ (r.events.get? n = none → block = []) ∧
    ∀ a t, r.events.get? n = some (a,t) → trace B (block.map Prod.fst) = trace A [a]

private theorem extend (sim : IsSimulation A B R) (run : r.IsExecution A)
    {u : T} (init : B.initial u) (n : Nat) (x : Stage B R r u n) :
    ∃ y, Extends (A := A) x y := by
  cases he : r.events.get? n with
  | none =>
    refine ⟨⟨x.events, x.legal, by simpa [Path.stateAt, he] using x.related⟩,
      [], by simp, fun _ => rfl, ?_⟩
    simp [he]
  | some e =>
    obtain ⟨a,t⟩ := e
    let p := Path.ofList u x.events
    have reach : B.Reachable (p.stateAt x.events.length) :=
      ⟨u, _, init, Path.toExecution x.legal rfl⟩
    obtain ⟨as, v, path, rel, vis⟩ :=
      sim.step (run.reachable_at n) (run.2 n a t he) reach x.related
    obtain ⟨block, labels, legal, last⟩ := path.exists_path
    let tail := Path.ofList (p.stateAt x.events.length) block
    have joined : p.join x.events tail = Path.ofList u (x.events ++ block) :=
      congrArg (Path.mk u) (prepend_list ..)
    have endState : (p.join x.events tail).stateAt (x.events ++ block).length = v := by
      rw [List.length_append, Path.join_state_add p tail rfl rfl]
      exact last
    refine ⟨⟨_, joined ▸ Path.join_legal x.legal rfl (s := tail) rfl legal, ?_⟩,
      block, rfl, by simp [he], ?_⟩
    · simpa only [← joined, endState, Path.stateAt, he] using rel
    · intro b w hb
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans hb))
      rwa [labels]

/-- Each stage embeds into the union with exactly the same states through its
endpoint. Every event of the union has an owning finite stage. -/
private theorem assemble {u : T} (init : B.initial u) (x : ∀ n, Stage B R r u n)
    (empty : (x 0).events = []) (next : ∀ n, Extends (A := A) (x n) (x (n+1))) :
    ∃ q : Path T Act, q.IsExecution B ∧ Nonempty (ExecutionCorrespondence A B R r q) := by
  let stages n := Word.ofList (x n).events
  have inc : Monotone stages := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨block, appended, _⟩ := next n
    exact (Word.ofList_le_ofList_iff ..).2 ⟨block, appended.symm⟩
  let q : Path T Act := ⟨u, Word.chainUnion stages inc⟩
  have hit (n j) (hj : j < (x n).events.length) :
      q.events.get? j = (x n).events[j]? := by
    rw [List.getElem?_eq_getElem hj]
    exact (Word.chainUnion_get?_iff stages inc _ _).2 ⟨n, List.getElem?_eq_getElem hj⟩
  have state n i (hi : i ≤ (x n).events.length) :
      q.stateAt i = (Path.ofList u (x n).events).stateAt i :=
    Path.stateAt_eq_of_prefix (r := q) (q := Path.ofList u (x n).events) rfl i
      (fun j hj => hit n j (hj.trans_le hi))
  have legal : q.Legal B := by
    intro j a t h
    obtain ⟨n, hn⟩ := (Word.chainUnion_get?_iff stages inc _ _).1 h
    change (x n).events[j]? = some (a,t) at hn
    rw [state n j (List.getElem?_eq_some_iff.mp hn).choose.le]
    exact (x n).legal j a t hn
  let index (i : r.Occurrence) : q.Occurrence :=
    ⟨(x i.val).events.length, fun j hj => by simp [hit i.val j hj, hj]⟩
  have cut n : q.events.finiteCut (x n).events.length = (x n).events := by
    apply List.ext_getElem?
    intro j
    rw [Word.get?_finiteCut]
    split
    next hj => exact hit n j hj
    next hj => simp [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
  -- Once a finite source ends, all later stages repeat its last actual boundary.
  have actual n : ∃ i : r.Occurrence, (x n).events = (x i.val).events := by
    induction n with
    | zero => exact ⟨r.first, rfl⟩
    | succ n ih =>
      cases he : r.events.get? n with
      | some e => exact ⟨r.afterEvent he, rfl⟩
      | none =>
        obtain ⟨block, appended, silent, _⟩ := next n
        simpa [appended, silent he] using ih
  refine ⟨q, ⟨init, legal⟩, ⟨⟨index, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · apply Subtype.ext
    exact congrArg List.length empty
  · intro i j hij
    exact ((Word.ofList_le_ofList_iff ..).1 (inc hij)).length_le
  · rintro ⟨j, hj⟩
    cases j with
    | zero => exact ⟨r.first, Nat.zero_le _⟩
    | succ j =>
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hj j (Nat.lt_succ_self _))
      obtain ⟨n, hn⟩ := (Word.chainUnion_get?_iff stages inc _ _).1 he
      obtain ⟨i, eq⟩ := actual n
      change (x n).events[j]? = some e at hn
      rw [eq] at hn
      exact ⟨i, (List.getElem?_eq_some_iff.mp hn).choose⟩
  · intro i
    change R _ (q.stateAt (x i.val).events.length)
    rw [state i.val _ (Nat.le_refl _)]
    exact (x i.val).related
  · intro n a t he
    obtain ⟨block, appended, _, visible⟩ := next n
    exact ⟨block, (cut (n+1)).trans (appended.trans (congrArg (· ++ block) (cut n).symm)),
      visible a t he⟩

/-- Theorem 8.13. Choose successive matching finite fragments and take the
union of their accumulated event words. A bounded union has a terminal state,
even when the source runs forever. -/
theorem execution_correspondence (sim : IsSimulation A B R) (run : r.IsExecution A) :
    ∃ q : Path T Act, q.IsExecution B ∧ Nonempty (ExecutionCorrespondence A B R r q) := by
  obtain ⟨u, init, rel⟩ := sim.start r.start run.1
  let firstStage : Stage B R r u 0 :=
    ⟨[], fun n _ _ h => by simp [Path.ofList, Word.ofList] at h, rel⟩
  let x := Nat.rec (motive := fun n => Stage B R r u n) firstStage
    (fun n prev => (extend sim run init n prev).choose)
  exact assemble init x rfl (fun n => (extend sim run init n (x n)).choose_spec)

/-- Theorem 8.12. Every ordinary implementation trace is a specification trace. -/
theorem trace_inclusion (sim : IsSimulation A B R) {w : Word Act} (hw : IsTrace A w) :
    IsTrace B w := by
  obtain ⟨r, run, rfl⟩ := hw
  obtain ⟨q, legal, ⟨c⟩⟩ := sim.execution_correspondence run
  exact ⟨q, legal, c.observable_eq_of_correspondence.symm⟩

end IsSimulation
end DistributedAlgorithms.IOA

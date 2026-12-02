import DistributedAlgorithms.IOA.FairProjection
import DistributedAlgorithms.IOA.Hide

/-! Finite joins and finite cuts of the stateful paths used in Lynch §8.3.
A finite external word can be witnessed by an infinite path. Its cut below
retains every transition through the last external event of that very path. -/
namespace DistributedAlgorithms.IOA

namespace Word

/-- Prepend a finite list, retaining its order and all occurrences. -/
def prepend : List α → Word α → Word α
  | [], w => w
  | x :: xs, w => cons x (prepend xs w)

theorem prepend_get?_lt (xs : List α) (w : Word α) {i} (hi : i < xs.length) :
    (prepend xs w).get? i = xs[i]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

theorem prepend_get?_add (xs : List α) (w : Word α) (i) :
    (prepend xs w).get? (xs.length + i) = w.get? i := by
  induction xs with
  | nil => simp [prepend]
  | cons x xs ih => simpa [prepend, Nat.succ_add, cons] using ih

theorem filterMap_prepend (xs : List α) (w : Word α) (f : α → Option β) :
    (prepend xs w).filterMap f = prepend (xs.filterMap f) (w.filterMap f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prepend, filterMap_cons, List.filterMap_cons]
    cases f x <;> simp [ih, prepend]

theorem ofList_injective : Function.Injective (ofList (α := α)) := by
  intro xs ys h
  exact List.ext_getElem? (fun i => congrArg (fun w : Word α => w.get? i) h)

/-- A boundary just past the final selected event. For the empty image choose
boundary zero, even if the entire source consists of silent events. -/
private theorem last_boundary (w : Word α) (f : α → Option β) (v : List β)
    (image : w.filterMap f = ofList v) :
    ∃ n, (∀ i < n, (w.get? i).isSome) ∧
      (∀ i ≥ n, (w.get? i).bind f = none) ∧
      (v = [] → n = 0) ∧ (n = 0 ∨ ((w.get? (n-1)).bind f).isSome) := by
  have absent {i} (hi : v.length ≤ w.count f i) : (w.get? i).bind f = none := by
    cases h : (w.get? i).bind f with
    | none => rfl
    | some b =>
      have out := filterMap_at_count w f h
      rw [image] at out
      change v[w.count f i]? = some b at out
      simp [List.getElem?_eq_none hi] at out
  by_cases empty : v = []
  · subst v
    exact ⟨0, by simp, fun i _ => absent (Nat.zero_le _), fun _ => rfl, Or.inl rfl⟩
  · have pos : 0 < v.length := List.length_pos_iff.mpr empty
    let k := v.length-1
    have hk : k < v.length := by dsimp [k]; omega
    have last : (w.filterMap f).get? k = some v[k] := by
      rw [image]; exact List.getElem?_eq_getElem hk
    obtain ⟨j, hj, selected⟩ := (filterMap_get?_iff ..).1 last
    obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp selected
    refine ⟨j+1, ?_, ?_, fun h => (empty h).elim, Or.inr (by simp [selected])⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl | lt
      · simp [ha]
      · exact w.noHoles lt (by simp [ha])
    · intro i hi
      apply absent
      have next : w.count f (j+1) = k+1 := by simp [count_succ, hj, selected]
      have mono : w.count f (j+1) ≤ w.count f i := rank_mono _ hi
      dsimp [k] at next
      omega

end Word

namespace Path

/-- Preserve the initial state and insert all the given event/poststate pairs
before the suffix. The matching-state condition appears in the join theorems. -/
def join (r : Path S Act) (xs : List (Act × S)) (s : Path S Act) : Path S Act :=
  ⟨r.start, Word.prepend xs s.events⟩

theorem stateAt_eq_of_prefix {r q : Path S Act} (start : r.start = q.start) (n)
    (events : ∀ i < n, r.events.get? i = q.events.get? i) : r.stateAt n = q.stateAt n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    simp only [stateAt, events n (by omega), ih (fun i hi => events i (by omega))]

theorem join_event_lt (r s : Path S Act) {xs : List (Act × S)} (finite : r.events = Word.ofList xs)
    {i} (hi : i < xs.length) : (r.join xs s).events.get? i = r.events.get? i := by
  rw [finite]
  exact Word.prepend_get?_lt xs s.events hi

theorem join_state_le (r s : Path S Act) {xs : List (Act × S)} (finite : r.events = Word.ofList xs)
    {n} (hn : n ≤ xs.length) : (r.join xs s).stateAt n = r.stateAt n :=
  stateAt_eq_of_prefix (r := r.join xs s) (q := r) rfl n (fun _ hi => join_event_lt r s finite (Nat.lt_of_lt_of_le hi hn))

theorem join_state_add (r s : Path S Act) {xs : List (Act × S)}
    (finite : r.events = Word.ofList xs) (boundary : s.start = r.stateAt xs.length) (i) :
    (r.join xs s).stateAt (xs.length + i) = s.stateAt i := by
  induction i with
  | zero => exact (join_state_le r s finite (Nat.le_refl _)).trans boundary.symm
  | succ i ih =>
    change (match (Word.prepend xs s.events).get? (xs.length+i) with
      | some (_,t) => t | none => (r.join xs s).stateAt (xs.length+i)) = _
    rw [Word.prepend_get?_add, ih]
    rfl

theorem join_legal {A : Automaton S Act} {r s : Path S Act} {xs : List (Act × S)}
    (run : r.Legal A) (finite : r.events = Word.ofList xs)
    (boundary : s.start = r.stateAt xs.length) (legal : s.Legal A) :
    (r.join xs s).Legal A := by
  intro n a t he
  by_cases hn : n < xs.length
  · rw [join_state_le r s finite (Nat.le_of_lt hn)]
    rw [join_event_lt r s finite hn] at he
    exact run _ _ _ he
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    rw [join_state_add r s finite boundary]
    exact legal _ _ _ ((Word.prepend_get?_add xs s.events i).symm ▸ he)

theorem join_fair {A : Automaton S Act} (P : TaskPartition A) {r s : Path S Act}
    {xs : List (Act × S)} (finite : r.events = Word.ofList xs)
    (boundary : s.start = r.stateAt xs.length) (fair : s.Fair P) : (r.join xs s).Fair P := by
  intro c
  rcases fair c with acts | disabled
  · left; intro n
    obtain ⟨i, hi, a, t, he, member⟩ := acts n
    exact ⟨xs.length + i, by omega, a, t, (Word.prepend_get?_add ..).trans he, member⟩
  · right; intro n
    obtain ⟨i, hi, off⟩ := disabled n
    exact ⟨xs.length + i, by omega, by simpa only [join_state_add r s finite boundary] using off⟩

theorem join_observable (A : Automaton S Act) (r s : Path S Act) (xs : List (Act × S)) :
    (r.join xs s).observable A = Word.prepend (trace A (xs.map Prod.fst)) (s.observable A) := by
  unfold observable actions Word.filter
  simp only [join, Word.filterMap_prepend, List.filterMap_eq_map', List.filterMap_eq_filter, trace]

/-- The finite path obtained by cutting this very execution. The event equality
includes its poststates. A nonempty cut stops with a visible event. -/
theorem finite_observable_cut {A : Automaton S Act} {r : Path S Act} (run : r.IsExecution A)
    {v : List Act} (observed : r.observable A = Word.ofList v) :
    ∃ xs : List (Act × S), (∀ i < xs.length, xs[i]? = r.events.get? i) ∧
      (ofList r.start xs).IsExecution A ∧ (ofList r.start xs).observable A = Word.ofList v ∧
      (v = [] → xs = []) ∧ (xs = [] ∨ ∃ a t, xs.getLast? = some (a,t) ∧ external A a) := by
  let f := fun e : Act × S => Option.guard (external A) e.1
  have obs (q : Path S Act) : q.observable A = q.events.filterMap f := by
    unfold observable actions Word.filter
    rw [Word.filterMap_filterMap]; rfl
  rw [obs] at observed
  obtain ⟨n, occupied, tail, zero, final⟩ := Word.last_boundary r.events f v observed
  let xs := List.ofFn (fun i : Fin n => (r.events.get? i).get (occupied i i.isLt))
  have len : xs.length = n := List.length_ofFn
  have same i (hi : i < xs.length) : xs[i]? = r.events.get? i := by
    rw [List.getElem?_eq_getElem hi]
    simp [xs]
  refine ⟨xs, same, ⟨run.1, ?_⟩, ?_, fun h => List.length_eq_zero_iff.mp (len.trans (zero h)), ?_⟩
  · intro i a t he
    change xs[i]? = some (a,t) at he
    have hi : i < xs.length := by simpa using (show xs[i]?.isSome from by simp [he])
    have state : (ofList r.start xs).stateAt i = r.stateAt i :=
      stateAt_eq_of_prefix (r := ofList r.start xs) (q := r) rfl i (fun j hj => same j (by omega))
    rw [state]
    exact run.2 i a t ((same i hi).symm.trans he)
  · rw [obs, ← observed]
    have agree i : ((Word.ofList xs).get? i).bind f = (r.events.get? i).bind f := by
      change xs[i]?.bind f = _
      by_cases hi : i < xs.length
      · rw [same i hi]
      · rw [List.getElem?_eq_none (by omega), tail i (by omega)]; rfl
    apply Word.ext
    funext k
    apply Option.ext fun b => ?_
    change ((Word.ofList xs).filterMap f).get? k = some b ↔ _
    simp only [Word.filterMap_get?_iff, Word.count, agree]
  · rcases final with h | h
    · exact Or.inl (List.length_eq_zero_iff.mp (len.trans h))
    · by_cases hzero : xs = []
      · exact Or.inl hzero
      · right
        have hi : n-1 < xs.length := by have := List.length_pos_iff.mpr hzero; omega
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨⟨a,t⟩, he, hf⟩ := Option.bind_eq_some_iff.mp hb
        refine ⟨a,t, ?_, ?_⟩
        · rw [List.getLast?_eq_getElem?, len]
          exact (same _ hi).trans he
        · cases ha : external A a <;> simp_all [f, Option.guard]

end Path

/-- Recover the intermediate states carried by an endpoint-based finite execution. -/
theorem Execution.exists_path {A : Automaton S Act} {s t : S} {as : List Act}
    (run : Execution A s as t) :
    ∃ xs : List (Act × S), xs.map Prod.fst = as ∧ (Path.ofList s xs).Legal A ∧
      (Path.ofList s xs).stateAt xs.length = t := by
  induction run with
  | nil s => exact ⟨[], rfl, fun n _ _ h => by simp [Path.ofList, Word.ofList] at h, rfl⟩
  | @cons s u t a as step _ ih =>
    obtain ⟨xs, labels, legal, last⟩ := ih
    let first := Path.ofList s [(a,u)]
    let rest := Path.ofList u xs
    have one : first.Legal A := by
      intro n b v he
      cases n with
      | zero => cases Option.some.inj he; exact step
      | succ n => simp [first, Path.ofList, Word.ofList] at he
    have join : first.join [(a,u)] rest = Path.ofList s ((a,u)::xs) :=
      congrArg (Path.mk s) (Word.ofList_cons ..).symm
    refine ⟨(a,u)::xs, by simp [labels], join ▸ Path.join_legal one rfl (s := rest) rfl legal, ?_⟩
    rw [← join]
    simpa [Nat.add_comm] using (Path.join_state_add first rest (xs := [(a,u)]) rfl rfl xs.length).trans last

theorem finiteTrace_exists_path {A : Automaton S Act} {v : List Act} (tr : FiniteTrace A v) :
    ∃ (r : Path S Act) (xs : List (Act × S)), r.IsExecution A ∧ r.events = Word.ofList xs ∧
      r.observable A = Word.ofList v := by
  obtain ⟨s,t,as,init,run,rfl⟩ := tr
  obtain ⟨xs, rfl, legal, _⟩ := run.exists_path
  exact ⟨Path.ofList s xs, xs, ⟨init, legal⟩, rfl, Path.observable_of_finite _ A rfl⟩

/-- The two finite-trace presentations agree, including infinite silent tails. -/
theorem isTrace_ofList_iff_finiteTrace (A : Automaton S Act) (v : List Act) :
    IsTrace A (Word.ofList v) ↔ FiniteTrace A v := by
  constructor
  · rintro ⟨r, run, obs⟩
    obtain ⟨xs, _, cut, image, _⟩ := Path.finite_observable_cut run obs
    have labels := Path.observable_of_finite (Path.ofList r.start xs) A rfl
    exact ⟨_, _, _, cut.1, Path.toExecution cut.2 rfl, Word.ofList_injective (labels.symm.trans image)⟩
  · intro tr
    obtain ⟨r, _, run, _, obs⟩ := finiteTrace_exists_path tr
    exact ⟨r, run, obs⟩

end DistributedAlgorithms.IOA

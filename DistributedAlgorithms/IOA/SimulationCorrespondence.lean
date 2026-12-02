import DistributedAlgorithms.IOA.TracePropertyPrefix
import DistributedAlgorithms.IOA.FairExtensionPrefix

/-! State occurrences and execution correspondence for Lynch, *Distributed
Algorithms*, §8.5.5. A boundary counts all preceding events, including internal
events. Distinct boundaries can carry the same state. -/

namespace DistributedAlgorithms.IOA

namespace Path

/-- Actual state positions, including the initial state and the endpoint of a
finite path. Each preceding position must contain an event. -/
abbrev Occurrence (r : Path S Act) := {n : Nat // ∀ i < n, (r.events.get? i).isSome}

def first (r : Path S Act) : r.Occurrence := ⟨0, by simp⟩

/-- The occurrence just after a particular event of the path. -/
def afterEvent (r : Path S Act) {n e} (hit : r.events.get? n = some e) : r.Occurrence :=
  ⟨n+1, fun i hi => by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · simp [hit]
    · exact r.events.noHoles lt (by simp [hit])⟩

/-- The occurrence immediately before that same event. -/
def beforeEvent (r : Path S Act) {n e} (hit : r.events.get? n = some e) : r.Occurrence :=
  ⟨n, fun i hi => r.events.noHoles hi (by simp [hit])⟩

end Path

/-- A witness relates the states at the indicated boundaries. Its segment law
splits the actual target event prefix (with poststates) at the previous boundary. -/
structure ExecutionCorrespondence (A : Automaton S Act) (B : Automaton T Act)
    (R : S → T → Prop) (r : Path S Act) (q : Path T Act) where
  index : r.Occurrence → q.Occurrence
  zero : index r.first = q.first
  nondecreasing : ∀ i j, i.val ≤ j.val → (index i).val ≤ (index j).val
  cofinal : ∀ j : q.Occurrence, ∃ i, j.val ≤ (index i).val
  related : ∀ i, R (r.stateAt i.val) (q.stateAt (index i).val)
  segment : ∀ {n a t} (hit : r.events.get? n = some (a,t)),
    ∃ block : List (Act × T),
      q.events.finiteCut (index (r.afterEvent hit)).val =
        q.events.finiteCut (index (r.beforeEvent hit)).val ++ block ∧
      trace B (block.map Prod.fst) = trace A [a]

namespace ExecutionCorrespondence

variable {A : Automaton S Act} {B : Automaton T Act} {R : S → T → Prop}
variable {r : Path S Act} {q : Path T Act}

/-- Bounded matching boundaries characterize exactly the finite targets. -/
theorem finite_target_iff (c : ExecutionCorrespondence A B R r q) :
    (∃ xs, q.events = Word.ofList xs) ↔ ∃ K, ∀ i, (c.index i).val ≤ K := by
  constructor
  · rintro ⟨xs, finite⟩
    refine ⟨xs.length, fun i => ?_⟩
    by_contra! lt
    have present := (c.index i).property xs.length lt
    simp [finite, Word.ofList] at present
  · rintro ⟨K, bound⟩
    rcases q.events.eq_ofList_or_ofStream with finite | ⟨f, stream⟩
    · exact finite
    · have hit : q.events.get? K = some (f K) := by rw [stream]; rfl
      obtain ⟨i, hi⟩ := c.cofinal (q.afterEvent hit)
      exact False.elim ((Nat.not_succ_le_self K) (hi.trans (bound i)))

/-- The last actual source boundary also maps to the last target boundary.
In particular, matching a finite execution produces a finite execution. -/
theorem finite_target_of_finite_source (c : ExecutionCorrespondence A B R r q)
    {xs} (finite : r.events = Word.ofList xs) :
    ∃ ys, q.events = Word.ofList ys ∧
      ∃ last : r.Occurrence, last.val = xs.length ∧ (c.index last).val = ys.length := by
  let last : r.Occurrence := ⟨xs.length, by simp [finite, Word.ofList]⟩
  have bound i : (c.index i).val ≤ (c.index last).val := by
    apply c.nondecreasing
    by_contra! lt
    have present := i.property last.val lt
    simp [last, finite, Word.ofList] at present
  obtain ⟨ys, eq⟩ := c.finite_target_iff.mpr ⟨_, bound⟩
  refine ⟨ys, eq, last, rfl, le_antisymm ?_ ?_⟩
  · by_contra! lt
    have present := (c.index last).property ys.length lt
    simp [eq, Word.ofList] at present
  · let stop : q.Occurrence := ⟨ys.length, by simp [eq, Word.ofList]⟩
    obtain ⟨i, hi⟩ := c.cofinal stop
    exact hi.trans (bound i)

/-- Unbounded concatenation supplies an event at every target index. -/
theorem infinite_target_iff (c : ExecutionCorrespondence A B R r q) :
    (∃ f, q.events = Word.ofStream f) ↔ ∀ k : Nat, ∃ i, k ≤ (c.index i).val := by
  constructor
  · rintro ⟨f, stream⟩ k
    exact c.cofinal ⟨k, by simp [stream, Word.ofStream]⟩
  · intro unbounded
    rcases q.events.eq_ofList_or_ofStream with finite | infinite
    · obtain ⟨K, bound⟩ := c.finite_target_iff.mp finite
      obtain ⟨i, hi⟩ := unbounded (K+1)
      exact False.elim ((Nat.not_succ_le_self K) (hi.trans (bound i)))
    · exact infinite

private theorem cut_succ (w : Word α) (n : Nat) :
    w.finiteCut (n+1) = w.finiteCut n ++ (w.get? n).toList := by
  induction n generalizing w with
  | zero => cases h : w.get? 0 <;> simp [Word.finiteCut, h]
  | succ n ih =>
    cases h : w.get? 0 with
    | none => simp [Word.finiteCut, h, w.none_of_le h (Nat.zero_le (n+1))]
    | some a =>
      conv_lhs => rw [Word.finiteCut, h]
      conv_rhs => rw [Word.finiteCut, h]
      exact congrArg (List.cons a) (ih _)

/-- Accumulating the segment equations gives equality after each source prefix. -/
theorem trace_prefix (c : ExecutionCorrespondence A B R r q) (i : r.Occurrence) :
    trace B ((q.events.finiteCut (c.index i).val).map Prod.fst) =
      trace A ((r.events.finiteCut i.val).map Prod.fst) := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero =>
    change trace B ((q.events.finiteCut (c.index r.first).val).map Prod.fst) = []
    rw [c.zero]
    rfl
  | succ n ih =>
    obtain ⟨⟨a,t⟩, hit⟩ := Option.isSome_iff_exists.mp (hn n (Nat.lt_succ_self _))
    obtain ⟨block, split, visible⟩ := c.segment hit
    change trace B ((q.events.finiteCut (c.index (r.afterEvent hit)).val).map Prod.fst) =
      trace A ((r.events.finiteCut (n+1)).map Prod.fst)
    rw [split, cut_succ, hit]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
      trace, List.filter_append] at *
    rw [visible]
    exact congrArg (· ++ _) (ih (r.beforeEvent hit).property)

private def letter (A : Automaton S Act) (e : Act × S) : Option Act :=
  Option.guard (external A) e.1

private theorem observable_eq (r : Path S Act) (A : Automaton S Act) :
    r.observable A = r.events.filterMap (letter A) := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  rfl

/-- A visible occurrence in a finite prefix has the same rank in the complete
word. The cutoff only limits the location of its preimage. -/
private theorem prefix_hit (r : Path S Act) (A : Automaton S Act) (n k : Nat) (b : Act) :
    (trace A ((r.events.finiteCut n).map Prod.fst))[k]? = some b ↔
      ∃ j < n, r.events.count (letter A) j = k ∧ (r.events.get? j).bind (letter A) = some b := by
  let w := Word.ofList (r.events.finiteCut n)
  have same j (hj : j < n) : w.get? j = r.events.get? j := by
    simp [w, Word.ofList, Word.get?_finiteCut, hj]
  have count j (hj : j ≤ n) : w.count (letter A) j = r.events.count (letter A) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Word.count_succ, Word.count_succ, same j (by omega), ih (by omega)]
  have obs := Path.observable_of_finite (Path.ofList r.start (r.events.finiteCut n)) A rfl
  rw [observable_eq] at obs
  change (Word.ofList _).get? k = some b ↔ _
  rw [← obs, Word.filterMap_get?_iff]
  constructor
  · rintro ⟨j, rank, hit⟩
    change (w.get? j).bind (letter A) = some b at hit
    by_cases hj : j < n
    · exact ⟨j, hj, (count j hj.le).symm.trans rank, (same j hj) ▸ hit⟩
    · simp [w, Word.ofList, Word.get?_finiteCut, hj] at hit
  · rintro ⟨j, hj, rank, hit⟩
    exact ⟨j, (count j hj.le).trans rank, (same j hj).symm ▸ hit⟩

private theorem observable_hit_iff (r : Path S Act) (A : Automaton S Act)
    {I : Type} (boundary : I → r.Occurrence)
    (covers : ∀ j : r.Occurrence, ∃ i, j.val ≤ (boundary i).val) (k b) :
    (r.observable A).get? k = some b ↔
      ∃ i, (trace A ((r.events.finiteCut (boundary i).val).map Prod.fst))[k]? = some b := by
  rw [observable_eq, Word.filterMap_get?_iff]
  constructor
  · rintro ⟨j, rank, hit⟩
    obtain ⟨e, he, _⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨i, hi⟩ := covers (r.afterEvent he)
    exact ⟨i, (prefix_hit ..).2 ⟨j, hi, rank, hit⟩⟩
  · rintro ⟨i, h⟩
    obtain ⟨j, _, rank, hit⟩ := (prefix_hit ..).1 h
    exact ⟨j, rank, hit⟩

/-- Cofinality ensures every event of either observable word is already
accounted for at a corresponding pair of finite boundaries. -/
theorem observable_eq_of_correspondence (c : ExecutionCorrespondence A B R r q) :
    r.observable A = q.observable B := by
  apply Word.ext
  funext k
  apply Option.ext fun b => ?_
  rw [observable_hit_iff r A id (fun j => ⟨j, Nat.le_refl _⟩),
    observable_hit_iff q B c.index c.cofinal]
  simp only [c.trace_prefix, id_eq]

end ExecutionCorrespondence
end DistributedAlgorithms.IOA

import DistributedAlgorithms.IOA.TraceProperty
import DistributedAlgorithms.IOA.FairExtensionPrefix

/-! Preservation of a safety trace property (Lynch, *Distributed Algorithms*,
§8.5.4, Theorem 8.11 and Exercise 8.15, pp. 222–224). -/
namespace DistributedAlgorithms.IOA

/-- A closed automaton has no inputs. It can still have internal actions. -/
def Automaton.IsClosed (A : Automaton S Act) : Prop := ∀ a, A.role a ≠ .input

namespace TraceProperty

/-- Property actions exclude automaton internals, and property inputs exclude
automaton outputs. Preservation tests each possible next output against a finite
ambient history. The history may contain actions absent from either signature
and must exclude the automaton's internal actions. -/
structure Preserves (P : TraceProperty Act) (A : Automaton S Act) : Prop where
  excludesInternal : ∀ a, P.sig.external a = true → A.role a ≠ .internal
  excludesOutput : ∀ a, P.sig.role a = .input → A.role a ≠ .output
  nextOutput : ∀ (history : List Act) (a : Act),
    (∀ b ∈ history, A.role b ≠ .internal) → A.role a = .output →
    P.accepts ((Word.ofList history).filter P.sig.external) →
    IsTrace A ((Word.ofList (history ++ [a])).filter (signature A)) →
    P.accepts ((Word.ofList (history ++ [a])).filter P.sig.external)

variable {ι Act : Type} {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}
variable {P : TraceProperty Act}

private theorem familyRole_owner {a : Act} {role : Role}
    (controlled : role = .output ∨ role = .internal) (owns : familyRole A a = role) :
    ∃ i, (A i).role a = role := by
  classical
  unfold familyRole at owns
  split at owns
  next h => exact owns ▸ h
  split at owns
  next h => exact owns ▸ h
  rcases controlled with rfl | rfl <;> split at owns <;> contradiction

/-- Theorem 8.11, part 1. The owner can apply its own test to the same
ambient history. Theorem 8.1 supplies the required ordinary component trace. -/
theorem preserves_familyProduct (h : FamilyCompatible A) (pres : ∀ i, P.Preserves (A i)) :
    P.Preserves (familyProduct A h) where
  excludesInternal a visible hidden := by
    obtain ⟨i, hi⟩ := familyRole_owner (Or.inr rfl) hidden
    exact (pres i).excludesInternal a visible hi
  excludesOutput a input output := by
    obtain ⟨i, hi⟩ := familyRole_owner (Or.inl rfl) output
    exact (pres i).excludesOutput a input hi
  nextOutput history a clear output accepted tr := by
    obtain ⟨i, hi⟩ := familyRole_owner (Or.inl rfl) output
    refine (pres i).nextOutput history a ?_ hi accepted ?_
    · intro b hb hidden
      apply clear b hb
      change familyRole A b = .internal
      simpa only [hidden] using familyRole_of_participant A h i b
    · have projected := family_trace_projection h tr i
      rw [Word.filter_filter] at projected
      have absorb (b : Act) :
          (signature (familyProduct A h) b && signature (A i) b) = signature (A i) b := by
        by_cases absent : familyRole A b = .absent
        · simp [signature, (familyRole_absent_iff A b).1 absent i]
        · simp [signature, familyProduct, absent]
      simpa only [absorb] using projected

/-- Increasing an execution cut appends its next event, if one exists. -/
private theorem finiteCut_succ (w : Word α) (n : Nat) :
    w.finiteCut (n+1) = w.finiteCut n ++ (w.get? n).toList := by
  induction n generalizing w with
  | zero => cases he : w.get? 0 <;> simp [Word.finiteCut, he]
  | succ n ih =>
    cases he : w.get? 0 with
    | none => simp [Word.finiteCut, he, w.none_of_le he (Nat.zero_le (n+1))]
    | some a =>
      conv_lhs => rw [Word.finiteCut, he]
      conv_rhs => rw [Word.finiteCut, he]
      exact congrArg (List.cons a) (ih _)

/-- Filtering a finite cut uses exactly the source positions before its boundary,
with the same ranks they have in the whole word. -/
private theorem filterMap_cut_occurs (w : Word α) (f : α → Option β) (n k : Nat) (b : β) :
    (Word.ofList ((w.finiteCut n).filterMap f)).get? k = some b ↔
      ∃ j < n, w.count f j = k ∧ (w.get? j).bind f = some b := by
  let cut := Word.ofList (w.finiteCut n)
  have same j (hj : j < n) : cut.get? j = w.get? j := by
    simp [cut, Word.ofList, Word.get?_finiteCut, hj]
  have count j (hj : j ≤ n) : cut.count f j = w.count f j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Word.count_succ, Word.count_succ, ih (by omega), same j (by omega)]
  rw [← Word.filterMap_ofList, Word.filterMap_get?_iff]
  change (∃ j, cut.count f j = k ∧ (cut.get? j).bind f = some b) ↔ _
  constructor
  · rintro ⟨j, rank, hit⟩
    by_cases hj : j < n
    · exact ⟨j, hj, (count j hj.le).symm.trans rank, (same j hj) ▸ hit⟩
    · simp [cut, Word.ofList, Word.get?_finiteCut, hj] at hit
  · rintro ⟨j, hj, rank, hit⟩
    exact ⟨j, (count j hj.le).trans rank, (same j hj).symm ▸ hit⟩

/-- The projected cuts increase to the projected word, even if only finitely
many events are retained. A retained event at position j appears by cut j+1. -/
private theorem accepts_filterMap_of_cuts (safe : P.IsSafety) (w : Word α) (f : α → Option Act)
    (accepted : ∀ n, P.accepts (Word.ofList ((w.finiteCut n).filterMap f))) :
    P.accepts (w.filterMap f) := by
  refine safe.limitClosed _ ?_ accepted ?_
  · intro n m le k b hit
    obtain ⟨j, hj, rank, selected⟩ := (filterMap_cut_occurs w f n k b).1 hit
    exact (filterMap_cut_occurs w f m k b).2 ⟨j, hj.trans_le le, rank, selected⟩
  · apply Word.isLUB_of_get?_iff
    intro k b
    rw [Word.filterMap_get?_iff]
    constructor
    · rintro ⟨j, rank, selected⟩
      exact ⟨j+1, (filterMap_cut_occurs w f _ k b).2 ⟨j, Nat.lt_succ_self _, rank, selected⟩⟩
    · rintro ⟨n, hit⟩
      obtain ⟨j, _, rank, selected⟩ := (filterMap_cut_occurs w f n k b).1 hit
      exact ⟨j, rank, selected⟩

/-- Cutting the event word also gives a legal initialized path. -/
private theorem isTrace_cut {B : Automaton T Act} {r : Path T Act} (run : r.IsExecution B)
    (n : Nat) : IsTrace B (Word.ofList (trace B ((r.events.finiteCut n).map Prod.fst))) := by
  let q := Path.ofList r.start (r.events.finiteCut n)
  refine ⟨q, ⟨run.1, ?_⟩, q.observable_of_finite B rfl⟩
  intro i a t hit
  change (r.events.finiteCut n)[i]? = some (a,t) at hit
  rw [Word.get?_finiteCut] at hit
  split at hit
  next hi =>
    have state : q.stateAt i = r.stateAt i := by
      apply Path.stateAt_eq_of_prefix (r := q) (q := r) rfl i
      intro j hj
      simp [q, Path.ofList, Word.ofList, Word.get?_finiteCut, hj.trans hi]
    rw [state]
    exact run.2 i a t hit
  next => contradiction

/-- Every finite observable history of this closed execution passes the test.
A silent step leaves the history fixed. Each visible step is an output. -/
private theorem accepts_cut {B : Automaton T Act} (safe : P.IsSafety) (pres : P.Preserves B)
    (closed : B.IsClosed) {r : Path T Act} (run : r.IsExecution B) (n : Nat) :
    P.accepts ((Word.ofList (trace B ((r.events.finiteCut n).map Prod.fst))).filter
      P.sig.external) := by
  let history (k : Nat) := trace B ((r.events.finiteCut k).map Prod.fst)
  have output {a} (visible : external B a = true) : B.role a = .output := by
    simpa [external, closed a] using visible
  have member {k b} (hb : b ∈ history k) : B.role b = .output :=
    output (List.mem_filter.mp hb).2
  have extend k : history (k+1) = history k ++
      ((r.events.get? k).toList.map Prod.fst).filter (external B) := by
    simp only [history, trace, finiteCut_succ, List.map_append, List.filter_append]
  change P.accepts ((Word.ofList (history n)).filter P.sig.external)
  induction n with
  | zero =>
    obtain ⟨w, hw⟩ := safe.nonempty
    rw [Word.filter_ofList]
    apply safe.prefixClosed hw
    intro i a hit
    change ([] : List Act)[i]? = some a at hit
    simp at hit
  | succ n ih =>
    cases he : r.events.get? n with
    | none => simpa [extend n, he] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      by_cases visible : external B a = true
      · have next : history (n+1) = history n ++ [a] := by simp [extend n, he, visible]
        rw [next]
        refine pres.nextOutput _ _ (fun b hb => by simp [member hb]) (output visible) ih ?_
        rw [← next, Word.filter_ofList, List.filter_eq_self.mpr
          (fun b hb => by simp [signature, member hb])]
        exact isTrace_cut run (n+1)
      · simpa [extend n, he, visible] using ih

/-- Theorem 8.11, part 2. Every ordinary trace of a closed preserving automaton
projects to a member of the safety language. The limit of its projected finite
cuts may itself be finite. -/
theorem accepts_filter_of_preserves {B : Automaton T Act} (safe : P.IsSafety)
    (pres : P.Preserves B) (closed : B.IsClosed)
    (contained : ∀ a, P.sig.external a = true → external B a = true)
    {w : Word Act} (tr : IsTrace B w) : P.accepts (w.filter P.sig.external) := by
  obtain ⟨r, run, rfl⟩ := tr
  let f := fun e : Act × T => Option.guard P.sig.external e.1
  have project (q : Path T Act) : (q.observable B).filter P.sig.external = q.events.filterMap f := by
    have both : (fun a => external B a && P.sig.external a) = P.sig.external := by
      funext a
      cases hp : P.sig.external a with
      | false => simp
      | true => simp [contained a hp]
    rw [Path.observable, Word.filter_filter, both, Path.actions, Word.filter, Word.filterMap_filterMap]
    rfl
  rw [project]
  apply accepts_filterMap_of_cuts safe
  intro n
  let q := Path.ofList r.start (r.events.finiteCut n)
  rw [← Word.filterMap_ofList]
  change P.accepts (q.events.filterMap f)
  rw [← project q, q.observable_of_finite B rfl]
  exact accepts_cut safe pres closed run n

/-- Theorem 8.11, part 3. Equality of the two action alphabets makes projection
the identity on traces. The equality concerns visibility alone. -/
theorem accepts_of_preserves {B : Automaton T Act} (safe : P.IsSafety)
    (pres : P.Preserves B) (closed : B.IsClosed) (alphabet : P.sig.external = external B)
    {w : Word Act} (tr : IsTrace B w) : P.accepts w := by
  obtain ⟨r, run, rfl⟩ := tr
  have projected := accepts_filter_of_preserves safe pres closed (fun _ => alphabet ▸ id)
    (w := r.observable B) ⟨r, run, rfl⟩
  simpa only [alphabet, Path.observable, Word.filter_filter, Bool.and_self] using projected

/-- The three clauses of Theorem 8.11 applied to one compatible product. -/
theorem family_safety_preservation (h : FamilyCompatible A) (safe : P.IsSafety)
    (pres : ∀ i, P.Preserves (A i)) :
    let B := familyProduct A h
    P.Preserves B ∧ (B.IsClosed → ∀ ⦃w⦄, IsTrace B w →
      ((∀ a, P.sig.external a = true → external B a = true) → P.accepts (w.filter P.sig.external)) ∧
      (P.sig.external = external B → P.accepts w)) := by
  have productPreserves := preserves_familyProduct h pres
  exact ⟨productPreserves, fun closed _ tr =>
    ⟨fun sub => accepts_filter_of_preserves safe productPreserves closed sub tr,
     fun eq => accepts_of_preserves safe productPreserves closed eq tr⟩⟩

end TraceProperty
end DistributedAlgorithms.IOA

import DistributedAlgorithms.IOA.FairProjection
import DistributedAlgorithms.IOA.PastingSchedule

/-! The suffix construction for Lynch, *Distributed Algorithms*, §8.3, p. 215,
Theorem 8.7 (3). Even clock slots read successive input positions. Odd slots
visit task indices, including disabled tasks. Only actual transitions are packed. -/
namespace DistributedAlgorithms.IOA

def inputRole (A : Automaton S Act) (a : Act) : Bool := A.role a == .input

abbrev InputWord (A : Automaton S Act) (w : Word Act) := w.Over (inputRole A)

noncomputable def Path.inputs (r : Path S Act) (A : Automaton S Act) : Word Act :=
  r.actions.filter (inputRole A)

namespace FairExtension

private theorem visits (ι : Type) [Countable ι] :
    ∃ visit : Nat → Option ι, ∀ c, UnboundedlyOften (fun j => visit j = some c) := by
  obtain ⟨f, onto⟩ := exists_surjective_nat (Option ι)
  refine ⟨fun j => f j.unpair.1, fun c n => ?_⟩
  obtain ⟨i, hi⟩ := onto (some c)
  exact ⟨Nat.pair i n, Nat.right_le_pair .., by simpa using hi⟩

variable {A : Automaton S Act} (P : TaskPartition A) (w : Word Act)
  (visit : Nat → Option P.Task)

/-- The clock indexes input *occurrences*, even when adjacent labels agree. -/
private def eligible (t : Nat) (a : Act) : Prop :=
  if t % 2 = 0 then w.get? (t / 2) = some a
  else ∃ c, visit (t / 2) = some c ∧ P.member c a

private def Available (t : Nat) (s : S) (e : Act × S) : Prop :=
  eligible P w visit t e.1 ∧ A.step s e.1 e.2

private noncomputable def chooseStep (t : Nat) (s : S) : Option (Act × S) := by
  classical
  exact if h : ∃ e, Available P w visit t s e then some h.choose else none

private theorem choice_sound {t s e} (h : chooseStep P w visit t s = some e) :
    Available P w visit t s e := by
  classical
  unfold chooseStep at h
  split at h
  next ex => cases h; exact ex.choose_spec
  next => contradiction

private theorem choice_present {t s} (h : ∃ e, Available P w visit t s e) :
    (chooseStep P w visit t s).isSome := by
  classical
  simp [chooseStep, h]

variable (start : S)

private noncomputable def state : Nat → S
  | 0 => start
  | t+1 =>
    let s := state t
    match chooseStep P w visit t s with
    | none => s
    | some e => e.2

private noncomputable abbrev slot (t : Nat) :=
  chooseStep P w visit t (state P w visit start t)

private noncomputable abbrev tally := Word.rank (fun t => (slot P w visit start t).isSome)

private noncomputable def suffix : Path S Act :=
  ⟨start, Word.pack (slot P w visit start)⟩

private theorem state_at_rank (t : Nat) :
    (suffix P w visit start).stateAt (tally P w visit start t) = state P w visit start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (suffix P w visit start).stateAt (tally P w visit start t +
      if (slot P w visit start t).isSome then 1 else 0) =
      (match slot P w visit start t with | none => state P w visit start t | some e => e.2)
    cases he : slot P w visit start t with
    | none => simpa [he] using ih
    | some e =>
      have packed := (Word.pack_get?_iff _ _ e).2 ⟨t, rfl, he⟩
      obtain ⟨a,u⟩ := e
      simp [Path.stateAt, suffix, packed]

private theorem suffix_legal : (suffix P w visit start).Legal A := by
  intro n a u he
  obtain ⟨t, rfl, ht⟩ := (Word.pack_get?_iff ..).1 he
  rw [state_at_rank]
  exact (choice_sound P w visit ht).2

private noncomputable abbrev inputAt (t : Nat) :=
  (slot P w visit start t).bind (fun e => Option.guard (inputRole A) e.1)

private theorem even_input (hw : InputWord A w) (j : Nat) :
    inputAt P w visit start (2*j) = w.get? j := by
  cases hj : w.get? j with
  | none =>
    cases he : slot P w visit start (2*j) with
    | none => simp [inputAt, he]
    | some e =>
      have := (choice_sound P w visit he).1
      simp [eligible, hj] at this
  | some a =>
    have role : A.role a = .input := by simpa [inputRole] using hw j a hj
    obtain ⟨u, step⟩ := A.input_enabled (state P w visit start (2*j)) a role
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
      (choice_present P w visit (t := 2*j) ⟨(a,u), by simpa [eligible] using hj, step⟩)
    change slot P w visit start (2*j) = some e at he
    have ha : a = e.1 := by simpa [eligible, hj] using (choice_sound P w visit he).1
    simp [inputAt, he, ← ha, Option.guard, inputRole, role]

private theorem odd_input (j : Nat) : inputAt P w visit start (2*j+1) = none := by
  cases he : slot P w visit start (2*j+1) with
  | none => simp [inputAt, he]
  | some e =>
    obtain ⟨c, _, hc⟩ : ∃ c, visit j = some c ∧ P.member c e.1 := by
      simpa [eligible, show (2*j+1)/2 = j by omega, Nat.add_mod] using (choice_sound P w visit he).1
    rcases P.controlled hc with ho | hi <;> simp [inputAt, Option.guard, inputRole, *]

private theorem suffix_inputs (hw : InputWord A w) : (suffix P w visit start).inputs A = w := by
  unfold Path.inputs Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  change (Word.pack _).filterMap _ = _
  rw [Word.pack_filterMap]
  let read := inputAt P w visit start
  change Word.pack read = w
  have even j : read (2*j) = w.get? j := even_input P w visit start hw j
  have odd j : read (2*j+1) = none := odd_input P w visit start j
  let count := Word.rank (fun t => (read t).isSome)
  have index j (hj : (w.get? j).isSome) : count (2*j) = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have prev := w.noHoles (Nat.lt_succ_self j) hj
      rw [show 2*(j+1) = (2*j+1)+1 by omega]
      change count (2*j) + (if (read (2*j)).isSome then 1 else 0) +
        (if (read (2*j+1)).isSome then 1 else 0) = j+1
      simp [odd, even, prev, ih prev]
  apply Word.pack_eq
  · intro t a ha
    let j := t/2
    rcases (show t = 2*j ∨ t = 2*j+1 by dsimp [j]; omega) with h | h
    · rw [h, even] at ha
      rw [h, show Word.rank _ (2*j) = j from index j (by simp [ha])]
      exact ha
    · simp [h, odd] at ha
  · intro j a ha
    refine ⟨2*j+1, ?_⟩
    change j < count (2*j) + (if (read (2*j)).isSome then 1 else 0)
    simp [index j (by simp [ha]), even, ha]

private theorem service {c j} (who : visit j = some c)
    (on : P.Enabled c (state P w visit start (2*j+1))) :
    ∃ e, slot P w visit start (2*j+1) = some e ∧ P.member c e.1 := by
  obtain ⟨a,u,member,step⟩ := on
  have allowed : eligible P w visit (2*j+1) a := by
    simp [eligible, show (2*j+1)/2 = j by omega, Nat.add_mod, who, member]
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
    (choice_present P w visit ⟨(a,u), allowed, step⟩)
  exact ⟨e, he, by simpa [eligible, show (2*j+1)/2 = j by omega, Nat.add_mod, who] using (choice_sound P w visit he).1⟩

private theorem suffix_fair (recur : ∀ c, UnboundedlyOften (fun j => visit j = some c)) :
    (suffix P w visit start).Fair P := by
  classical
  let count := tally P w visit start
  let r := suffix P w visit start
  have mono : Monotone count := fun _ _ h => Word.rank_mono _ h
  have inc {t e} (he : slot P w visit start t = some e) : count (t+1) = count t + 1 := by
    change count t + (if (slot P w visit start t).isSome then 1 else 0) = _
    simp [he]
  by_cases bounded : ∃ b, ∀ t, count t ≤ b
  · obtain ⟨b, hb⟩ := bounded
    let reached := fun k => ∃ t, count t = k
    obtain ⟨T, hT⟩ := Nat.findGreatest_spec (P := reached) (hb 0) ⟨0, rfl⟩
    have largest t : count t ≤ count T := hT ▸ Nat.le_findGreatest (P := reached) (hb t) ⟨t, rfl⟩
    have stable {t} (ht : T ≤ t) := Nat.le_antisymm (largest t) (mono ht)
    have quiet t (ht : T ≤ t) : slot P w visit start t = none := by
      cases he : slot P w visit start t with
      | none => rfl
      | some e =>
        have := inc he
        have := largest (t+1)
        have := stable ht
        omega
    obtain ⟨xs, len, finite⟩ := Word.filterMap_finite_of_tail
      (Word.ofStream id) (slot P w visit start) T quiet
    apply (Path.fair_iff_of_finite _ P finite).2
    intro c on
    obtain ⟨j, hj, who⟩ := recur c T
    have late : T ≤ 2*j+1 := by omega
    have eq : xs.length = count (2*j+1) := len.trans (stable late).symm
    rw [eq, state_at_rank] at on
    obtain ⟨e, he, _⟩ := service P w visit start who on
    rw [quiet _ late] at he
    contradiction
  · intro c
    by_cases off : UnboundedlyOften (fun n => ¬ P.Enabled c (r.stateAt n))
    · exact Or.inr off
    · unfold UnboundedlyOften at off
      push Not at off
      obtain ⟨K, enabled⟩ := off
      left
      intro n
      have reaches : ∃ t, max K n ≤ count t := by
        by_contra! below
        exact bounded ⟨max K n, fun t => Nat.le_of_lt (below t)⟩
      obtain ⟨t, ht⟩ := reaches
      obtain ⟨j, hj, who⟩ := recur c t
      have late : max K n ≤ count (2*j+1) := ht.trans (mono (by omega))
      have on := enabled _ ((Nat.le_max_left ..).trans late)
      rw [show r.stateAt (count (2*j+1)) = _ from state_at_rank P w visit start _] at on
      obtain ⟨⟨a,u⟩, he, member⟩ := service P w visit start who on
      exact ⟨_, (Nat.le_max_right ..).trans late, a,u, (Word.pack_get?_iff ..).2 ⟨_, rfl, he⟩, member⟩

/-- A fragment may start at any join state. Only its tasks need be countable. -/
theorem exists_suffix (start : S) (hw : InputWord A w) :
    ∃ s : Path S Act, s.start = start ∧ s.Legal A ∧ s.Fair P ∧ s.inputs A = w := by
  obtain ⟨visit, recur⟩ := visits P.Task
  exact ⟨suffix P w visit start, rfl, suffix_legal P w visit start, suffix_fair P w visit start recur,
    suffix_inputs P w visit start hw⟩

end FairExtension
end DistributedAlgorithms.IOA

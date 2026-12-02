import DistributedAlgorithms.IOA.PastingSchedule
import DistributedAlgorithms.IOA.Projection

/-! Execution and trace pasting for an at-most-countable compatible family.
Lynch, *Distributed Algorithms*, §8.2.1, Theorems 8.2 and 8.3 (p. 211). -/

namespace DistributedAlgorithms.IOA

namespace Path

theorem actions_get? (r : Path S Act) (n : Nat) :
    r.actions.get? n = (r.events.get? n).map Prod.fst :=
  Word.get?_filterMap_some ..

theorem actions_over_signature {A : Automaton S Act} {r : Path S Act} (legal : r.Legal A) :
    r.actions.Over (signature A) := by
  intro n a ha
  rw [actions_get?] at ha
  obtain ⟨⟨b,t⟩, he, rfl⟩ := Option.map_eq_some_iff.mp ha
  simpa [signature] using A.step_labeled (legal n b t he)

end Path

namespace Pasting

variable {ι Act : Type} {S : ι → Type}
variable (A : (i : ι) → Automaton (S i) Act) (r : (i : ι) → Path (S i) Act)
variable (u : Word Act)

private abbrev position (i : ι) := u.count (Option.guard (signature (A i)))

private def boundary (n : Nat) (i : ι) := (r i).stateAt (position A u i n)

/-- Each product event carries the local states after all participants have
consumed this occurrence. Other coordinates are at the same boundary as before. -/
private def assemble : Path ((i : ι) → S i) Act where
  start i := (r i).start
  events := {
    get? n := (u.get? n).map (fun a => (a, boundary A r u (n+1)))
    noHoles := by
      intro i j hij hj
      simpa using u.noHoles hij (by simpa using hj)
  }

private theorem position_succ (i : ι) {n a} (he : u.get? n = some a) :
    position A u i (n+1) = position A u i n + if signature (A i) a then 1 else 0 := by
  cases hs : signature (A i) a <;> simp [position, Word.count_succ, he, Option.guard, hs]

private theorem assembled_state (n) : (assemble A r u).stateAt n = boundary A r u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Path.stateAt]
    cases he : u.get? n with
    | some a => simp [assemble, he]
    | none =>
      simp only [assemble, he, Option.map_none] at ih ⊢
      rw [ih]
      funext i
      simp [boundary, position, Word.count_succ, he]

private theorem assembled_actions : (assemble A r u).actions = u := by
  apply Word.ext
  funext n
  rw [Path.actions_get?]
  cases he : u.get? n <;> simp [assemble, he]

private theorem assembled_count (i : ι) :
    (assemble A r u).localCount (A i) = position A u i := by
  unfold Path.localCount position Word.count
  congr 1
  funext n
  cases he : u.get? n with
  | none => simp [assemble, he]
  | some a => cases hs : signature (A i) a <;> simp [assemble, he, hs, Option.guard]

variable {A r u}

/-- The count singles out the poststate of this precise occurrence in the
given path, even if other occurrences carry the same action. -/
private theorem participant_event
    (agree : ∀ i, u.filter (signature (A i)) = (r i).actions) {n a}
    (he : u.get? n = some a) {i} (hi : signature (A i) a = true) :
    (r i).events.get? (position A u i n) = some (a, boundary A r u (n+1) i) := by
  have selected : (u.filter (signature (A i))).get? (position A u i n) = some a :=
    Word.filterMap_at_count _ _ (by simp [he, Option.guard, hi])
  rw [agree i, Path.actions_get?] at selected
  obtain ⟨⟨b,s⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp selected
  simp [boundary, position_succ A u i he, hi, Path.stateAt, hs]

private theorem assembled_legal (h : FamilyCompatible A)
    (localLegal : ∀ i, (r i).Legal (A i)) (labels : u.Over (signature (familyProduct A h)))
    (agree : ∀ i, u.filter (signature (A i)) = (r i).actions) :
    (assemble A r u).Legal (familyProduct A h) := by
  intro n a s he
  obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  rw [assembled_state]
  refine ⟨by simpa [signature, familyProduct] using labels n b hb, ?_⟩
  intro i
  by_cases hab : (A i).role b = .absent
  · have hs : signature (A i) b = false := by simp [signature, hab]
    simp [Participates, hab, boundary, position_succ A u i hb, hs]
  · have hs : signature (A i) b = true := by simp [signature, hab]
    simpa [Participates, hab, boundary] using
      localLegal i _ _ _ (participant_event agree hb hs)

private theorem assembled_project
    (agree : ∀ i, u.filter (signature (A i)) = (r i).actions) (i : ι) :
    (assemble A r u).project (A i) (fun s => s i) = r i := by
  let p := (assemble A r u).project (A i) (fun s => s i)
  have labels : p.actions = (r i).actions := by
    rw [Path.project_actions, assembled_actions, agree]
  suffices eq : p.events = (r i).events by
    exact (Path.mk.injEq ..).mpr ⟨rfl, eq⟩
  apply Word.ext
  funext k
  have same := congrArg (fun w : Word Act => w.get? k) labels
  change p.actions.get? k = (r i).actions.get? k at same
  simp only [Path.actions_get?] at same
  cases hp : p.events.get? k with
  | none => cases hl : (r i).events.get? k <;> simp_all
  | some e =>
    obtain ⟨a,s⟩ := e
    obtain ⟨n, t, ht, hi, hk, hti⟩ := (Path.project_event_iff ..).1 hp
    obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [assembled_count] at hk
    rw [← hk, ← hti]
    exact (participant_event agree hb hi).symm

end Pasting

open Pasting in
/-- Lynch Theorem 8.2. Paste the supplied initialized executions along their
common external word, retaining each component path in full. -/
theorem family_execution_pasting {ι Act : Type} [Countable ι] {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A) {w : Word Act}
    (hw : w.Over (external (familyProduct A h))) (r : (i : ι) → Path (S i) Act)
    (run : ∀ i, (r i).IsExecution (A i))
    (agree : ∀ i, (r i).observable (A i) = w.filter (signature (A i))) :
    ∃ p : Path ((i : ι) → S i) Act, p.IsExecution (familyProduct A h) ∧
      p.observable (familyProduct A h) = w ∧ ∀ i, p.project (A i) (fun s => s i) = r i := by
  obtain ⟨u, labels, obs, proj⟩ := family_action_interleaving h hw (fun i => (r i).actions)
    (fun i => Path.actions_over_signature (run i).2) agree
  refine ⟨assemble A r u, ⟨fun i => (run i).1, assembled_legal h (fun i => (run i).2) labels proj⟩,
    ?_, assembled_project proj⟩
  rwa [Path.observable, assembled_actions]

/-- Lynch Theorem 8.3. A product-external word whose component restrictions
are traces is a trace of the product. -/
theorem family_trace_pasting {ι Act : Type} [Countable ι] {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A) {w : Word Act}
    (hw : w.Over (external (familyProduct A h)))
    (localTraces : ∀ i, IsTrace (A i) (w.filter (signature (A i)))) :
    IsTrace (familyProduct A h) w := by
  choose r run agree using localTraces
  obtain ⟨p, hp, obs, _⟩ := family_execution_pasting h hw r run agree
  exact ⟨p, hp, obs⟩

end DistributedAlgorithms.IOA

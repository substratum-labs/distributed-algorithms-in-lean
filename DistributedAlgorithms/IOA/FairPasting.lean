import DistributedAlgorithms.IOA.FairProjection
import DistributedAlgorithms.IOA.Pasting

/-! Fair execution and trace pasting. Lynch, *Distributed Algorithms*, §8.3,
Theorems 8.5–8.6, p. 214 (proof assigned in Exercise 8.3).
[English reader](../../docs/chapter-08.en.md) -/

namespace DistributedAlgorithms.IOA

variable {ι Act : Type} [Countable ι] {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}
variable (h : FamilyCompatible A) (P : ∀ i, TaskPartition (A i))

/-- A legal product path is fair when all its projections are fair on their own clocks. -/
theorem family_fair_of_fair_projections (p : Path ((i : ι) → S i) Act)
    (legal : p.Legal (familyProduct A h))
    (fair : ∀ i, (p.project (A i) (fun s => s i)).Fair (P i)) :
    p.Fair (familyTaskPartition h P) := by
  rintro ⟨i, c⟩
  let q := p.project (A i) (fun s => s i)
  -- An event whose local index exceeds the count at n must come from after n.
  have source {n k a s} (late : p.localCount (A i) n < k)
      (event : q.events.get? k = some (a, s)) :
      ∃ m t, n ≤ m ∧ p.events.get? m = some (a, t) ∧ p.localCount (A i) m = k := by
    obtain ⟨m, t, he, _, hk, _⟩ := (p.project_event_iff ..).1 event
    refine ⟨m, t, ?_, he, hk⟩
    by_contra! before
    have mono : p.localCount (A i) m ≤ p.localCount (A i) n := Word.rank_mono _ before.le
    omega
  rcases fair i c with acts | disabled
  · left
    intro n
    obtain ⟨k, late, a, s, event, member⟩ := acts (p.localCount (A i) n + 1)
    obtain ⟨m, t, le, he, _⟩ := source late event
    exact ⟨m, le, a, t, he, member⟩
  · right
    let keep := Path.localEvent (A i) (fun s : (j : ι) → S j => s i)
    by_cases visits : UnboundedlyOften (fun m => ((p.events.get? m).bind keep).isSome)
    · obtain ⟨v, infinite⟩ := Word.filterMap_infinite_of_cofinal p.events keep visits
      intro n
      obtain ⟨k, late, off⟩ := disabled (p.localCount (A i) n + 1)
      have event : q.events.get? k = some (v k) := by
        change (p.events.filterMap keep).get? k = _
        rw [infinite]
        rfl
      obtain ⟨m, _, le, _, hk⟩ := source late event
      refine ⟨m, le, fun on => off ?_⟩
      rw [← hk, Path.project_stateAt legal (fun st => st.2 i)]
      exact (family_task_enabled_iff h P _ i c).1 on
    · -- The coordinate stays at the final local state, even for an empty projection.
      obtain ⟨N, quiet⟩ : ∃ N, ∀ m, N ≤ m → ¬ ((p.events.get? m).bind keep).isSome := by
        simpa [UnboundedlyOften] using visits
      obtain ⟨xs, _, finite, terminal⟩ := Path.project_terminal legal (fun st => st.2 i) N (by
        intro m le a t he
        have silent := quiet m le
        cases hs : signature (A i) a <;> simp_all [keep, Path.localEvent])
      have off := (q.fair_iff_of_finite (P i) finite).1 (fair i) c
      intro n
      let m := max n N
      refine ⟨m, Nat.le_max_left .., fun on => off ?_⟩
      rw [← terminal m (Nat.le_max_right ..)]
      exact (family_task_enabled_iff h P _ i c).1 on

/-- Lynch Theorem 8.5. The execution from Theorem 8.2 inherits fairness from
the prescribed component paths, including those that have already ended. -/
theorem family_fair_execution_pasting {w : Word Act} (hw : w.Over (external (familyProduct A h)))
    (r : (i : ι) → Path (S i) Act) (run : ∀ i, (r i).IsFairExecution (P i))
    (agree : ∀ i, (r i).observable (A i) = w.filter (signature (A i))) :
    ∃ p : Path ((i : ι) → S i) Act, p.IsFairExecution (familyTaskPartition h P) ∧
      p.observable (familyProduct A h) = w ∧ ∀ i, p.project (A i) (fun s => s i) = r i := by
  obtain ⟨p, hp, obs, proj⟩ := family_execution_pasting h hw r (fun i => (run i).1) agree
  refine ⟨p, ⟨hp, family_fair_of_fair_projections h P p hp.2 ?_⟩, obs, proj⟩
  intro i
  rw [proj i]
  exact (run i).2

/-- Lynch Theorem 8.6. Choose a fair witness for each restricted word and
paste those witnesses along the prescribed product-external word. -/
theorem family_fair_trace_pasting {w : Word Act} (hw : w.Over (external (familyProduct A h)))
    (localTraces : ∀ i, IsFairTrace (P i) (w.filter (signature (A i)))) :
    IsFairTrace (familyTaskPartition h P) w := by
  choose r run agree using localTraces
  obtain ⟨p, hp, obs, _⟩ := family_fair_execution_pasting h P hw r run agree
  exact ⟨p, hp, obs⟩

end DistributedAlgorithms.IOA

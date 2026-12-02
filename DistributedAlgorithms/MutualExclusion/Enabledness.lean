import DistributedAlgorithms.MutualExclusion.Drain

/-! Lynch, *Distributed Algorithms* (1996), §10.2, Lemma 10.1,
printed pp. 264–265. This necessity argument uses only global progress. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}

/-- No user can issue an algorithm input in T or E. Its private actions may
still occur, but they keep the region and stutter on the whole algorithm. -/
theorem disabled_step {s t : Config U} {a i} (st : (closed A U).step s a t)
    (active : Active (regionAt U s i)) (off : ¬ Enabled A U s i) :
    t.1.proc i = s.1.proc i ∧ regionAt U t i = regionAt U s i := by
  obtain ⟨j,op⟩ := a
  by_cases eq : i = j
  · subst j
    cases op with
    | port d b => cases d with
      | output => exact (off ⟨_,_,⟨rfl,rfl⟩,st⟩).elim
      | input =>
        have src := (U.sends st.2.1).1
        change regionAt U s i = Request.source b at src
        change Request at b
        cases b <;> rcases active with h | h <;> cases h.symm.trans src
    | user b => exact ⟨st.1.1.1,U.silent st.2.1⟩
    | _ => exact (off ⟨_,_,⟨rfl,rfl⟩,st⟩).elim
  · exact ⟨st.1.2 i eq,congrArg U.region (st.2.2 i eq)⟩

theorem disabled_stays {r : Path (Config U) (Label M)} (legal : r.Legal (closed A U))
    {k i} (active : Active (At r k i)) (off : ¬ Enabled A U (r.stateAt k) i)
    {l} (le : k ≤ l) :
    (r.stateAt l).1.proc i = (r.stateAt k).1.proc i ∧ At r l i = At r k i := by
  induction le with
  | refl => exact ⟨rfl,rfl⟩
  | @step m _ ih =>
    have stillOff : ¬ Enabled A U (r.stateAt m) i := by
      intro enabled
      have ready := (enabled_iff_local ..).1 enabled
      rw [ih.1] at ready
      exact off ((enabled_iff_local ..).2 ready)
    cases he : r.events.get? m with
    | none => simpa only [At,Path.stateAt,he] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      have activeNow : Active (At r m i) := ih.2 ▸ active
      have h := disabled_step (legal m a t he) activeNow stillOff
      simpa only [At,Path.stateAt,he] using And.intro (h.1.trans ih.1) (h.2.trans ih.2)

/-- Lemma 10.1. The witness is an actual enabled output, internal action or
shared access of this process in the original closed system. -/
theorem enabled_of_active_of_drain
    (drain : ∀ r : Path (Config (returning M)) (Label M),
      r.IsFairExecution (tasks A (returning M)) → ∀ k, Retired (r.stateAt k) →
        ∃ l ≥ k, ∀ i, At r l i = .remainder)
    {s : Config U} (reach : Reachable A U s)
    {i} (active : Active (regionAt U s i)) : Enabled A U s i := by
  obtain ⟨z,as,run⟩ := reach
  obtain ⟨r,k,fair,boundary,_⟩ := returning_extension run
  have quiet : Retired (r.stateAt k) := boundary ▸ fun _ => rfl
  have same : At r k i = regionAt U s i := congrArg (fun t => regionAt (returning M) t i) boundary
  by_contra off
  have off' : ¬ Enabled A (returning M) (r.stateAt k) i := by
    rw [boundary,enabled_iff_local]
    exact fun h => off ((enabled_iff_local ..).2 h)
  obtain ⟨l,le,all⟩ := drain r fair k quiet
  have stuck := (disabled_stays fair.1.2 (same ▸ active) off' le).2
  have rem := (all i).symm.trans (stuck.trans same)
  rcases active with h | h <;> cases rem.trans h

theorem enabled_of_active (sol : Solves A) {s : Config U} (reach : Reachable A U s)
    {i} (active : Active (regionAt U s i)) : Enabled A U s i :=
  enabled_of_active_of_drain (fun _ fair _ quiet => finite_drain sol fair quiet) reach active

end DistributedAlgorithms.MutualExclusion

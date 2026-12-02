import DistributedAlgorithms.MutualExclusion.Tournament
import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds

/-! Port consequences of the split-register Tournament machine. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA SharedMemory.LocalReplay
open scoped NNReal

variable {h : Nat} {U : Collection (signature h)}
variable {r : Path (Config U) (Label (signature h))}

theorem timing_entry_post (run : r.IsExecution (closed (machine h) U)) {j i}
    (entry : RequestAt r j i .tryEntry) : localPC (r.stateAt (j+1)) i = next h 0 := by
  obtain ⟨t,e⟩ := entry
  rw [Path.poststate e]
  exact (run.2 _ _ _ e).1.1.1

theorem timing_release_post (run : r.IsExecution (closed (machine h) U)) {j i}
    (release : RequestAt r j i .release) : localPC (r.stateAt (j+1)) i = .reset := by
  obtain ⟨t,e⟩ := release
  rw [Path.poststate e]
  exact (run.2 _ _ _ e).1.1.1

private theorem timing_grant_from_change (run : r.IsExecution (closed (machine h) U)) {s i}
    (old : At r s i ≠ .critical) (held : At r (s+1) i = .critical) :
    ReplyAt r s i .grant := by
  cases e : r.events.get? s with
  | none => exact (old (by simpa [At,Path.stateAt,e] using held)).elim
  | some ev =>
    obtain ⟨⟨a,op⟩,t⟩ := ev
    have st := run.2 _ _ _ e
    rw [At,Path.poststate e] at held
    by_cases eq : i = a
    · subst a
      cases op with
      | internal a => exact nomatch a
      | user a =>
        exact (old ((U.silent st.2.1).symm.trans held)).elim
      | access x a =>
        exact (old ((congrArg U.region st.2.1).symm.trans held)).elim
      | port d b =>
        cases d with
        | input =>
          have hs := (U.sends st.2.1).2
          cases b <;> cases hs.symm.trans held
        | output =>
          have hs := U.receives st.2.1
          cases b with
          | grant => exact ⟨t,e⟩
          | done => cases hs.symm.trans held
    · exact (old ((congrArg U.region (st.2.2 i eq)).symm.trans held)).elim

theorem timing_grant_in_interval (run : r.IsExecution (closed (machine h) U)) {s u i}
    (su : s ≤ u) (outside : At r s i ≠ .critical) (held : At r u i = .critical) :
    ∃ g ≥ s, g < u ∧ ReplyAt r g i .grant := by
  induction su with
  | refl => exact (outside held).elim
  | @step b sb ih =>
    by_cases prior : At r b i = .critical
    · obtain ⟨g,sg,gb,hit⟩ := ih prior
      exact ⟨g,sg,by omega,hit⟩
    · exact ⟨b,sb,Nat.lt_succ_self _,timing_grant_from_change run prior held⟩

private theorem timing_current_grant (run : r.IsExecution (closed (machine h) U)) {s i}
    (held : At r s i = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∀ k, g < k → k < s → ¬ RequestAt r k i .release := by
  induction s with
  | zero => cases (U.remainder (run.1.2 i)).symm.trans held
  | succ s ih =>
    by_cases old : At r s i = .critical
    · obtain ⟨g,gs,hit,stay⟩ := ih old
      refine ⟨g,by omega,hit,?_⟩
      intro k lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact stay k lo lt
      · rintro ⟨t,e⟩
        rw [At,Path.poststate e] at held
        cases ((U.sends (run.2 _ _ _ e).2.1).2).symm.trans held
    · exact ⟨s,by omega,timing_grant_from_change run old held,fun _ lo hi => by omega⟩

/-- An already-held resource drains from its own original grant, even when
the grant occurred before the interval used in the timing proof. -/
theorem timing_current_residence (run : r.IsExecution (closed (machine h) U))
    {time : Nat → ℝ≥0} {c : Duration} (returns : TimedReturns r time c) {s i}
    (held : localPC (r.stateAt s) i = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∃ j ≥ s,
      FirstFrom (fun k => RequestAt r k i .release) (g+1) j ∧
      time (j+1) ≤ time (g+1) + c.val := by
  have reg := (reachable_invariant (reachable_at run s)).aligned i |>.2
  obtain ⟨g,gs,hit,stay⟩ := timing_current_grant run (reg.trans (congrArg PC.region held))
  obtain ⟨j,first,due⟩ := returns g i hit
  exact ⟨g,gs,hit,j,le_of_not_gt (fun lt => stay j first.1 lt first.2.1),first,due⟩

end DistributedAlgorithms.MutualExclusion.Tournament

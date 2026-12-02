import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds
import DistributedAlgorithms.MutualExclusion.RetainingUser
import DistributedAlgorithms.MutualExclusion.DijkstraTheorem

open DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.SharedMemory.LocalReplay (Signature)
open scoped NNReal

namespace IndividualTimeBoundsChecks

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}
    {P : TaskPartition (closed A U)}

example (sol : Solves A) (classes : ProcessTasks P) {ℓ₁ ℓ₂ c : Duration} {T E : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T) (exiting : ExitTimeBound P ℓ₂ E) :
    LockoutFree P := theorem_10_9 sol classes trying exiting

/-- An exit starts with the release event itself. Its deadline includes the
incoming gap of the first done and has no hypothesis about other holders. -/
example {ℓ : Duration} {E : ℝ≥0} (bound : ExitTimeBound P ℓ E) {r time k i t}
    (fair : r.IsFairExecution P) (steps : ProcessTiming P r time ℓ)
    (release : r.events.get? k = some (⟨i,.port .input .release⟩,t)) :
    ∃ j > k, ReplyAt r j i .done ∧ (∀ l, k < l → l < j → ¬ ReplyAt r l i .done) ∧
      time (j+1) ≤ time (k+1) + E := by
  obtain ⟨j,⟨after,done,first⟩,due⟩ := bound r fair time steps k i ⟨t,release⟩
  exact ⟨j,after,done,first,due⟩

private abbrev alg := Dijkstra.machine .vacuous 1
private abbrev users := retaining (Dijkstra.signature 1)

/-- A real grant precedes a terminal critical state, even for a user whose
only possible input to the algorithm is tryEntry. -/
private theorem grant_before_holder {r : Path (Config users) (Label (Dijkstra.signature 1))}
    (run : r.IsExecution (closed alg users)) {s} (held : At r s 0 = .critical) :
    ∃ g < s, ReplyAt r g 0 .grant := by
  induction s with
  | zero => cases (users.remainder (run.1.2 0)).symm.trans held
  | succ k ih =>
    have old (h : At r k 0 = .critical) : ∃ g < k+1, ReplyAt r g 0 .grant := by
      obtain ⟨g,lo,grant⟩ := ih h
      exact ⟨g,by omega,grant⟩
    cases he : r.events.get? k with
    | none => exact old (by simpa only [At,Path.stateAt,he] using held)
    | some e =>
      obtain ⟨⟨i,op⟩,t⟩ := e
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have st := run.2 k _ t he
      simp only [At,Path.poststate he] at held
      cases op with
      | port d a => cases d with
        | output =>
          change Reply at a
          cases a with
          | grant => exact ⟨k,by omega,t,he⟩
          | done => cases (users.receives st.2.1).symm.trans held
        | input =>
          have bad := (users.sends st.2.1).2.symm.trans held
          change Request at a
          cases a <;> cases bad
      | user _ => exact old ((users.silent st.2.1).symm.trans held)
      | _ => exact old ((congrArg users.region st.2.1).symm.trans held)

/-- The one-process empty-scan solution with a retaining user has a finite
fair run in the exit premise's clock domain. No clock can meet the trying
premise's return requirement on that same run, for any positive c. -/
theorem retaining_clock_control (ℓ : Duration) :
    ∃ (r : Path (Config users) (Label (Dijkstra.signature 1)))
      (xs : List (Label (Dijkstra.signature 1) × Config users)) (time : Nat → ℝ≥0),
      r.IsFairExecution (tasks alg users) ∧ r.events = Word.ofList xs ∧
      At r xs.length 0 = .critical ∧ ProcessTiming (tasks alg users) r time ℓ ∧
      ∀ other c, ¬ TimedReturns r other c := by
  have sol : Solves alg := Dijkstra.vacuous_theorem_10_6
  obtain ⟨r,xs,fair,finite,held⟩ := fair_terminal_holder sol
  let tick : Duration := ⟨ℓ.val / 2,half_pos ℓ.property⟩
  have fits : tick.val + tick.val ≤ ℓ.val := (add_halves ℓ.val).le
  obtain ⟨time,steps,_⟩ := fair_process_clock sol (tasks_process ..) fair ℓ ℓ tick fits fits
  obtain ⟨g,_,grant⟩ := grant_before_holder fair.1 held
  refine ⟨r,xs,time,fair,finite,held,steps,?_⟩
  intro other c returns
  obtain ⟨j,⟨_,⟨t,release⟩,_⟩,_⟩ := returns g 0 grant
  have impossible := (fair.1.2 j _ t release).2.1.1
  cases impossible

#print axioms DistributedAlgorithms.IOA.Path.clock_for_windows
#print axioms eventually_active_step
#print axioms fair_process_clock
#print axioms pending_request
#print axioms individual_service_of_timed
#print axioms theorem_10_9
#print axioms retaining_clock_control

end IndividualTimeBoundsChecks

import DistributedAlgorithms.MutualExclusion.BoundedBypass
import DistributedAlgorithms.IOA.TaskDeadlines

/-! Lynch, *Distributed Algorithms* (1996), §10.4, Theorem 10.9, pp. 277–278. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay
open scoped NNReal

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}
    {P : TaskPartition (closed A U)} {r : Path (Config U) (Label M)}

abbrev RequestAt (r : Path (Config U) (Label M)) (k : Nat) (i : Fin n) (b : Request) :=
  ∃ t, r.events.get? k = some (⟨i,.port .input b⟩,t)

def Reply.request : Reply → Request
  | .grant => .tryEntry
  | .done => .release

/-- The first actual event satisfying an observation at or after boundary s. -/
def FirstFrom (p : Nat → Prop) (s j : Nat) : Prop :=
  s ≤ j ∧ p j ∧ ∀ k, s ≤ k → k < j → ¬ p k

/-- At every boundary in T or E the next controlled step of that process is
due within ℓ, including the gap up to the step. The Chapter 8 clock supplies
the origin, order and divergence. User tasks have no deadline. -/
def ProcessTiming (P : TaskPartition (closed A U)) (r : Path (Config U) (Label M))
    (time : Nat → ℝ≥0) (ℓ : Duration) : Prop :=
  r.Admissible P (fun _ => none) time ∧ ∀ s i, Active (At r s i) →
    ∃ j ≥ s, r.EventAt (Owned i) j ∧ time (j+1) ≤ time s + ℓ.val

/-- From a grant's timestamp to the timestamp of this user's first subsequent release. -/
def TimedReturns (r : Path (Config U) (Label M)) (time : Nat → ℝ≥0) (c : Duration) : Prop :=
  ∀ g i, ReplyAt r g i .grant → ∃ j, FirstFrom (fun k => RequestAt r k i .release) (g+1) j ∧
    time (j+1) ≤ time (g+1) + c.val

/-- Measure a single episode from its entering input to its matching output.
Event k has timestamp time (k+1), including when timestamps tie. -/
def TimedService (r : Path (Config U) (Label M)) (time : Nat → ℝ≥0) (b : Reply) (B : ℝ≥0) : Prop :=
  ∀ k i, RequestAt r k i b.request → ∃ j, FirstFrom (fun l => ReplyAt r l i b) (k+1) j ∧
    time (j+1) ≤ time (k+1) + B

def TryingTimeBound (P : TaskPartition (closed A U)) (ℓ c : Duration) (B : ℝ≥0) : Prop :=
  ∀ r, r.IsFairExecution P → ∀ time, ProcessTiming P r time ℓ → TimedReturns r time c →
    TimedService r time .grant B

def ExitTimeBound (P : TaskPartition (closed A U)) (ℓ : Duration) (B : ℝ≥0) : Prop :=
  ∀ r, r.IsFairExecution P → ∀ time, ProcessTiming P r time ℓ → TimedService r time .done B

private theorem active_stutters (legal : r.Legal (closed A U)) {s i}
    (active : Active (At r s i)) (miss : ¬ r.EventAt (Owned i) s) :
    At r (s+1) i = At r s i := by
  cases he : r.events.get? s with
  | none => simp [At,Path.stateAt,he]
  | some e =>
    obtain ⟨⟨j,op⟩,t⟩ := e
    have st := legal s _ t he
    simp only [At,Path.poststate he]
    by_cases eq : i = j
    · subst j
      cases op with
      | port d b => cases d with
        | output => exact (miss ⟨_,t,he,rfl,rfl⟩).elim
        | input =>
          have src := (U.sends st.2.1).1
          change Request at b
          cases b <;> rcases active with h | h <;> cases h.symm.trans src
      | user a => exact U.silent st.2.1
      | _ => exact (miss ⟨_,t,he,rfl,rfl⟩).elim
    · exact congrArg U.region (st.2.2 i eq)

/-- An active region persists until an owned step. Reachable local enabledness
therefore suffices for weak fairness to schedule that process. -/
theorem eventually_active_step_of_enabled
    (enabled : ∀ s i, Active (At r s i) → Enabled A U (r.stateAt s) i)
    (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) {s i} (active : Active (At r s i)) :
    ∃ j ≥ s, r.EventAt (Owned i) j := by
  by_contra denied
  have on (m) (le : s ≤ m) : Active (At r m i) := by
    induction le with
    | refl => exact active
    | @step k lo ih =>
      rwa [active_stutters fair.1.2 ih (fun hit => denied ⟨k,lo,hit⟩)]
  obtain ⟨task,member⟩ := classes.process i
  rcases fair.2 task with acts | off
  · obtain ⟨j,lo,a,t,he,mem⟩ := acts s
    exact denied ⟨j,lo,a,t,he,(member a).mp mem⟩
  · obtain ⟨m,lo,disabled⟩ := off s
    obtain ⟨a,t,own,st⟩ := enabled m i (on m lo)
    exact disabled ⟨a,t,(member a).mpr own,st⟩

theorem eventually_active_step (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) {s i} (active : Active (At r s i)) :
    ∃ j ≥ s, r.EventAt (Owned i) j :=
  eventually_active_step_of_enabled (fun k _ => enabled_of_active sol (reachable_at fair.1 k))
    classes fair active

private theorem first_if_present (p : Nat → Prop) (s : Nat) :
    ∃ j, (∃ k ≥ s, p k) → FirstFrom p s j := by
  classical
  by_cases seen : ∃ k ≥ s, p k
  · exact ⟨Nat.find seen,fun _ => ⟨(Nat.find_spec seen).1,(Nat.find_spec seen).2,
      fun _ lo lt hit => Nat.find_min seen lt ⟨lo,hit⟩⟩⟩
  · exact ⟨s,fun h => (seen h).elim⟩

/-- On this very execution give every active process a timely step. Whenever
holders return, the same assignment times every grant and its first release.
The cuts use only process fairness and release events already on the path. -/
theorem fair_process_clock_of_service
    (service : ∀ s i, Active (At r s i) → ∃ j ≥ s, r.EventAt (Owned i) j)
    (run : r.IsExecution (closed A U)) (ℓ c tick : Duration)
    (stepFits : tick.val + tick.val ≤ ℓ.val) (returnFits : tick.val + tick.val ≤ c.val) :
    ∃ time, ProcessTiming P r time ℓ ∧ (HoldersReturn r → TimedReturns r time c) := by
  classical
  choose step firstStep using fun s (i : Fin n) => first_if_present (r.EventAt (Owned i)) s
  choose rel firstRelease using fun s (i : Fin n) => first_if_present (fun k => RequestAt r k i .release) s
  let finish (s : Nat) := Finset.univ.sup (fun i => max (step s i + 1) (rel s i + 1))
  obtain ⟨time,clock,window⟩ := Path.clock_for_windows r P finish tick
  have due s i : time (max (step s i + 1) (rel s i + 1)) ≤ time s + (tick.val + tick.val) :=
    (clock.mono (Finset.le_sup (f := fun i => max (step s i + 1) (rel s i + 1))
      (Finset.mem_univ i))).trans (window s)
  refine ⟨time,⟨clock,?_⟩,?_⟩
  · intro s i active
    obtain ⟨lo,hit,_⟩ := firstStep s i (service s i active)
    exact ⟨_,lo,hit,(clock.mono (le_max_left ..)).trans ((due s i).trans (add_le_add_right stepFits _))⟩
  · rintro returns g i ⟨t,he⟩
    have held : At r (g+1) i = .critical := by
      unfold At
      rw [Path.poststate he]
      exact U.receives (run.2 g _ t he).2.1
    exact ⟨_, firstRelease (g+1) i (returns _ i held),
      (clock.mono (le_max_right ..)).trans ((due (g+1) i).trans (add_le_add_right returnFits _))⟩

theorem fair_process_clock (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) (ℓ c tick : Duration)
    (stepFits : tick.val + tick.val ≤ ℓ.val) (returnFits : tick.val + tick.val ≤ c.val) :
    ∃ time, ProcessTiming P r time ℓ ∧ (HoldersReturn r → TimedReturns r time c) :=
  fair_process_clock_of_service (fun _ _ => eventually_active_step sol classes fair)
    fair.1 ℓ c tick stepFits returnFits

private theorem request_or_same (run : r.IsExecution (closed A U)) {s i b}
    (pending : At r (s+1) i = Reply.source b) :
    RequestAt r s i b.request ∨ At r s i = b.source := by
  cases he : r.events.get? s with
  | none => exact .inr (by simpa only [At,Path.stateAt,he] using pending)
  | some e =>
    obtain ⟨⟨j,op⟩,t⟩ := e
    have st := run.2 s _ t he
    simp only [At,Path.poststate he] at pending
    by_cases eq : i = j
    · subst j
      cases op with
      | port d a => cases d with
        | input =>
          have dst := (U.sends st.2.1).2.symm.trans pending
          change Request at a
          cases a <;> cases b <;> first | exact .inl ⟨_,he⟩ | cases dst
        | output =>
          have dst := (U.receives st.2.1).symm.trans pending
          change Reply at a
          cases a <;> cases b <;> cases dst
      | user a => exact .inr ((U.silent st.2.1).symm.trans pending)
      | _ => exact .inr ((congrArg U.region st.2.1).symm.trans pending)
    · exact .inr ((congrArg U.region (st.2.2 i eq)).symm.trans pending)

/-- Trace a pending boundary back to its entering input. No matching reply
intervened, including on a finite word padded with its terminal state. -/
theorem pending_request (run : r.IsExecution (closed A U)) {s i b}
    (pending : At r s i = Reply.source b) :
    ∃ k < s, RequestAt r k i b.request ∧ ∀ j, k < j → j < s → ¬ ReplyAt r j i b := by
  induction s with
  | zero =>
    have bad := (U.remainder (run.1.2 i)).symm.trans pending
    cases b <;> cases bad
  | succ s ih =>
    rcases request_or_same run pending with entered | prior
    · exact ⟨s,by omega,entered,fun _ lo hi => by omega⟩
    · obtain ⟨k,ks,entered,openWait⟩ := ih prior
      refine ⟨k,by omega,entered,?_⟩
      intro j lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with earlier | rfl
      · exact openWait j lo earlier
      · rintro ⟨t,he⟩
        have dst := U.receives (run.2 j _ t he).2.1
        simp only [At,Path.poststate he] at pending
        have bad := dst.symm.trans pending
        cases b <;> cases bad

theorem individual_service_of_timed (run : r.IsExecution (closed A U)) {time b B}
    (served : TimedService r time b B) : IndividualService r b := by
  intro s i pending
  obtain ⟨k,_,entry,waiting⟩ := pending_request run pending
  obtain ⟨j,⟨lo,reply,_⟩,_⟩ := served k i entry
  exact ⟨j,le_of_not_gt (fun early => waiting j lo early reply),reply⟩

/-- The time-bound implication of Theorem 10.9 needs only fair service
of active process tasks to construct the clocks. -/
theorem lockoutFree_of_time_bounds
    (service : ∀ r : Path (Config U) (Label M), r.IsFairExecution P →
      ∀ s i, Active (At r s i) → ∃ j ≥ s, r.EventAt (Owned i) j) {ℓ₁ ℓ₂ c : Duration} {T E : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T) (exiting : ExitTimeBound P ℓ₂ E) : LockoutFree P := by
  intro r fair
  have assign (ℓ d : Duration) :=
    fair_process_clock_of_service (P := P) (service r fair) fair.1 ℓ d
      ⟨min ℓ.val d.val / 2,half_pos (lt_min ℓ.property d.property)⟩
      (by simpa only [add_halves] using min_le_left ℓ.val d.val)
      (by simpa only [add_halves] using min_le_right ℓ.val d.val)
  constructor
  · intro returns
    obtain ⟨time,steps,release⟩ := assign ℓ₁ c
    exact individual_service_of_timed fair.1 (trying r fair time steps (release returns))
  · obtain ⟨time,steps,_⟩ := assign ℓ₂ ℓ₂
    exact individual_service_of_timed fair.1 (exiting r fair time steps)

/-- Theorem 10.9. The two service bounds may use different positive process
delays. Exit service applies even on an execution with a permanent holder. -/
theorem theorem_10_9 (sol : Solves A) (classes : ProcessTasks P) {ℓ₁ ℓ₂ c : Duration} {T E : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T) (exiting : ExitTimeBound P ℓ₂ E) : LockoutFree P :=
  lockoutFree_of_time_bounds (fun _ fair _ _ => eventually_active_step sol classes fair)
    trying exiting

end DistributedAlgorithms.MutualExclusion

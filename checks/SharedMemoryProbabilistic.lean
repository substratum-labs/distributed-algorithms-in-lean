import DistributedAlgorithms.SharedMemory.Probabilistic
import DistributedAlgorithms.IOA.Simulation

namespace DistributedAlgorithms.SharedMemory.Probabilistic.Checks

open LocalReplay IOA

variable {n : Nat} {M : Signature n} (R : Probabilistic.Rules M) (U : UserRules M)

/-- The existence of an access law depends only on the acting record. -/
example (s t : SystemState M) {i x} (a : M.Access i x) (same : s.proc i = t.proc i) :
    (∃ μ, (algorithm R).transition s ⟨i,.access x a⟩ μ) ↔
    ∃ μ, (algorithm R).transition t ⟨i,.access x a⟩ μ := by
  rw [access_enabled_iff, access_enabled_iff, same]

example (s : State M) {i x} (a : M.Access i x) :
    (∃ μ, (withUsers R U).transition s ⟨i,.access x a⟩ μ) ↔ R.ready a (s.1.proc i) := by
  rw [← Probabilistic.access_enabled_iff R s.1 a]
  exact ⟨fun ⟨_, ν, law, _⟩ => ⟨ν, law⟩,
    fun ⟨ν, law⟩ => ⟨_, ν, law, s.2, ⟨rfl, fun _ _ => rfl⟩, rfl⟩⟩

example (s : SystemState M) {i} (a : M.Port i .input) :
    ∃ μ, (algorithm R).transition s ⟨i,.port .input a⟩ μ :=
  (algorithm R).input_enabled _ _ rfl

example (s t : State M) {i} (a : M.Private i) (h : (withUsers R U).ordinary.step s ⟨i,.user a⟩ t) :
    t.1 = s.1 := private_system_stutters a ((Probabilistic.closed_step_iff R U ..).mp h)

example {σ : (withUsers R U).Scheduler} {r} (hr : σ.Resolves r) {k i x} {a : M.Access i x} {t}
    (hit : r.events.get? k = some (⟨i,.access x a⟩,t)) :
    r.IsExecution (LocalReplay.closed (supportRules R U)) ∧ t.2 = (r.stateAt k).2 ∧
    (∀ j, j ≠ i → t.1.proc j = (r.stateAt k).1.proc j) ∧
    ∀ y, y ≠ x → t.1.heap y = (r.stateAt k).1.heap y := by
  obtain ⟨actors, cells, users⟩ := sampled_frame R U hr hit
  exact ⟨resolution_execution R U hr, users rfl, fun j ne => (actors j ne).1,
    fun y ne => cells y (fun eq => ne (Option.some.inj eq).symm)⟩

/- The two possible old cell values can offer arbitrary, separately supplied nonempty
sets of joint laws at a ready record. -/
open Example in
example (offers : Bool → Set (PMF (Bool × Bool))) (available : ∀ v, (offers v).Nonempty) :
    ∃ S : Probabilistic.Rules sig, ∀ v, S.access (i := 0) (x := false) () false v = offers v := by
  let S : Probabilistic.Rules sig := { rules with
    ready := fun _ _ => True
    access := fun _ _ v => offers v
    access_enabled := fun _ _ v => ⟨fun _ => trivial, fun _ => available v⟩ }
  exact ⟨S, fun _ => rfl⟩

/- Observe the same receptive input at the same start. Both complete successors
belong to one chosen law and both give ordinary open executions. -/
open Example in
example : ∃ μ, (algorithm rules).transition start.1 ⟨0,.port .input ()⟩ μ ∧
    ∀ b : Bool, μ (installProc start.1 0 b) = 1 / 2 ∧
      InitialExecution (LocalReplay.system (supportRules rules Example.users)) start.1
        [⟨0,.port .input ()⟩] (installProc start.1 0 b) := by
  obtain ⟨μ, _, port, outcomes⟩ := variable_free_coin
  refine ⟨μ, port .input, fun b => ⟨(outcomes b).1, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
  refine .cons ?_ (.nil _)
  apply (algorithm_step_iff rules Example.users ..).1
  exact ⟨μ, port .input, by simp [PMF.mem_support_iff, (outcomes b).1]⟩

open Example in
example : ∃ c, scheduler.choose (.start start) = some c ∧ c.action = access ∧
    post false ≠ post true ∧ ∀ b, c.law (post b) = 1 / 2 ∧ scheduler.Resolves (run b) ∧
      (LocalReplay.closed (supportRules rules Example.users)).Reachable (post b) ∧
      (post b).1.heap false = b ∧ (post b).1.heap true = true ∧
      (post b).1.proc 1 = false ∧ (post b).2 = start.2 := by
  refine ⟨_, selected, rfl, ?_, fun b => ?_⟩
  · intro eq
    have := congrArg (fun s : State sig => s.1.heap false) eq
    rw [(post_frame false).1, (post_frame true).1] at this
    cases this
  · exact ⟨one_step_mass b, resolves b, ⟨start, [access], initialized_access b⟩,
      (post_frame b).1, (post_frame b).2.2⟩

#print axioms proc_support_iff
#print axioms access_support_iff
#print axioms algorithm_step_iff
#print axioms Probabilistic.closed_step_iff
#print axioms access_enabled_iff
#print axioms algorithm_sampled_frame
#print axioms algorithm_resolution
#print axioms resolution_execution
#print axioms sampled_frame
#print axioms Example.variable_free_coin
#print axioms Example.successor_iff
#print axioms Example.one_step_mass
#print axioms Example.resolves
#print axioms Example.initialized_access

end DistributedAlgorithms.SharedMemory.Probabilistic.Checks

import DistributedAlgorithms.MutualExclusion.PetersonNPTheorem

open DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.PetersonNP

namespace PetersonNPTheoremChecks

example (m : Nat) : Solves (machine m) ∧
    ∀ (U : Collection (signature m)) (P : TaskPartition (closed (machine m) U)),
      ProcessTasks P → LockoutFree P := theorem_10_17 m

variable {m : Nat} {U : Collection (signature m)} {P : TaskPartition (closed (machine m) U)}
    {r : Path (Config U) (Label (signature m))}

example (classes : ProcessTasks P) (fair : r.IsFairExecution P) :
    (HoldersReturn r → IndividualService r .grant) ∧ IndividualService r .done :=
  (theorem_10_17 m).2 U P classes r fair

example (classes : ProcessTasks P) (fair : r.IsFairExecution P) (k)
    (waiting : ∃ i, At r k i = .trying)
    (returns : ∀ i, At r k i = .critical → ∃ j ≥ k, RequestAt r j i .release) :
    ∃ j ≥ k, Emits r j .grant := entry_progress classes fair k waiting returns

example (ℓ : Duration) : ExitTimeBound P ℓ (2 * ℓ.val) := exit_time_bound ℓ

-- At the end of a finite fair run, an active process would still enable its task.
example (classes : ProcessTasks P) (fair : r.IsFairExecution P) {xs}
    (finite : r.events = Word.ofList xs) (i) : ¬ Active (At r xs.length i) := by
  intro active
  obtain ⟨a,t,own,st⟩ := (active_iff_enabled (reachable_at fair.1 xs.length) i).mp active
  obtain ⟨c,mem⟩ := classes.process i
  exact (r.fair_iff_of_finite P finite).mp fair.2 c ⟨a,t,(mem a).mpr own,st⟩

/-- Recover the release that opened this pending exit. Its reset writes zero
before its first done. The requester reaches remainder even if a peer holds
the resource across that done, with no return or timing hypothesis. -/
theorem pending_exit_with_reset (classes : ProcessTasks P) (fair : r.IsFairExecution P)
    {s i} (pending : At r s i = .exit) :
    ∃ k < s, RequestAt r k i .release ∧ ∃ a > k,
      (∃ t, r.events.get? a = some (⟨i,.access _ Access.reset⟩,t)) ∧
      flags (r.stateAt (a+1)) i = 0 ∧ ∃ b ≥ s, a < b ∧
      FirstFrom (fun j => ReplyAt r j i .done) (k+1) b ∧ At r (b+1) i = .remainder ∧
      ∀ peer ≠ i, At r (b+1) peer = At r b peer := by
  let tick : Duration := ⟨1,zero_lt_one⟩
  let delay : Duration := ⟨2,by norm_num⟩
  obtain ⟨time,steps,_⟩ := fair_process_clock (solves m) classes fair delay delay tick
    (by norm_num [tick,delay]) (by norm_num [tick,delay])
  obtain ⟨k,ks,rel,openExit⟩ := pending_request (b := .done) fair.1 pending
  obtain ⟨a,ka,reset,_,b,ab,first,_⟩ := exit_steps fair.1 steps rel
  obtain ⟨t,e⟩ := reset
  have val := congrArg Prod.snd (fair.1.2 _ _ _ e).1.1.2.1
  obtain ⟨v,out⟩ := first.2.1
  have cy := reachable_cyclic (reachable_at fair.1 b) (fair.1.2 _ _ _ out)
  refine ⟨k,ks,rel,a,ka,⟨t,e⟩,?_,b,le_of_not_gt (fun early =>
    openExit b first.1 early first.2.1),ab,first,?_,?_⟩
  · rw [Path.poststate e]; exact val
  · rw [At,Path.poststate out]; exact cy.1.2
  · intro peer ne
    rw [At,Path.poststate out]
    exact cy.2 peer ne

#print axioms eventually_active_step_of_enabled
#print axioms fair_process_clock_of_service
#print axioms lockoutFree_of_time_bounds
#print axioms theorem_10_9
#print axioms lemma_10_15
#print axioms theorem_10_16
#print axioms active_iff_enabled
#print axioms exit_steps
#print axioms exit_time_bound
#print axioms entry_progress
#print axioms lockout_free
#print axioms solves
#print axioms theorem_10_17
#print axioms pending_exit_with_reset

end PetersonNPTheoremChecks

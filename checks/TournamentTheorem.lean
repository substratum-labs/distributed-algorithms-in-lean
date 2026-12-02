import DistributedAlgorithms

open DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Tournament

namespace TournamentTheoremChecks

example (h : Nat) : Solves (machine h) ∧
    ∀ (U : Collection (signature h)) (P : TaskPartition (closed (machine h) U)),
      ProcessTasks P → LockoutFree P :=
  theorem_10_20 h

variable {h : Nat} {U : Collection (signature h)} {P : TaskPartition (closed (machine h) U)}
  {r : Run U}

-- Exit service has no premise about other holders returning.
example (tasks : ProcessTasks P) (fair : r.IsFairExecution P)
    (s : Nat) (i : Leaf h) (exiting : At r s i = .exit) :
    ∃ j ≥ s, ReplyAt r j i .done :=
  (theorem_10_20 h).2 U P tasks r fair |>.2 s i exiting

example (ℓ : Duration) : ExitTimeBound P ℓ (2 * ℓ.val) := exit_time_bound ℓ

-- A finite run ending with an enabled Tournament process is not weakly fair.
example (tasks : ProcessTasks P) (fair : r.IsFairExecution P)
    {xs} (finite : r.events = Word.ofList xs) (i : Leaf h) : ¬ Active (At r xs.length i) := by
  intro active
  obtain ⟨a, t, own, step⟩ :=
    (active_iff_enabled (reachable_at fair.1 xs.length) i).mp active
  obtain ⟨c, mem⟩ := tasks.process i
  exact (r.fair_iff_of_finite P finite).mp fair.2 c ⟨a, t, (mem a).mpr own, step⟩

example : Solves (machine 0) := (theorem_10_20 0).1

#print axioms active_iff_enabled
#print axioms exit_time_bound
#print axioms lockout_free
#print axioms theorem_10_20

end TournamentTheoremChecks

import DistributedAlgorithms.MutualExclusion.ExecutiveME.Progress
import DistributedAlgorithms.MutualExclusion.ExecutiveME.Small

/-! Basic mutual exclusion and individual exit service for ExecutiveME. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

theorem executive_exit_service
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r) :
    IndividualService r .done := by
  by_cases hn : 2 ≤ n
  · exact exitService_large hn run fair
  · exact exitService_small (by omega) run fair

theorem executive_solves (n : Nat) : Solves (machine n) where
  mutex _ _ reached _ _ hi hj := mutual_exclusion reached hi hj
  wellFormed _ _ reached _ _ _ step := wellFormed reached step
  quiescent _ _ reached _ inactive := quiescent reached inactive
  entryProgress U P classes r fair k trying clear := by
    have processFair := processFair_of_partition classes fair.2
    by_cases hn : 2 ≤ n
    · exact entryProgress_large hn fair.1 processFair trying clear
    · obtain ⟨i, waiting⟩ := trying
      obtain ⟨l, le, t, output⟩ := entryService_small (by omega) fair.1 processFair k i waiting
      exact ⟨l, le, i, t, output⟩
  exitProgress U P classes r fair k exiting := by
    obtain ⟨i, waiting⟩ := exiting
    obtain ⟨l, le, t, output⟩ :=
      executive_exit_service fair.1 (processFair_of_partition classes fair.2) k i waiting
    exact ⟨l, le, i, t, output⟩

end DistributedAlgorithms.MutualExclusion.ExecutiveME

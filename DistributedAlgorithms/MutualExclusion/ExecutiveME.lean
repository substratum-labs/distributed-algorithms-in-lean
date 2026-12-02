import DistributedAlgorithms.MutualExclusion.ExecutiveME.BufferService

/-! Lynch, *Distributed Algorithms*, §10.9.3, pp. 319–320, Theorem 10.43. -/

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

private theorem noSweep_snapshot {l : Nat}
    (quiet : ∀ j, ¬ (pcAt (r.stateAt l) j).isSweeping) :
    NoSweep (snapshot (r.stateAt l)) := by
  intro j
  exact ⟨fun h => quiet j (.inl h), fun h => quiet j (.inr (.inl h)),
    fun h => quiet j (.inr (.inr h))⟩

private theorem bufferAdvance (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r) :
    BufferAdvance r := by
  intro k i buffered quiet
  by_contra denied
  have waits : ∀ l ≥ k, pcAt (r.stateAt l) i = .buf := by
    intro l kl
    by_contra left
    exact denied (bufferEventually_of_transition fair.1 kl buffered left)
  have trying : ∀ l ≥ k, At r l i = .trying := by
    intro l kl
    exact (regionAligned_reachable (fair.1.reachable_at l) i).trans
      (congrArg PC.region (waits l kl))
  let S (l : Nat) := snapshot (r.stateAt l)
  refine no_persistent_buf_of_noSweep_infinitely_many_grants hn S
    (fun l _ => snapshot_path fair.1 l) (fun l _ => snapshot_next fair.1 l)
    waits (fun l kl => noSweep_snapshot (quiet l kl)) ?_
  intro m km
  obtain ⟨l,ml,grant⟩ :=
    grants_during_persistent_try (executive_solves n) classes fair returns trying m km
  exact ⟨l,ml,snapshot_grant fair.1 grant⟩

private theorem bufferedNoIdle (hn : 2 ≤ n) (run : r.IsExecution (closed (machine n) U)) :
    BufferedNoIdle r := by
  intro l i buffered quiet
  have reach := snapshot_path run l
  exact cell_ne_idle_of_buf_noSweep (phase_localSteps reach) (globalShape_localSteps reach)
    (congrArg Balance.buf (globalBal_localSteps hn reach)) (noSweep_snapshot quiet) buffered

private theorem drainPersistence (hn : 2 ≤ n) (run : r.IsExecution (closed (machine n) U)) :
    DrainPersistence r := by
  intro a b ab i j draining window
  let S (l : Nat) := snapshot (r.stateAt l)
  exact draining_persists_interval hn S (k := a) (stop := b) (t := a) (i := i) (o := j)
    (fun l _ _ => snapshot_path run l) (fun l _ _ => snapshot_next run l)
    (fun l al lb => (window l al lb).1) (fun l al lb => noSweep_snapshot (window l al lb).2)
    (Nat.le_refl a) ab draining b ab (Nat.le_refl b)

/-- ExecutiveME solves mutual exclusion with cyclic users and weak process-task
fairness. Every exit is served, and every entry is served when critical-section
holders eventually return. The single shared RMW cell has exactly
`n / 2 + 13` values, where division on natural numbers rounds down. -/
theorem theorem_10_43 (n : Nat) :
    Solves (machine n) ∧
    (∀ U (P : TaskPartition (closed (machine n) U)), ProcessTasks P → LockoutFree P) ∧
    @Fintype.card ((signature n).Value .cell) (instFintypeCellVal n) = n / 2 + 13 := by
  refine ⟨executive_solves n, ?_, cellVal_card_eq_div n⟩
  intro U P classes r fair
  have processFair := processFair_of_partition classes fair.2
  refine ⟨?_, executive_exit_service fair.1 processFair⟩
  intro returns
  by_cases hn : 2 ≤ n
  · exact executiveEntryService_large hn classes fair returns (bufferAdvance hn classes fair returns)
      (bufferedNoIdle hn fair.1) (drainPersistence hn fair.1)
  · exact entryService_small (by omega) fair.1 processFair

#print axioms theorem_10_43

end DistributedAlgorithms.MutualExclusion.ExecutiveME

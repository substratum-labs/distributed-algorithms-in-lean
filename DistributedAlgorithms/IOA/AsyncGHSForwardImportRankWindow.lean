import DistributedAlgorithms.IOA.AsyncGHSEarlyRelayProbeOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Between its physical Connect and the first completion, the relay
sender's completed rank is fixed. A relay in that window installs
the same level as the Connect, unless a local decrease has occurred. -/
theorem preconnection_relay_has_constant_rank_or_installed_drop
    (run : r.IsExecution (network W.toLinks))
    {e h stage anchor observed core} (entry : FirstCoreEntryAcrossCut W r e anchor observed core)
    (join : CertifiedOverlapConnect W r (W.reverse e) h)
    {state input tail}
    (handled : r.events.get? stage = some (.internal (W.target e) (),state))
    (head : (r.stateAt stage (.inl (W.target e))).inbox =
      (input,.initiate entry.level core entry.mode) :: tail)
    (stagedAfter : join.sendAt < stage) (stagedBefore : stage < h)
    (upper : ∀ k ≤ h,
      (r.stateAt k (.inl (W.target e))).level ≤ completedLevels W r k (W.target e)) :
    (∀ k, join.sendAt ≤ k → k ≤ h → completedLevels W r k (W.target e) = join.tag) ∧
    entry.level ≤ join.tag ∧
    ((entry.level = join.tag ∧ ∀ k, join.sendAt ≤ k → k ≤ stage+1 →
      (r.stateAt k (.inl (W.target e))).level = join.tag) ∨
      ∃ k, join.sendAt ≤ k ∧ k ≤ stage ∧
        (r.stateAt (k+1) (.inl (W.target e))).level < (r.stateAt k (.inl (W.target e))).level) := by
  have rankAtSend := join.sendRank
  have rankAtCut := join.serviceRank
  rw [W.source_reverse] at rankAtSend rankAtCut
  have constant k (start : join.sendAt ≤ k) (finish : k ≤ h) :
      completedLevels W r k (W.target e) = join.tag :=
    le_antisymm ((completedLevels_mono W finish _).trans rankAtCut.symm.le)
      (rankAtSend.le.trans (completedLevels_mono W start _))
  have post : r.stateAt (stage+1) = state := by simp only [Path.stateAt,handled]
  have installed : (r.stateAt (stage+1) (.inl (W.target e))).level = entry.level := by
    rw [post,service_head_effect run.2 handled head,dispatch_initiate_sets_level]
  have atInstall : entry.level ≤ join.tag := by
    rw [← installed,← constant (stage+1) (stagedAfter.le.trans (Nat.le_succ _)) stagedBefore]
    exact upper (stage+1) stagedBefore
  refine ⟨constant,atInstall,?_⟩
  by_cases drop : ∃ k, join.sendAt ≤ k ∧ k ≤ stage ∧
      (r.stateAt (k+1) (.inl (W.target e))).level < (r.stateAt k (.inl (W.target e))).level
  · exact Or.inr drop
  · have starts := sent_connect_advertises_level run join.sent
    rw [W.source_reverse] at starts
    have lower k (start : join.sendAt ≤ k) (finish : k ≤ stage+1) :
        join.tag ≤ (r.stateAt k (.inl (W.target e))).level := by
      induction start with
      | refl => exact starts.le
      | @step j earlier ih =>
        have jBefore : j ≤ stage := Nat.le_of_succ_le_succ finish
        exact (ih (jBefore.trans (Nat.le_succ _))).trans
          (Nat.le_of_not_gt (fun smaller => drop ⟨j,earlier,jBefore,smaller⟩))
    have fixed k (start : join.sendAt ≤ k) (finish : k ≤ stage+1) :
        (r.stateAt k (.inl (W.target e))).level = join.tag := by
      have preCut := finish.trans (show stage+1 ≤ h from stagedBefore)
      exact le_antisymm ((upper k preCut).trans (constant k start preCut).le) (lower k start finish)
    exact Or.inl ⟨installed ▸ fixed (stage+1) (stagedAfter.le.trans (Nat.le_succ _)) le_rfl, fixed⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSProbeRankWindow

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The eventual recipient already belongs to a component supporting the
incoming level at the wave's last physical send. The settled message
carries the sender's current level across an already completed link. -/
theorem SettledProbeCoreEntry.incoming_level_le_rank_at_wave_send
    (run : r.IsExecution (network W.toLinks))
    {i k core} (entry : SettledProbeCoreEntry W.toLinks r i k core)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    entry.level ≤ completedLevels W r entry.sendAt i := by
  let out := W.reverse entry.input
  have prior := entry.beforeDelivery.trans entry.beforeInstallation
  have target : W.target out = i :=
    (W.target_reverse entry.input).trans entry.inputOwner
  have level : (r.stateAt entry.sendAt (.inl (W.source out))).level = entry.level :=
    sent_settled_initiate_has_sender_level run entry.sent
  have linked : (CompletedJoinGraph W r entry.sendAt).Adj (W.source out) (W.target out) :=
    (earlier entry.sendAt prior).completedInitiate out entry.level core .settled entry.afterSend entry.sent
  have same := completedLevels_eq_of_reachable W linked.reachable
  rw [target] at same
  exact level.symm.trans_le (((earlier entry.sendAt prior).upper (W.source out)).trans_eq same)

/-- A rise above the Test tag localizes the first threshold crossing
strictly between the Test send and the last physical Initiate send,
unless the logical rank already exceeded the tag at the Test send. -/
theorem SettledProbeCoreEntry.rising_wave_has_earlier_probe_rank_crossing
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag old core t}
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core)
    (sent : r.events.get? a = some (.send e (.test tag (some old)),t))
    (ak : a < k) (rise : tag < entry.level)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    tag < completedLevels W r a (W.source e) ∨
      ∃ crossing : ProbeRankCrossing W r e a k tag, crossing.service < entry.sendAt := by
  have reachesAtSend := rise.trans_le (entry.incoming_level_le_rank_at_wave_send run earlier)
  have sendBefore := entry.beforeDelivery.trans entry.beforeInstallation
  have reachesAtInstall :=
    reachesAtSend.trans_le (completedLevels_mono W (r := r) sendBefore.le (W.source e))
  rcases sent_test_rank_lag_has_first_crossing run distinct onePort sent ak reachesAtInstall forest earlier with
    initial | ⟨⟨crossing⟩⟩
  · exact Or.inl initial
  · refine Or.inr ⟨crossing, ?_⟩
    have sendAfterTest : a < entry.sendAt := by
      by_contra! reverse
      have initial := reachesAtSend.trans_le (completedLevels_mono W (r := r) reverse (W.source e))
      rw [crossing.priorRank a le_rfl crossing.afterSend.le] at initial
      exact Nat.lt_irrefl tag initial
    by_contra! late
    rw [crossing.priorRank entry.sendAt sendAfterTest.le late] at reachesAtSend
    exact Nat.lt_irrefl tag reachesAtSend


end DistributedAlgorithms.GHS.Protocol


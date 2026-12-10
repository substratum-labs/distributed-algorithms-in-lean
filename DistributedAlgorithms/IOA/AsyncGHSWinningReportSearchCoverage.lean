import DistributedAlgorithms.IOA.AsyncGHSNonsearchingEpochReport

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A winning comparison after a searching installation has already
sent its own Report in that same installation epoch. The comparison
handler's empty outbox forces the staged Report to have drained. -/
theorem WinningParentReportAt.searching_epoch_has_prior_report
    (run : r.IsExecution (network G)) {k p}
    (winner : WinningParentReportAt r (G.source p) k)
    (installed : ParentInstallation G r k p) (searching : installed.mode = .searching) :
    ∃ a < k, installed.installation < a ∧ ∃ q value t, G.source q = G.source p ∧
      r.events.get? a = some (.send q (.report value),t) ∧
      ReportReturnPath G r (G.source p) a (G.source p) k := by
  obtain ⟨_,_,_,_,event,_,_,ready,_⟩ := winner
  exact installed.searching_epoch_has_prior_report_at_ready_handler run searching event ready

/-- For the winning node itself, the exact earlier Report in its
searching epoch provides an accepted probe for any nonpending local
port that leaves the later completed component. -/
theorem WinningParentReportAt.searching_epoch_covers_local_completed_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {k p q m}
    (winner : WinningParentReportAt r (W.source p) k)
    (installed : ParentInstallation W.toLinks r k p) (searching : installed.mode = .searching)
    (owner : W.source q = W.source p) (observed : k ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt m) q ∨
      ∃ b < k, ∃ e, ∃ _exchange : AcceptExchange W.toLinks r b (W.source q) e,
        W.weight e ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight e) (W.source p) k := by
  rcases outgoing_completed_port_basic_or_pending W run distinct linked crossing with basic | pending
  · obtain ⟨a,ak,installedBefore,e,value,t,source,sent,path⟩ :=
      winner.searching_epoch_has_prior_report run installed searching
    have earlierBasic : (r.stateAt a (.inl (W.source p))).status q = .basic := by
      rw [owner] at basic
      by_contra earlier
      exact nonbasic_persists run.2 (ak.le.trans observed) earlier basic
    obtain ⟨u,_,_,_,_,installation,_⟩ := installed.actual
    have headAtInstall := (inbox_occurrences_erase W.toLinks run (W.source p) installed.installation).symm
    rw [installed.installedHead,searching,List.map_cons] at headAtInstall
    have ready := (sent_report_has_ready_minimum run sent).2.2.1
    rw [source] at ready
    obtain ⟨b,p',_,ba,exchange,weight,contributed⟩ := searching_epoch_empty_slot_covers_basic
      run installation headAtInstall installedBefore (fun h jh ha => installed.epoch h jh (ha.trans ak))
      ready owner earlierBasic
    exact Or.inr ⟨b,ba.trans ak,p',by simpa only [owner] using exchange,weight,
      path.contribution run contributed⟩
  · exact Or.inl pending

/-- In the numerical winning-route case, a strictly lighter local
exit at the winner must already carry a pending Connect if the winner's
last installation was searching. -/
theorem WinningParentReportAt.lighter_local_exit_requires_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {k p q m e}
    (winner : WinningParentReportAt r (W.source p) k)
    (installed : ParentInstallation W.toLinks r k p) (searching : installed.mode = .searching)
    (owner : W.source q = W.source p) (observed : k ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q))
    (lighter : W.weight q < W.weight e)
    (selected : candidateWeight (some (W.weight e)) ≤
      candidateWeight (r.stateAt k (.inl (W.source p))).bestWeight) :
    PendingJoin W.toLinks (r.stateAt m) q := by
  rcases winner.searching_epoch_covers_local_completed_exit run distinct installed searching
    owner observed linked crossing with pending | ⟨_,_,probe,_,bound,contributed⟩
  · exact pending
  · have leProbe : W.weight e ≤ W.weight probe :=
      WithTop.coe_le_coe.mp (selected.trans (contributed.minimum_le run))
    exact (Nat.not_le_of_gt lighter (leProbe.trans bound)).elim


end DistributedAlgorithms.GHS.Protocol


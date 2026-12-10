import DistributedAlgorithms.IOA.AsyncGHSSearchCoverage
import DistributedAlgorithms.IOA.AsyncGHSReportBalance

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The actual debit of a counted request carries the child's bound on
a remaining Basic port. The receiver need only retain its minimum from
the debit onward. -/
theorem CountedDebitOrigin.child_basic_contribution
    {m i a e q l f u d} (origin : CountedDebitOrigin G r i d)
    (run : r.IsExecution (network G)) (originAt : origin.epoch.requestSend = a)
    (sent : r.events.get? a = some (.send e (.initiate l f .searching),u))
    (dn : d < m) (owner : G.source q = G.target e)
    (basic : (r.stateAt m (.inl (G.target e))).status q = .basic)
    (retained : NoInstallation r i (d+1) m) :
    ∃ j p, a < j ∧ j < m ∧ ∃ _probe : AcceptExchange G r j (G.target e) p,
      G.weight p ≤ G.weight q ∧ ReportContribution G r (G.weight p) i m := by
  have same := origin.epoch.sendEvent
  rw [originAt,sent] at same
  simp only [Option.some.injEq, Prod.mk.injEq, PointToPoint.Action.send.injEq,
    Packet.initiate.injEq] at same
  obtain ⟨⟨port,_,_,mode⟩,_⟩ := same
  have owner' : G.source q = G.target origin.debit.port := by rw [← port]; exact owner
  have ready := (sent_report_has_ready_minimum run origin.debit.sendEvent).2.2.1
  rw [G.source_reverse] at ready
  have earlier := origin.debit.sendBeforeDelivery.trans origin.debit.deliveryBeforeService
  have basic' : (r.stateAt origin.debit.sentAt (.inl (G.target origin.debit.port))).status q = .basic := by
    rw [← port]
    by_contra nonbasic
    exact nonbasic_persists run.2 (earlier.trans dn).le nonbasic basic
  have erased := inbox_occurrences_erase G run (G.target origin.debit.port) origin.epoch.installation
  rw [origin.epoch.installationHead,← mode] at erased
  obtain ⟨j,p,after,prior,probe,bound,contribution⟩ :=
    searching_epoch_empty_slot_covers_basic run origin.epoch.installationEvent erased.symm
      origin.epoch.beforeReport origin.epoch.stable ready owner' basic'
  have installedAfter := origin.epoch.beforeDelivery.trans origin.epoch.beforeInstallation
  rw [originAt] at installedAfter
  refine ⟨j,p,installedAfter.trans after,prior.trans (earlier.trans dn),?_,bound,?_⟩
  · simpa only [← port] using probe
  · exact .hold (origin.debit.forwards_contribution run contribution) dn retained

/-- At a zero report counter, a counted searching request can contribute
the bound from its child's remaining Basic port. The child is identified by
the actual Initiate send and matching Report debit. The debit's epoch witness
rules out a new child installation before its Report send. The parent must
retain its minimum after processing that Report. -/
theorem counted_child_covers_basic_port_at_zero
    (run : r.IsExecution (network G)) {n i a e q l f u}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor j, j < n → ChildReportDebit r actor j →
      Nonempty (CountedDebitOrigin G r actor j))
    (zero : (r.stateAt n (.inl i)).reportsDue = 0)
    (sent : r.events.get? a = some (.send e (.initiate l f .searching),u))
    (sender : G.source e = i) (level : l = (r.stateAt a (.inl i)).level)
    (before : a < n) (owner : G.source q = G.target e)
    (basic : (r.stateAt n (.inl (G.target e))).status q = .basic)
    (retained : NoInstallation r i (a+1) n) :
    ∃ j p, a < j ∧ j < n ∧ ∃ _probe : AcceptExchange G r j (G.target e) p,
      G.weight p ≤ G.weight q ∧ ReportContribution G r (G.weight p) i n := by
  obtain ⟨d,dn,origin,originAt⟩ :=
    counted_request_has_debit_at_zero run counts origins zero ⟨e,l,f,u,sent,sender,level⟩ before
  have debitAfter := origin.before
  rw [originAt] at debitAfter
  exact origin.child_basic_contribution run originAt sent dn owner basic
    (fun k start => retained k ((Nat.succ_le_succ debitAfter.le).trans start))


end DistributedAlgorithms.GHS.Protocol


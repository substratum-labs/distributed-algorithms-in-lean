import DistributedAlgorithms.IOA.AsyncGHSPendingCompletedExit
import DistributedAlgorithms.IOA.AsyncGHSCountedReportCoverage
import DistributedAlgorithms.IOA.AsyncGHSInheritedProbeAge

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The route by which a value at a child's physical Report send
can reach a later snapshot. Each hop is a concrete matching debit
and a receiver interval without an installation reset. -/
inductive ReportReturnPath (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) : Node → Nat → Node → Nat → Prop
  | refl (i n) : ReportReturnPath G r i n i n
  | hold {x a i b n} (previous : ReportReturnPath G r x a i b)
      (ordered : b ≤ n) (retained : NoInstallation r i b n) :
      ReportReturnPath G r x a i n
  | debit {x a i k n} (report : ReportDebitOccurrence G r i k)
      (previous : ReportReturnPath G r x a (G.target report.port) report.sentAt)
      (earlier : k < n) (retained : NoInstallation r i (k+1) n) :
      ReportReturnPath G r x a i n

theorem ReportReturnPath.ordered {x a i n} (path : ReportReturnPath G r x a i n) :
    a ≤ n := by
  induction path with
  | refl => exact le_rfl
  | hold _ ordered _ previous => exact previous.trans ordered
  | debit report _ earlier _ previous =>
    exact previous.trans (report.sendBeforeDelivery.trans (report.deliveryBeforeService.trans earlier)).le

theorem ReportReturnPath.trans {x a y b z c}
    (first : ReportReturnPath G r x a y b) (second : ReportReturnPath G r y b z c) :
    ReportReturnPath G r x a z c := by
  induction second with
  | refl => exact first
  | hold _ ordered retained combine => exact .hold combine ordered retained
  | debit report _ earlier retained combine =>
    exact .debit report combine earlier retained

theorem ReportReturnPath.contribution
    (run : r.IsExecution (network G)) {x a i n value}
    (path : ReportReturnPath G r x a i n)
    (localValue : ReportContribution G r value x a) : ReportContribution G r value i n := by
  induction path with
  | refl => exact localValue
  | hold _ ordered retained contributed => exact .hold contributed ordered retained
  | debit report _ earlier retained contributed =>
    exact .hold (report.forwards_contribution run contributed) earlier retained

/-- A counted request at a zero-counter Report snapshot adds an exact
hop to a return path. The actual child and its physical Report send
are recovered from the request and matched debit. -/
theorem ReportReturnPath.prepend_counted_request
    (run : r.IsExecution (network G)) {i n root m a e l f u}
    (path : ReportReturnPath G r i n root m)
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor j, j < n → ChildReportDebit r actor j →
      Nonempty (CountedDebitOrigin G r actor j))
    (zero : (r.stateAt n (.inl i)).reportsDue = 0)
    (sent : r.events.get? a = some (.send e (.initiate l f .searching),u))
    (sender : G.source e = i) (level : l = (r.stateAt a (.inl i)).level)
    (before : a < n) (retained : NoInstallation r i (a+1) n) :
    ∃ d < n, ∃ origin : CountedDebitOrigin G r i d, origin.epoch.requestSend = a ∧
      ReportReturnPath G r (G.target e) origin.debit.sentAt root m := by
  obtain ⟨d,dn,origin,originAt⟩ :=
    counted_request_has_debit_at_zero run counts origins zero ⟨e,l,f,u,sent,sender,level⟩ before
  have same := origin.epoch.sendEvent
  rw [originAt,sent] at same
  simp only [Option.some.injEq,Prod.mk.injEq,PointToPoint.Action.send.injEq,
    Packet.initiate.injEq] at same
  obtain ⟨⟨port,_,_,_⟩,_⟩ := same
  have ad := origin.before
  rw [originAt] at ad
  have childPath : ReportReturnPath G r (G.target origin.debit.port) origin.debit.sentAt i n :=
    .debit origin.debit (.refl _ _) dn
      (fun k start => retained k ((Nat.succ_le_succ ad.le).trans start))
  refine ⟨d,dn,origin,originAt,?_⟩
  rw [port]
  exact childPath.trans path

/-- A returned report from a searching installation covers every
completed-cut port at its sender with no pending Connect at the
cut observation. The value follows the actual debit path. -/
theorem ReportReturnPath.searching_report_covers_completed_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {n e q value t root k m}
    (path : ReportReturnPath W.toLinks r (W.source e) n root k)
    (sent : r.events.get? n = some (.send e (.report value),t))
    (installed : ParentInstallation W.toLinks r n e) (searching : installed.mode = .searching)
    (owner : W.source q = W.source e) (observed : k ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt m) q ∨
      ∃ b < n, ∃ p, ∃ _exchange : AcceptExchange W.toLinks r b (W.source q) p,
        W.weight p ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight p) root k := by
  rcases outgoing_completed_port_basic_or_pending W run distinct linked crossing with basic | pending
  · have earlierBasic : (r.stateAt n (.inl (W.source e))).status q = .basic := by
      rw [owner] at basic
      by_contra earlier
      exact nonbasic_persists run.2 (path.ordered.trans observed) earlier basic
    obtain ⟨b,p,_,bn,probe,weight,contribution⟩ :=
      searching_report_covers_basic_port run sent installed searching owner earlierBasic
    exact Or.inr ⟨b,bn,p,by simpa only [owner] using probe,weight,path.contribution run contribution⟩
  · exact Or.inl pending

/-- The same completed-cut coverage holds when the latest settled
installation inherited a live probe which was discharged before the
physical child Report. -/
theorem ReportReturnPath.inherited_report_covers_completed_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {i d} {debit : ReportDebitOccurrence W.toLinks r i d}
    (epoch : DebitRequestEpoch debit) {q p root k m}
    (path : ReportReturnPath W.toLinks r (W.target debit.port) debit.sentAt root k)
    (settled : epoch.mode = .settled)
    (inherited : (r.stateAt epoch.installation (.inl (W.target debit.port))).testing = some p)
    (owner : W.source q = W.target debit.port) (observed : k ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt m) q ∨
      ∃ b < debit.sentAt, ∃ p, ∃ _exchange : AcceptExchange W.toLinks r b (W.source q) p,
        W.weight p ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight p) root k := by
  rcases outgoing_completed_port_basic_or_pending W run distinct linked crossing with basic | pending
  · have earlierBasic : (r.stateAt debit.sentAt (.inl (W.target debit.port))).status q = .basic := by
      rw [owner] at basic
      by_contra earlier
      exact nonbasic_persists run.2 (path.ordered.trans observed) earlier basic
    obtain ⟨b,q',_,bn,probe,weight,contribution⟩ :=
      epoch.settled_report_with_inherited_probe_covers_basic run settled inherited owner earlierBasic
    exact Or.inr ⟨b,bn,q',by simpa only [owner] using probe,weight,path.contribution run contribution⟩
  · exact Or.inl pending

/-- A lighter port cannot remain unaccounted for when its owner's
actual searching Report returns to either snapshot of the winning
comparison. It must already have a pending request at staging. -/
theorem lighter_completed_exit_with_searching_return_path_is_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {n e q value t root k peer a m selected}
    (sent : r.events.get? n = some (.send e (.report value),t))
    (installed : ParentInstallation W.toLinks r n e) (searching : installed.mode = .searching)
    (owner : W.source q = W.source e) (rootObserved : k ≤ m) (peerObserved : a ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q))
    (lighter : W.weight q < W.weight selected)
    (candidate : candidateWeight (some (W.weight selected)) ≤
      candidateWeight (r.stateAt k (.inl root)).bestWeight)
    (wins : candidateWeight (r.stateAt k (.inl root)).bestWeight <
      candidateWeight (r.stateAt a (.inl peer)).bestWeight)
    (returned : ReportReturnPath W.toLinks r (W.source e) n root k ∨
      ReportReturnPath W.toLinks r (W.source e) n peer a) :
    PendingJoin W.toLinks (r.stateAt m) q := by
  have covers {i b} (path : ReportReturnPath W.toLinks r (W.source e) n i b)
      (observed : b ≤ m) (bound : candidateWeight (some (W.weight selected)) ≤
        candidateWeight (r.stateAt b (.inl i)).bestWeight) :
      PendingJoin W.toLinks (r.stateAt m) q := by
    rcases path.searching_report_covers_completed_exit run distinct sent installed searching owner
      observed linked crossing with pending | ⟨_,_,p,_,weight,contributed⟩
    · exact pending
    · have selectedToProbe : W.weight selected ≤ W.weight p :=
        WithTop.coe_le_coe.mp (bound.trans (contributed.minimum_le run))
      exact (Nat.not_le_of_gt lighter (selectedToProbe.trans weight)).elim
  rcases returned with localPath | peerPath
  · exact covers localPath rootObserved candidate
  · exact covers peerPath peerObserved (candidate.trans wins.le)


end DistributedAlgorithms.GHS.Protocol


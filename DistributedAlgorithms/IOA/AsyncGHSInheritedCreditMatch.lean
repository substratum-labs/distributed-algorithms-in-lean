import DistributedAlgorithms.IOA.AsyncGHSSettledDebitWindow
import DistributedAlgorithms.IOA.AsyncGHSCountedReportCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The parent installed by the carried Initiate is still the peer's
parent at each boundary in the interior of that installation epoch. -/
private theorem DebitRequestEpoch.parent_during_epoch
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {k : Nat}
    (after : epoch.installation < k) (before : k ≤ debit.sentAt) :
    (r.stateAt k (.inl (G.target debit.port))).parent = some (G.reverse debit.port) := by
  have head := (inbox_occurrences_erase G run (G.target debit.port) epoch.installation).symm
  rw [epoch.installationHead,List.map_cons] at head
  have post : r.stateAt (epoch.installation+1) = epoch.installedState := by
    simp only [Path.stateAt,epoch.installationEvent]
  have retained := (metadata_preserved_without_installation run after
    (fun j start finish => epoch.stable j start (finish.trans_le before))).2.2
  rw [retained,post,service_head_effect run.2 epoch.installationEvent head]
  exact dispatch_initiate_sets_parent ..

/-- Before a settled epoch's physical Report, each inherited unanswered
counted request has an exact nonparent debit in that epoch, and every
such debit answers one of those inherited requests. The debit must use
a port different from the newly installed parent. -/
theorem DebitRequestEpoch.inherited_counted_request_iff_exact_return
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    (counts : ∀ k < debit.sentAt, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor j, j < debit.sentAt → ChildReportDebit r actor j →
      Nonempty (CountedDebitOrigin G r actor j)) {a : Nat} :
    (a < epoch.installation ∧ CountedSearchSend (G := G) r (G.target debit.port) a ∧
      ∀ j < epoch.installation,
        ∀ (prior : ReportDebitOccurrence G r (G.target debit.port) j) (request : DebitRequestEpoch prior),
          request.requestSend ≠ a) ↔
    ∃ k, epoch.installation < k ∧ k < debit.sentAt ∧
      ∃ answer : CountedDebitOrigin G r (G.target debit.port) k,
        answer.epoch.requestSend = a ∧ answer.debit.port ≠ G.reverse debit.port := by
  have noEarlierMatch {k : Nat} (before : k < debit.sentAt)
      (answer : CountedDebitOrigin G r (G.target debit.port) k) {j : Nat} (earlier : j < k)
      (prior : ReportDebitOccurrence G r (G.target debit.port) j) (request : DebitRequestEpoch prior) :
      request.requestSend ≠ answer.epoch.requestSend := by
    intro repeats
    obtain ⟨c,past,actor,zero,⟨observed⟩⟩ :=
      repeated_request_debit_requires_earlier_zero_debit run earlier prior answer.debit request
        answer.epoch repeats (fun h previous => counts h (previous.trans before))
    have erased := inbox_occurrences_erase G run actor c
    rw [observed.head,List.map_cons] at erased
    have actual : ChildReportDebit r actor c := ⟨_,_,_,_,observed.serviceEvent,erased.symm,observed.nonparent⟩
    have cn := past.trans before
    have positive := counted_origins_exclude_zero_debit run (fun h older => counts h (older.trans cn))
      (fun x h previous => origins x h (previous.trans_lt cn)) actual
    exact (Nat.ne_of_gt positive) zero
  constructor
  · rintro ⟨before,sent,unanswered⟩
    have ready := sent_report_has_ready_minimum run debit.sendEvent
    dsimp only at ready
    rw [G.source_reverse] at ready
    obtain ⟨k,prior,answer,same⟩ := counted_request_has_debit_at_zero run counts origins ready.2.1
      sent (before.trans epoch.beforeReport)
    have later : epoch.installation < k := by
      rcases lt_trichotomy epoch.installation k with later | equal | earlier
      · exact later
      · have heads := congrArg (inboxOccurrences G r (G.target debit.port)) equal
        have sameHead := epoch.installationHead.symm.trans (heads.trans answer.debit.head)
        have conflict := congrArg (fun entry : Nat × (Port × Packet) => entry.2.2)
          (List.cons.inj sameHead).1
        cases conflict
      · exact (unanswered k earlier answer.debit answer.epoch same).elim
    have parent := epoch.parent_during_epoch run later prior.le
    exact ⟨k,later,prior,answer,same,fun equal => answer.debit.nonparent (parent.trans (congrArg some equal).symm)⟩
  · rintro ⟨k,after,before,answer,rfl,_⟩
    have sent := answer.counted
    have prior := answer.before.trans before
    have earlier : answer.epoch.requestSend < epoch.installation := by
      by_contra! late
      exact epoch.no_counted_send_after_settled_installation run settled late prior sent
    exact ⟨earlier,sent,fun j past debit request => noEarlierMatch before answer
      (past.trans after) debit request⟩

/-- An inherited, unanswered child request can contribute a Basic-edge
bound to the parent's physical settled Report even though the parent
installed a new tag after sending the request. -/
theorem DebitRequestEpoch.settled_report_covers_inherited_child_basic_port
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    (counts : ∀ k < debit.sentAt, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor j, j < debit.sentAt → ChildReportDebit r actor j →
      Nonempty (CountedDebitOrigin G r actor j))
    {a e q l f u} (earlier : a < epoch.installation)
    (sent : r.events.get? a = some (.send e (.initiate l f .searching),u))
    (source : G.source e = G.target debit.port)
    (level : l = (r.stateAt a (.inl (G.target debit.port))).level)
    (unanswered : ∀ j < epoch.installation,
      ∀ (prior : ReportDebitOccurrence G r (G.target debit.port) j) (request : DebitRequestEpoch prior),
        request.requestSend ≠ a)
    (owner : G.source q = G.target e)
    (basic : (r.stateAt debit.sentAt (.inl (G.target e))).status q = .basic) :
    ∃ j p, a < j ∧ j < debit.sentAt ∧
      ∃ _probe : AcceptExchange G r j (G.target e) p,
        G.weight p ≤ G.weight q ∧
        ReportContribution G r (G.weight p) (G.target debit.port) debit.sentAt := by
  obtain ⟨k,after,before,answer,same,_⟩ :=
    (epoch.inherited_counted_request_iff_exact_return run settled counts origins).mp
      ⟨earlier,⟨e,l,f,u,sent,source,level⟩,unanswered⟩
  exact answer.child_basic_contribution run same sent before owner basic
    (fun j first last => epoch.stable j ((Nat.succ_le_succ after.le).trans first) last)


end DistributedAlgorithms.GHS.Protocol


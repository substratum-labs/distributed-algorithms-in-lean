import DistributedAlgorithms.IOA.AsyncGHSReportReopen

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- The exact installation epoch associated with the physical Report
send that supplies a debit. -/
structure DebitRequestEpoch {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)} {i n}
    (debit : ReportDebitOccurrence G r i n) where
  requestSend : Nat
  requestDelivery : Nat
  installation : Nat
  level : Nat
  core : Nat
  mode : Mode
  sendState : Config Node Port
  deliveryState : Config Node Port
  installedState : Config Node Port
  installationLabels : List (Nat × (Port × Packet))
  beforeDelivery : requestSend < requestDelivery
  beforeInstallation : requestDelivery < installation
  beforeReport : installation < debit.sentAt
  sendEvent : r.events.get? requestSend =
    some (.send debit.port (.initiate level core mode),sendState)
  deliveryEvent : r.events.get? requestDelivery =
    some (.receive debit.port (.initiate level core mode),deliveryState)
  matchOrdinal : WireOccurrenceMatch r debit.port requestSend requestDelivery
  installationEvent : r.events.get? installation =
    some (.internal (G.target debit.port) (),installedState)
  installationHead : inboxOccurrences G r (G.target debit.port) installation =
    (requestDelivery,G.reverse debit.port,.initiate level core mode) :: installationLabels
  stable : NoInstallation r (G.target debit.port) (installation+1) debit.sentAt

/-- A debit's exact Report send determines the peer's latest
installation and the physical request that supplied its head. -/
theorem ReportDebitOccurrence.has_request_epoch
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)} {i n}
    (debit : ReportDebitOccurrence G r i n) (run : r.IsExecution (network G)) :
    Nonempty (DebitRequestEpoch debit) := by
  have erased := inbox_occurrences_erase G run i n
  rw [debit.head,List.map_cons] at erased
  obtain ⟨a,d,j,b,h,l,f,mode,s,t,u,v,z,labels,reportLabels,sentFirst,requestReceived,installed,
    sentBefore,receivedBefore,reportHead,reportReceived,reportSent,service,initHead,initReceived,
    initSent,stable,level,core,reportRank,initRank⟩ := report_head_has_exact_parent_request run erased.symm
  have dEq : d = debit.deliveredAt :=
    congrArg Prod.fst (List.cons.inj (reportHead.symm.trans debit.head)).1
  rw [dEq] at reportRank
  have aEq := wire_occurrence_send_unique reportSent debit.sendEvent reportRank debit.matchOrdinal
  rw [aEq] at installed stable
  exact ⟨⟨b,h,j,l,f,mode,v,z,u,labels,sentFirst,requestReceived,installed,initSent,initReceived,initRank,service,initHead,stable⟩⟩

/-- Two debits charged to the same exact physical request would force
a strictly earlier nonparent debit at zero outstanding requests at
the answering peer, assuming probe accounting up to the observations. -/
theorem repeated_request_debit_requires_earlier_zero_debit
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)} {i n m}
    (run : r.IsExecution (network G)) (earlier : n < m)
    (first : ReportDebitOccurrence G r i n)
    (second : ReportDebitOccurrence G r i m)
    (x : DebitRequestEpoch first) (y : DebitRequestEpoch second)
    (request : x.requestSend = y.requestSend)
    (counts : ∀ k < m, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ k < m, ∃ receiver,
      (r.stateAt k (.inl receiver)).reportsDue = 0 ∧
      Nonempty (ReportDebitOccurrence G r receiver k) := by
  have sentEq := x.sendEvent.symm.trans (request ▸ y.sendEvent)
  have sendAction := congrArg Prod.fst (Option.some.inj sentEq)
  obtain ⟨port,tag⟩ := PointToPoint.Action.send.inj sendAction
  obtain ⟨level,core,mode⟩ := Packet.initiate.inj tag
  have yRecv := y.deliveryEvent
  have yOrdinal := y.matchOrdinal
  have yService := y.installationEvent
  have yHead := y.installationHead
  rw [← port,← level,← core,← mode] at yRecv
  rw [← port,← request] at yOrdinal
  rw [← port] at yService
  rw [← port,← level,← core,← mode] at yHead
  have common := request_send_has_unique_installation run x.deliveryEvent yRecv
    x.matchOrdinal yOrdinal x.installationEvent yService x.installationHead yHead
  have sentDifferent := first.distinct_send run earlier second
  have senderEq : G.source (G.reverse second.port) = G.source (G.reverse first.port) := by rw [port]
  have firstBefore : first.sentAt < m :=
    first.sendBeforeDelivery.trans (first.deliveryBeforeService.trans earlier)
  have secondBefore : second.sentAt < m := second.sendBeforeDelivery.trans second.deliveryBeforeService
  rcases lt_trichotomy first.sentAt second.sentAt with forward | equal | backward
  · have quiet : NoInstallation r (G.source (G.reverse first.port)) (first.sentAt+1) second.sentAt := by
      rw [G.source_reverse,port]
      intro k after finish t p l f mode tail event head
      exact y.stable k (by rw [← common]; exact (Nat.succ_le_succ x.beforeReport.le).trans after) finish t p l f mode tail event head
    obtain ⟨k,_,finish,zero,_,debit⟩ :=
      repeated_report_without_installation_requires_zero_debit run first.sendEvent second.sendEvent
        forward senderEq (fun k _ past => counts k (past.trans secondBefore)) quiet
    exact ⟨k,finish.trans secondBefore,_,zero,debit⟩
  · exact (sentDifferent equal).elim
  · have quiet : NoInstallation r (G.source (G.reverse second.port)) (second.sentAt+1) first.sentAt := by
      rw [G.source_reverse,← port]
      intro k after finish t p l f mode tail event head
      exact x.stable k (by rw [common]; exact (Nat.succ_le_succ y.beforeReport.le).trans after) finish t p l f mode tail event head
    obtain ⟨k,_,finish,zero,_,debit⟩ :=
      repeated_report_without_installation_requires_zero_debit run second.sendEvent first.sendEvent
        backward senderEq.symm (fun k _ past => counts k (past.trans firstBefore)) quiet
    exact ⟨k,finish.trans firstBefore,_,zero,debit⟩


end DistributedAlgorithms.GHS.Protocol


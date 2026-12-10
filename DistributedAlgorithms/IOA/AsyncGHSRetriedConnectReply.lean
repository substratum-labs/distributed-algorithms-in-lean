import DistributedAlgorithms.IOA.AsyncGHSCompletedPeerReply

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A later installation on a port other than the debit port, with
its parent retained at the debit. -/
def DifferentParentInstallation {i n} (debit : ReportDebitOccurrence G r i n) : Prop :=
  ∃ k < n, ∃ q u l f mode rest, q ≠ debit.port ∧
    r.events.get? k = some (.internal i (),u) ∧
    (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: rest ∧
    (r.stateAt n (.inl i)).parent = some q

/-- If the original Connect precedes the exact request and the peer
has sent its reverse Connect before the request delivery, the peer
must complete a Connect on this port before installing that request.
Deferral rotates the original entry to its own inbox tail. Once the
new request is appended, any pending Connect must reach the head
before the installation, by which time its port is Branch. -/
theorem ReportDebitOccurrence.earlier_connect_completed_service_with_reverse_mark
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {c b tag remote t v}
    (forward : r.events.get? c = some (.send debit.port (.connect tag),t))
    (before : c < epoch.requestSend)
    (reverse : r.events.get? b = some (.send (G.reverse debit.port) (.connect remote),v))
    (reverseBefore : b < epoch.requestDelivery) :
    ∃ j < epoch.installation, ∃ tag tail t,
      r.events.get? j = some (.internal (G.target debit.port) (),t) ∧
      (r.stateAt j (.inl (G.target debit.port))).inbox = (G.reverse debit.port,.connect tag) :: tail ∧
      CompletedConnect (G.incident (G.target debit.port)) G.weight
        {r.stateAt j (.inl (G.target debit.port)) with inbox := tail} (G.reverse debit.port) tag := by
  let peer := G.target debit.port
  let port := G.reverse debit.port
  obtain ⟨d,_,prior,u,received⟩ := wire_occurrence_earlier_sends_delivered run epoch.beforeDelivery
    epoch.matchOrdinal before forward
  rcases received_connect_pending_or_completed run received prior with pending |
    ⟨j,_,early,w,tail,service,head,complete⟩
  · have erase := inbox_occurrences_erase G run peer epoch.requestDelivery
    have placed : (port,Packet.connect tag) ∈
        (inboxOccurrences G r peer epoch.requestDelivery).map Prod.snd := erase.symm ▸ pending
    obtain ⟨entry,member,pair⟩ := List.mem_map.mp placed
    obtain ⟨label,q,msg⟩ := entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    obtain ⟨_,w,labeled,whereAt⟩ := inbox_occurrence_label_is_delivery G member
    have labeledHere : label ∈ inboxDeliveryLabels G r peer epoch.requestDelivery :=
      List.mem_map.mpr ⟨_,member,rfl⟩
    have atInstall : inboxDeliveryLabels G r peer epoch.installation =
        epoch.requestDelivery :: epoch.installationLabels.map Prod.fst := by
      simp [peer,inboxDeliveryLabels,epoch.installationHead]
    obtain ⟨j,after,earlier,t,ids,service,head⟩ := pending_label_serviced_after_delivery G
      labeledHere epoch.deliveryEvent rfl epoch.beforeInstallation atInstall
    obtain ⟨tail,front⟩ := label_head_is_delivered_pair run labeled head
    rw [G.reverse_reverse] at front
    have mark := branch_persists run.2 (reverseBefore.trans after).le (sent_connect_has_branch run reverse)
    rw [G.source_reverse] at mark
    change (r.stateAt j (.inl peer)).status port = .branch at mark
    have woken := wake_keeps (G.incident peer) G.weight
      {r.stateAt j (.inl peer) with inbox := tail} port mark
    exact ⟨j,earlier,tag,tail,t,service,front,Or.inr (fun basic => by rw [basic] at woken; cases woken)⟩
  · exact ⟨j,early.trans epoch.beforeInstallation,tag,tail,w,service,head,complete⟩

/-- The completed peer service forces a later installation on a different
port before the nonparent debit. -/
theorem ReportDebitOccurrence.earlier_connect_completes_with_reverse_mark
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {c b tag remote t v}
    (forward : r.events.get? c = some (.send debit.port (.connect tag),t))
    (before : c < epoch.requestSend)
    (reverse : r.events.get? b = some (.send (G.reverse debit.port) (.connect remote),v))
    (reverseBefore : b < epoch.requestDelivery) :
    DifferentParentInstallation debit := by
  obtain ⟨j,earlier,level,tail,t,service,head,complete⟩ :=
    debit.earlier_connect_completed_service_with_reverse_mark epoch run forward before reverse reverseBefore
  exact debit.completed_peer_connect_requires_later_parent epoch run earlier service head complete

/-- For a successor announcement on an already Branch port, even
an early peer deferral must be followed by completion before the
exact request installation. The nonparent Report debit therefore
requires a different parent. -/
theorem ReportDebitOccurrence.branch_request_requires_later_parent
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (branch : (r.stateAt a (.inl (G.source debit.port))).status debit.port = .branch) :
    DifferentParentInstallation debit := by
  obtain ⟨c,earlier,tag,t,forward⟩ := announcement.branch_prestate_has_earlier_connect run branch
  obtain ⟨k,tail,u,event,head,_,_,_⟩ := announcement
  obtain ⟨_,b,reverseBefore,v,reverse,_,_⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  exact debit.earlier_connect_completes_with_reverse_mark epoch run forward
    (earlier.trans stageBefore) reverse (reverseBefore.trans (stageBefore.trans epoch.beforeDelivery))

/-- A first zero debit must trace to an inherited settled obligation,
a Rejected announcement, or a real change to a different parent.
Even deferral of a Branch or wake request's preceding Connect
does not avoid the parent replacement conclusion. -/
theorem first_zero_debit_requires_unresolved_epoch_case
    (run : r.IsExecution (network G)) {n i}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (previous : ∀ k < n, ∀ x, ChildReportDebit r x k →
      0 < (r.stateAt k (.inl x)).reportsDue)
    (actual : ChildReportDebit r i n)
    (zero : (r.stateAt n (.inl i)).reportsDue = 0) :
    ∃ j ≤ n, ∃ x, ∃ debit : ReportDebitOccurrence G r x j,
      ∃ epoch : DebitRequestEpoch debit,
        (epoch.mode = .settled ∧
          ((r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue ≠ 0 ∨
            (r.stateAt epoch.installation (.inl (G.target debit.port))).testing ≠ none)) ∨
        (∃ a < epoch.requestSend, CoreAnnouncementAt G r debit.port a epoch.level ∧
          ((r.stateAt a (.inl (G.source debit.port))).status debit.port = .rejected ∨
           DifferentParentInstallation debit)) := by
  obtain ⟨j,earlier,x,debit,epoch,⟨a,prior,announcement⟩ | inherited⟩ :=
    first_zero_debit_requires_announcement_or_inherited_obligation run counts previous actual zero
  · refine ⟨j,earlier,x,debit,epoch,Or.inr ⟨a,prior,announcement,?_⟩⟩
    rcases announcement.prestate_cases run with branch | ⟨rejected,_⟩ | ⟨_,asleep,_,_⟩
    · exact Or.inr (debit.branch_request_requires_later_parent epoch run announcement prior branch)
    · exact Or.inl rejected
    · exact Or.inr (debit.sleeping_request_requires_later_parent epoch run announcement prior asleep)
  · exact ⟨j,earlier,x,debit,epoch,Or.inl inherited⟩


end DistributedAlgorithms.GHS.Protocol


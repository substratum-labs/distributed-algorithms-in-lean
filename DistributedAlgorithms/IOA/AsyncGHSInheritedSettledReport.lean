import DistributedAlgorithms.IOA.AsyncGHSRetriedConnectReply

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem DebitRequestEpoch.actual_head
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) :
    (r.stateAt epoch.installation (.inl (G.target debit.port))).inbox =
      (G.reverse debit.port,.initiate epoch.level epoch.core epoch.mode) ::
        epoch.installationLabels.map Prod.snd := by
  have erased := inbox_occurrences_erase G run (G.target debit.port) epoch.installation
  rw [epoch.installationHead,List.map_cons] at erased
  exact erased.symm

/-- The exact physical request for a fixed Report debit service is
unique, even when the epoch was exposed by different witnesses. -/
theorem DebitRequestEpoch.same_service_same_request
    {i n} {first second : ReportDebitOccurrence G r i n}
    (x : DebitRequestEpoch first) (y : DebitRequestEpoch second)
    (run : r.IsExecution (network G)) :
    x.requestSend = y.requestSend := by
  have sameHead := (List.cons.inj (first.head.symm.trans second.head)).1
  have port : first.port = second.port := (Prod.mk.inj (Prod.mk.inj sameHead).2).1
  have sameSent := first.same_service_same_send second
  have xEvent := x.installationEvent
  have xHead := x.actual_head run
  have yEvent := y.installationEvent
  have yHead := y.actual_head run
  rw [←port] at yEvent yHead
  have beforeY : y.installation < first.sentAt := sameSent.symm ▸ y.beforeReport
  have noAfter : ¬ x.installation < y.installation := fun after =>
    x.stable _ after beforeY _ _ _ _ _ _ yEvent yHead
  rw [port] at xEvent xHead
  have beforeX : x.installation < second.sentAt := sameSent ▸ x.beforeReport
  have noBefore : ¬ y.installation < x.installation := fun after =>
    y.stable _ after beforeX _ _ _ _ _ _ xEvent xHead
  have sameInstallation := Nat.le_antisymm (Nat.le_of_not_gt noBefore) (Nat.le_of_not_gt noAfter)
  have matchHeads := y.installationHead
  rw [←port,←sameInstallation] at matchHeads
  have sameDelivery := congrArg Prod.fst (List.cons.inj (x.installationHead.symm.trans matchHeads)).1
  change x.requestDelivery = y.requestDelivery at sameDelivery
  have ySend := y.sendEvent
  have yOrdinal := y.matchOrdinal
  rw [←port] at ySend
  rw [←port,←sameDelivery] at yOrdinal
  exact wire_occurrence_send_unique x.sendEvent ySend x.matchOrdinal yOrdinal

/-- A positive report counter in a drained prestate has a physically
sent counted searching request without a prior exactly attributed
debit. This only assumes no earlier zero debit at the same process. -/
theorem positive_drained_report_counter_has_unanswered_request
    (run : r.IsExecution (network G)) {i n}
    (positive : ∀ j < n, ChildReportDebit r i j → 0 < (r.stateAt j (.inl i)).reportsDue)
    (drained : (r.stateAt n (.inl i)).outbox = [])
    (owed : 0 < (r.stateAt n (.inl i)).reportsDue) :
    ∃ a < n, CountedSearchSend (G := G) r i a ∧
      ∀ j < n, ∀ (debit : ReportDebitOccurrence G r i j) (epoch : DebitRequestEpoch debit),
        epoch.requestSend ≠ a := by
  classical
  let debits := (Finset.range n).filter (ChildReportDebit r i)
  let requests := (Finset.range n).filter (CountedSearchSend (G := G) r i)
  have debitMember (j : Nat) : j ∈ debits ↔ j < n ∧ ChildReportDebit r i j := by
    simp [debits]
  have requestMember (a : Nat) : a ∈ requests ↔ a < n ∧ CountedSearchSend (G := G) r i a := by
    simp [requests]
  have exactEpoch (j : Nat) (mem : j ∈ debits) : ∃ debit : ReportDebitOccurrence G r i j,
      Nonempty (DebitRequestEpoch debit) := by
    obtain ⟨p,v,t,tail,service,head,parent⟩ := ((debitMember j).mp mem).2
    obtain ⟨debit⟩ := nonparent_report_has_debit_occurrence run service head parent
    exact ⟨debit,debit.has_request_epoch run⟩
  let chosen (j : Nat) (mem : j ∈ debits) :=
    Classical.choice (Classical.choose_spec (exactEpoch j mem))
  let charge (j : Nat) : Nat :=
    if mem : j ∈ debits then (chosen j mem).requestSend else 0
  by_contra noUnanswered
  have onto : Set.SurjOn charge (debits : Set Nat) (requests : Set Nat) := by
    intro a contained
    have ⟨before,counted⟩ := (requestMember a).mp contained
    have hit : ∃ j < n, ∃ debit : ReportDebitOccurrence G r i j,
        ∃ epoch : DebitRequestEpoch debit, epoch.requestSend = a := by
      by_contra! missing
      exact noUnanswered ⟨a,before,counted,missing⟩
    obtain ⟨j,prior,debit,epoch,same⟩ := hit
    have erased := inbox_occurrences_erase G run i j
    rw [debit.head,List.map_cons] at erased
    have actualDebit : ChildReportDebit r i j :=
      ⟨debit.port,debit.value,debit.serviceState,_,debit.serviceEvent,erased.symm,debit.nonparent⟩
    have mem := (debitMember j).mpr ⟨prior,actualDebit⟩
    refine ⟨j,mem,?_⟩
    simp only [charge,dite_eq_left mem]
    exact ((chosen j mem).same_service_same_request epoch run).trans same
  have enough := Finset.card_le_card_of_surjOn charge onto
  have balance := report_counter_balance_before_underflow run i n positive
  change _ + debits.card = requests.card + _ at balance
  have noQueued :
      ((r.stateAt n (.inl i)).outbox).countP (childSearchAt (r.stateAt n (.inl i)).level) = 0 := by
    rw [drained]
    rfl
  change _ + debits.card =
    requests.card + ((r.stateAt n (.inl i)).outbox).countP (childSearchAt (r.stateAt n (.inl i)).level) at balance
  rw [noQueued,Nat.add_zero] at balance
  omega

omit [DecidableEq Port] in
private theorem probe_slot_incident (ports : List Port) (w : Port → Nat) (s : State Port)
    {p : Port} (slot : (probe ports w s).testing = some p) : p ∈ ports := by
  unfold probe at slot
  split at slot
  · unfold relayReport at slot
    split at slot
    · split at slot <;> cases slot
    · cases slot
  · rename_i q chosen
    change some q = some p at slot
    exact (Option.some.inj slot) ▸ (List.mem_filter.mp (least_spec w chosen).1).1

private theorem wake_slot_eq (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).testing = s.testing := by
  unfold wake
  split
  · split <;> rfl
  · rfl

private theorem dispatch_slot_incident (ports : List Port) (w : Port → Nat) (s : State Port)
    (input : Port) (packet : Packet) {p : Port}
    (previous : s.testing = some p → p ∈ ports)
    (slot : (dispatch ports w s input packet).testing = some p) : p ∈ ports := by
  cases packet with
  | connect tag =>
    simp only [dispatch] at slot
    unfold receiveConnect at slot
    dsimp only at slot
    split at slot
    · split at slot
      · exact previous ((wake_slot_eq ports w s).symm ▸ slot)
      · split at slot <;> exact previous ((wake_slot_eq ports w s).symm ▸ slot)
    · split at slot <;> exact previous ((wake_slot_eq ports w s).symm ▸ slot)
  | initiate l f mode =>
    simp only [dispatch] at slot
    unfold receiveInitiate at slot
    dsimp only at slot
    split at slot
    · exact probe_slot_incident _ _ _ slot
    · exact previous slot
  | test l f =>
    simp only [dispatch] at slot
    unfold receiveTest at slot
    dsimp only at slot
    split at slot
    · exact previous ((wake_slot_eq ports w s).symm ▸ slot)
    · split at slot
      · exact previous ((wake_slot_eq ports w s).symm ▸ slot)
      · split at slot
        · exact probe_slot_incident _ _ _ slot
        · unfold emit rejectBasic at slot
          split at slot <;> exact previous ((wake_slot_eq ports w s).symm ▸ slot)
  | accept =>
    simp only [dispatch] at slot
    unfold relayReport at slot
    split at slot
    · split at slot <;> unfold updateBest at slot <;> split at slot <;> cases slot
    · unfold updateBest at slot
      split at slot <;> cases slot
  | reject => exact probe_slot_incident _ _ _ slot
  | report v =>
    simp only [dispatch] at slot
    unfold receiveReport at slot
    split at slot
    · unfold relayReport at slot
      split at slot
      · split at slot <;> unfold updateBest at slot <;> split at slot <;> exact previous slot
      · unfold updateBest at slot
        split at slot <;> exact previous slot
    · split at slot
      · exact previous slot
      · split at slot
        · unfold followBest at slot
          split at slot
          · exact previous slot
          · split at slot <;> exact previous slot
        · split at slot <;> exact previous slot
  | changeRoot =>
    simp only [dispatch] at slot
    unfold followBest at slot
    split at slot
    · exact previous slot
    · split at slot <;> exact previous slot

/-- A live probe slot belongs to the node whose probe selected it. -/
theorem test_slot_owner_invariant :
    (network G).IsInvariant (fun s => ∀ i p, (s (.inl i)).testing = some p → G.source p = i) := by
  apply Automaton.isInvariant_of_step
  · intro s init i p slot
    rw [show s (.inl i) = initial from init (.inl i)] at slot
    cases slot
  · intro s a t _ previous step i p slot
    by_cases service : a = .internal i ()
    · subst a
      have part := step.2 (.inl i)
      change Participates (process G i) (s (.inl i)) (.internal i ()) (t (.inl i)) at part
      have move : localStep G i (s (.inl i)) (.internal i ()) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
      obtain ⟨_,_,_,nonempty,_,effect⟩ := move
      cases head : (s (.inl i)).inbox with
      | nil => exact (nonempty head).elim
      | cons front tail =>
        obtain ⟨q,packet⟩ := front
        have atDispatch := effect ▸ slot
        simp only [handle,head] at atDispatch
        exact (G.incident_exact i p).mp (dispatch_slot_incident (G.incident i) G.weight {s (.inl i) with inbox := tail} q packet
          (fun oldSlot => (G.incident_exact i p).mpr (previous i p oldSlot)) atDispatch)
    · exact previous i p ((network_testing_unchanged step service).symm ▸ slot)

/-- Evidence of a pending physical report credit or one accounted
probe message at the installation boundary. -/
def InheritedPhysicalObligation {i n} {debit : ReportDebitOccurrence G r i n}
    (epoch : DebitRequestEpoch debit) : Prop :=
    (∃ a < epoch.installation, CountedSearchSend (G := G) r (G.target debit.port) a ∧
      ∀ j < epoch.installation,
        ∀ (older : ReportDebitOccurrence G r (G.target debit.port) j) (earlier : DebitRequestEpoch older),
          earlier.requestSend ≠ a) ∨
    (∃ p, (r.stateAt epoch.installation (.inl (G.target debit.port))).testing = some p ∧
      G.source p = G.target debit.port ∧ probeMessages G (r.stateAt epoch.installation) p = 1)

/-- A settled epoch with an inherited obligation already has a
physical counted request with no earlier matched debit, or one
outstanding probe message in the sense of the probe accounting. -/
theorem DebitRequestEpoch.inherited_obligation_has_physical_origin
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G))
    (positive : ∀ j < epoch.installation, ChildReportDebit r (G.target debit.port) j →
      0 < (r.stateAt j (.inl (G.target debit.port))).reportsDue)
    (counts : ProbeMessageInvariant G (r.stateAt epoch.installation))
    (inherited :
      (r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue ≠ 0 ∨
        (r.stateAt epoch.installation (.inl (G.target debit.port))).testing ≠ none) :
    InheritedPhysicalObligation epoch := by
  let peer := G.target debit.port
  rcases inherited with reports | live
  · have part : Participates (process G peer) (r.stateAt epoch.installation (.inl peer))
        (.internal peer ()) (epoch.installedState (.inl peer)) :=
      (run.2 epoch.installation _ _ epoch.installationEvent).2 (.inl peer)
    have service : localStep G peer (r.stateAt epoch.installation (.inl peer))
        (.internal peer ()) (epoch.installedState (.inl peer)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control,peer] using part
    exact Or.inl (positive_drained_report_counter_has_unanswered_request run positive
      service.2.2.2.2.1 (Nat.pos_of_ne_zero reports))
  · cases slot : (r.stateAt epoch.installation (.inl peer)).testing with
    | none => exact (live slot).elim
    | some p =>
      have owner := (test_slot_owner_invariant (G := G)).stateAt run epoch.installation peer p slot
      exact Or.inr ⟨p,slot,owner,by rw [counts,owner]; simp [slot]⟩

/-- At the first zero debit, the settled-source alternative exposes
a prior physical counted request or live probe accounting. -/
theorem first_zero_debit_requires_physical_epoch_case
    (run : r.IsExecution (network G)) {n i}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (previous : ∀ k < n, ∀ x, ChildReportDebit r x k →
      0 < (r.stateAt k (.inl x)).reportsDue)
    (actual : ChildReportDebit r i n)
    (zero : (r.stateAt n (.inl i)).reportsDue = 0) :
    ∃ j ≤ n, ∃ x, ∃ debit : ReportDebitOccurrence G r x j,
      ∃ epoch : DebitRequestEpoch debit,
        (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
        (∃ a < epoch.requestSend, CoreAnnouncementAt G r debit.port a epoch.level ∧
          ((r.stateAt a (.inl (G.source debit.port))).status debit.port = .rejected ∨
           DifferentParentInstallation debit)) := by
  obtain ⟨j,earlier,x,debit,epoch,⟨settled,inherited⟩ | successor⟩ :=
    first_zero_debit_requires_unresolved_epoch_case run counts previous actual zero
  · have before : epoch.installation < n :=
      (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)).trans_le earlier
    exact ⟨j,earlier,x,debit,epoch,Or.inl ⟨settled,
      epoch.inherited_obligation_has_physical_origin run
        (fun k hk => previous k (hk.trans before) _) (counts _ before) inherited⟩⟩
  · exact ⟨j,earlier,x,debit,epoch,Or.inr successor⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSSettledQuietMasterV4

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private def isInitiatePacket : Packet → Bool
  | .initiate _ _ _ => true
  | _ => false

private def outboxInitCount (outbox : List (Port × Packet)) : Nat :=
  (outbox.filter (fun x => isInitiatePacket x.2)).length

private theorem nonempty_outbox_step_preserves_or_pops_outbox
    (run : r.IsExecution (network W.toLinks)) {i k}
    (nonempty : (r.stateAt k (.inl i)).outbox ≠ []) :
    (r.stateAt (k + 1) (.inl i)).outbox = (r.stateAt k (.inl i)).outbox ∨
      ∃ p m t, r.events.get? k = some (.send p m, t) ∧
        W.source p = i ∧
        (r.stateAt k (.inl i)).outbox = (p, m) :: (r.stateAt (k + 1) (.inl i)).outbox := by
  cases ev : r.events.get? k with
  | none => exact Or.inl (by simp [Path.stateAt, ev])
  | some pair =>
    obtain ⟨act, t⟩ := pair
    have post : r.stateAt (k + 1) = t := by simp [Path.stateAt, ev]
    rw [post]
    have step := run.2 k act t ev
    by_cases part : (process W.toLinks i).role act = .absent
    · have same := step.2 (.inl i)
      simp [Participates, PointToPoint.family, endpoints, part] at same
      exact Or.inl (by rw [same])
    · have hs' : (process W.toLinks i).step (r.stateAt k (.inl i)) act (t (.inl i)) := by
        have h := step.2 (.inl i)
        simpa [Participates, PointToPoint.family, endpoints, part] using h
      have hs : localStep W.toLinks i (r.stateAt k (.inl i)) act (t (.inl i)) := hs'
      cases act with
      | invoke j x =>
        obtain ⟨_, hpost⟩ := hs
        rw [hpost]
        unfold wakeInput
        cases hst : (r.stateAt k (.inl i)).stopped
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hph : (r.stateAt k (.inl i)).phase with
          | asleep => exact (nonempty (sleeping_quiet_at run k i hph).1).elim
          | searching | settled | halted => exact Or.inl (by simp [wake, hph])
        · exact Or.inl rfl
      | respond _ x => exact x.elim
      | stop j =>
        obtain ⟨_, hpost⟩ := hs
        exact Or.inl (by rw [hpost])
      | send p m =>
        obtain ⟨srcP, _, tail, hhead, hpost⟩ := hs
        exact Or.inr ⟨p, m, t, rfl, srcP, by rw [hpost, hhead]⟩
      | receive p m =>
        obtain ⟨_, hpost⟩ := hs
        exact Or.inl (by rw [hpost])
      | internal j u =>
        exact (nonempty hs.2.2.2.2.1).elim

private theorem outboxInitCount_le_of_window
    (run : r.IsExecution (network W.toLinks)) {i first stop}
    (le : first ≤ stop)
    (nonempty : ∀ k, first ≤ k → k < stop → (r.stateAt k (.inl i)).outbox ≠ []) :
    outboxInitCount (r.stateAt stop (.inl i)).outbox ≤
      outboxInitCount (r.stateAt first (.inl i)).outbox := by
  induction stop, le using Nat.le_induction with
  | base => exact le_rfl
  | succ m le ih =>
    have ih' := ih (fun k h1 h2 => nonempty k h1 (h2.trans (Nat.lt_succ_self m)))
    rcases nonempty_outbox_step_preserves_or_pops_outbox run (nonempty m le (Nat.lt_succ_self m)) with
      same | ⟨p, msg, t, _, _, hcons⟩
    · rw [same]; exact ih'
    · have hle : outboxInitCount (r.stateAt (m + 1) (.inl i)).outbox ≤
          outboxInitCount (r.stateAt m (.inl i)).outbox := by
        unfold outboxInitCount
        rw [hcons, List.filter_cons]
        split <;> simp
      exact hle.trans ih'

/-- Between a `CoreAnnouncementAt` service at `birth` and the first physical
send `a ≥ birth + 1` of the queued core-birth `Initiate` packet, `W.target core`
cannot physically send any `Initiate` packet at any `k` with `birth < k < a`. -/
theorem no_initiate_sent_between_birth_and_first_core_send
    (run : r.IsExecution (network W.toLinks)) {core birth a tx}
    (ann : CoreAnnouncementAt W.toLinks r (W.reverse core) birth
      ((r.stateAt birth (.inl (W.target core))).level + 1))
    (stillQueued : ∀ k, birth + 1 ≤ k → k < a →
      (W.reverse core, .initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
        (W.weight core) .searching) ∈ (r.stateAt k (.inl (W.target core))).outbox)
    (sentA : r.events.get? a =
      some (.send (W.reverse core)
        (.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
          (W.weight core) .searching), tx))
    {k p l f mode u} (bk : birth < k) (ka : k < a)
    (srcP : W.source p = W.target core)
    (sentK : r.events.get? k = some (.send p (.initiate l f mode), u)) : False := by
  obtain ⟨remote, rest, afterSt, atService, head, marked, ready, _⟩ := ann
  have postBirth : r.stateAt (birth + 1) = afterSt := by simp only [Path.stateAt, atService]
  have emptyBirth : (r.stateAt birth (.inl (W.target core))).outbox = [] := by
    have step := (run.2 birth _ afterSt atService).2 (.inl (W.target core))
    have hsrc : W.toLinks.source (W.reverse core) = W.target core := W.source_reverse core
    have act : (process W.toLinks (W.target core)).role (.internal (W.source (W.reverse core)) ()) ≠ .absent := by
      simp [process, PointToPoint.role, PointToPoint.control, hsrc]
    have hs' : (process W.toLinks (W.target core)).step (r.stateAt birth (.inl (W.target core)))
        (.internal (W.source (W.reverse core)) ()) (afterSt (.inl (W.target core))) := by
      simpa [Participates, PointToPoint.family, endpoints, act] using step
    have hs : localStep W.toLinks (W.target core) (r.stateAt birth (.inl (W.target core)))
        (.internal (W.source (W.reverse core)) ()) (afterSt (.inl (W.target core))) := hs'
    exact hs.2.2.2.2.1
  have initCountBirth1 : outboxInitCount (r.stateAt (birth + 1) (.inl (W.target core))).outbox = 1 := by
    rw [postBirth, ← W.source_reverse core, service_head_effect run.2 atService head]
    change outboxInitCount (receiveConnect (W.incident (W.source (W.reverse core))) W.weight
      {r.stateAt birth (.inl (W.source (W.reverse core))) with inbox := rest}
      (W.reverse core) remote).outbox = 1
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready), ite_eq_right marked]
    simp only [emit, outboxInitCount, List.filter_append, List.length_append]
    have wakeNoInit : ((wake (W.incident (W.source (W.reverse core))) W.weight
        {r.stateAt birth (.inl (W.source (W.reverse core))) with inbox := rest}).outbox.filter
        (fun x => isInitiatePacket x.2)).length = 0 := by
      have hsrc : W.toLinks.source (W.reverse core) = W.target core := W.source_reverse core
      have emp' : (r.stateAt birth (.inl (W.source (W.reverse core)))).outbox = [] := by
        rwa [hsrc]
      unfold wake
      split
      · split
        · simp [emp']
        · simp [emit, select, emp', isInitiatePacket]
      · simp [emp']
    rw [wakeNoInit]
    simp [isInitiatePacket]
  have nonemptyWin : ∀ m, birth + 1 ≤ m → m < a →
      (r.stateAt m (.inl (W.target core))).outbox ≠ [] := fun m h1 h2 emp => by
    have hmem := stillQueued m h1 h2
    rw [emp] at hmem
    contradiction
  have cntLe1 : outboxInitCount (r.stateAt k (.inl (W.target core))).outbox ≤ 1 := by
    have h := outboxInitCount_le_of_window run (Nat.succ_le_of_lt bk)
      (fun m h1 h2 => nonemptyWin m h1 (h2.trans ka))
    rw [Nat.succ_eq_add_one, initCountBirth1] at h
    exact h
  have stepK : (r.stateAt k (.inl (W.target core))).outbox =
      (p, .initiate l f mode) :: (r.stateAt (k + 1) (.inl (W.target core))).outbox := by
    have step := (run.2 k _ u sentK).2 (.inl (W.target core))
    have act : (process W.toLinks (W.target core)).role (.send p (.initiate l f mode)) ≠ .absent := by
      simp [process, PointToPoint.role, PointToPoint.control, srcP]
    have hs' : (process W.toLinks (W.target core)).step (r.stateAt k (.inl (W.target core)))
        (.send p (.initiate l f mode)) (u (.inl (W.target core))) := by
      simpa [Participates, PointToPoint.family, endpoints, act] using step
    have hs : localStep W.toLinks (W.target core) (r.stateAt k (.inl (W.target core)))
        (.send p (.initiate l f mode)) (u (.inl (W.target core))) := hs'
    obtain ⟨_, _, tail, hhead, hpost⟩ := hs
    have postK : r.stateAt (k + 1) = u := by simp only [Path.stateAt, sentK]
    rw [postK, hpost, hhead]
  have cntSucc0 : outboxInitCount (r.stateAt (k + 1) (.inl (W.target core))).outbox = 0 := by
    have hlen : outboxInitCount (r.stateAt (k + 1) (.inl (W.target core))).outbox + 1 ≤ 1 := by
      simpa [outboxInitCount, stepK, isInitiatePacket] using cntLe1
    omega
  have cntALe0 : outboxInitCount (r.stateAt a (.inl (W.target core))).outbox ≤ 0 := by
    have h := outboxInitCount_le_of_window run (Nat.succ_le_of_lt ka)
      (fun m h1 h2 => nonemptyWin m (by omega) h2)
    rw [Nat.succ_eq_add_one, cntSucc0] at h
    exact h
  have memA := sent_packet_in_outbox run sentA
  rw [W.source_reverse] at memA
  have cntAPos : 0 < outboxInitCount (r.stateAt a (.inl (W.target core))).outbox := by
    unfold outboxInitCount
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨memA, rfl⟩)
  omega

/-- Under `BoundaryCertificate`, any early service `j'' < j` of a `Report` on
`core` at `W.source core` (strictly before `W.source core` services the
core-birth `Initiate` at `j`) cannot have `parent = some core`, and therefore
is a `ChildReportDebit` with an explicit `CountedDebitOrigin`. -/
theorem early_core_report_service_is_counted_debit
    (run : r.IsExecution (network W.toLinks))
    {n i core birth a d j tx rx ltail j'' v_tgt u'' tail''}
    (cw : LogicalParticipationCore W r n i core birth)
    (certified : ∀ k, BoundaryCertificate W r k)
    (ann : CoreAnnouncementAt W.toLinks r (W.reverse core) birth
      ((r.stateAt birth (.inl (W.target core))).level + 1))
    (stillQueued : ∀ k, birth + 1 ≤ k → k < a →
      (W.reverse core, .initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
        (W.weight core) .searching) ∈ (r.stateAt k (.inl (W.target core))).outbox)
    (sentA : r.events.get? a =
      some (.send (W.reverse core)
        (.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
          (W.weight core) .searching), tx))
    (evD : r.events.get? d =
      some (.receive (W.reverse core)
        (.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
          (W.weight core) .searching), rx))
    (wm : WireOccurrenceMatch r (W.reverse core) a d)
    (headOccJ : inboxOccurrences W.toLinks r (W.source core) j =
      (d, core, .initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
        (W.weight core) .searching) :: ltail)
    (j''LtJ : j'' < j)
    (evJ'' : r.events.get? j'' = some (.internal (W.source core) (), u''))
    (headJ'' : (r.stateAt j'' (.inl (W.source core))).inbox = (core, .report v_tgt) :: tail'') :
    (r.stateAt j'' (.inl (W.source core))).parent ≠ some core ∧
      Nonempty (CountedDebitOrigin W.toLinks r (W.source core) j'') := by
  have notPar : (r.stateAt j'' (.inl (W.source core))).parent ≠ some core := by
    intro parEq
    obtain ⟨srcInst⟩ := latest_parent_has_precise_initiate run parEq
    have birthLtSent : birth < srcInst.sentAt := by
      by_contra hle
      have leBirth : srcInst.sentAt ≤ birth := Nat.le_of_not_gt hle
      have adj := (certified srcInst.sentAt).completedInitiate _ _ _ _ _ srcInst.sent
      rw [W.source_reverse, W.target_reverse] at adj
      exact cw.origin.fresh (completed_join_graph_mono W leBirth adj.symm)
    have dInJ : d ∈ inboxDeliveryLabels W.toLinks r (W.source core) j := by
      simp [inboxDeliveryLabels, headOccJ]
    rcases lt_trichotomy srcInst.sentAt a with ltA | eqA | gtA
    · exact no_initiate_sent_between_birth_and_first_core_send run ann stillQueued sentA
        birthLtSent ltA (W.source_reverse core) srcInst.sent
    · have dEq : srcInst.delivery = d := by
        have ord1 : WireOccurrenceMatch r (W.reverse core) a srcInst.delivery := eqA ▸ srcInst.ordinal
        rcases lt_trichotomy srcInst.delivery d with lt | eq | gt
        · obtain ⟨_, _, recDel, _⟩ := inbox_occurrence_label_is_delivery W.toLinks
            (srcInst.installedHead ▸ List.mem_cons_self ..)
          exact (lt_irrefl a (wire_occurrence_send_lt_of_receive_lt lt recDel ord1 wm)).elim
        · exact eq
        · exact (lt_irrefl a (wire_occurrence_send_lt_of_receive_lt gt evD wm ord1)).elim
      obtain ⟨t0, _, _, _, _, ev0, _⟩ := srcInst.actual
      have noRec := installed_initiate_label_cannot_recur run ev0
        (dEq ▸ srcInst.installedHead) (srcInst.installedBeforeObservation.trans j''LtJ)
      exact noRec dInJ
    · have dLtDel : d < srcInst.delivery :=
        wire_occurrence_receive_lt_of_send_lt gtA sentA wm srcInst.ordinal
      obtain ⟨_, _, recDel, _⟩ := inbox_occurrence_label_is_delivery W.toLinks
        (srcInst.installedHead ▸ List.mem_cons_self ..)
      have ⟨k, _, kLtInst, tk, tailK, evK, headK⟩ :=
        earlier_delivery_serviced_before_later_head W.toLinks evD recDel
          (W.target_reverse core) (W.target_reverse core) dLtDel
          srcInst.deliveryBeforeInstallation
          (by simp [inboxDeliveryLabels, srcInst.installedHead]; rfl)
      cases hOccK : inboxOccurrences W.toLinks r (W.source core) k with
      | nil => simp [inboxDeliveryLabels, hOccK] at headK
      | cons hd restK =>
        obtain ⟨d', q', m'⟩ := hd
        have d'Eq : d' = d := by
          have := congrArg List.head? (by simpa [inboxDeliveryLabels, hOccK] using headK :
            d' :: List.map Prod.fst restK = d :: tailK)
          simpa using this
        subst d'Eq
        obtain ⟨_, _, recEq, _⟩ := inbox_occurrence_label_is_delivery W.toLinks
          (hOccK ▸ List.mem_cons_self ..)
        have mEq := (PointToPoint.Action.receive.inj
          (congrArg Prod.fst (Option.some.inj (evD.symm.trans recEq)))).2
        subst mEq
        have noRec := installed_initiate_label_cannot_recur run evK hOccK
          (kLtInst.trans (srcInst.installedBeforeObservation.trans j''LtJ))
        exact noRec dInJ
  have child : ChildReportDebit r (W.source core) j'' :=
    ⟨core, v_tgt, u'', tail'', evJ'', headJ'', notPar⟩
  exact ⟨notPar, (certified j'').origins (W.source core) child⟩


end DistributedAlgorithms.GHS.Protocol


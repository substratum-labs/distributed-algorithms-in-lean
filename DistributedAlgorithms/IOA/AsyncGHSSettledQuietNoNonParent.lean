import DistributedAlgorithms.IOA.AsyncGHSCoreNonParentElimination

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under weak fairness and liveness on `i`, any packet `(p, m)` in `i`'s
outbox at `first` has an earliest physical send `a ≥ first` such that `(p, m)`
remains in `i`'s outbox throughout `[first, a)`. -/
theorem first_queued_send_from_outbox [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks)) {i first p m}
    (live : ∀ k, first ≤ k → (r.stateAt k (.inl i)).stopped = false)
    (queued : (p,m) ∈ (r.stateAt first (.inl i)).outbox) :
    ∃ a tx, first ≤ a ∧
      r.events.get? a = some (.send p m,tx) ∧
      ∀ k, first ≤ k → k < a → (p,m) ∈ (r.stateAt k (.inl i)).outbox := by
  classical
  obtain ⟨finish,drains⟩ := fair_live_outbox_flush fair live
  obtain ⟨firstLeFin,empFin⟩ := drains.empty_at_end
  have exGone : ∃ k, first ≤ k ∧ (p,m) ∉ (r.stateAt k (.inl i)).outbox :=
    ⟨finish,firstLeFin,by rw [empFin]; simp⟩
  let g := Nat.find exGone
  have gSpec : first ≤ g ∧ (p,m) ∉ (r.stateAt g (.inl i)).outbox := Nat.find_spec exGone
  have firstLtG : first < g := by
    rcases Nat.eq_or_lt_of_le gSpec.1 with heq | lt
    · exact (gSpec.2 (heq ▸ queued)).elim
    · exact lt
  let a := g - 1
  have ag : a + 1 = g := Nat.sub_add_cancel (Nat.one_le_of_lt firstLtG)
  have firstLeA : first ≤ a := Nat.le_sub_of_add_le firstLtG
  have stays : ∀ k, first ≤ k → k ≤ a → (p,m) ∈ (r.stateAt k (.inl i)).outbox := by
    intro k hk1 hk2
    by_contra absent
    have kLtG : k < g := by omega
    exact Nat.find_min exGone kLtG ⟨hk1,absent⟩
  have inAtA : (p,m) ∈ (r.stateAt a (.inl i)).outbox := stays a firstLeA le_rfl
  have outAtSucc : (p,m) ∉ (r.stateAt (a + 1) (.inl i)).outbox := ag ▸ gSpec.2
  obtain ⟨s,as,sa1,tx,sent⟩ :=
    outgoing_disappearance_has_send fair.1 (Nat.le_succ a) inAtA outAtSucc
  have sa : s = a := by omega
  subst sa
  exact ⟨a,tx,firstLeA,sent,fun k hk1 hk2 => stays k hk1 hk2.le⟩

/-- On an execution whose `j'`-th step satisfies `BoundaryCertificate.origins`
at `W.target core`, a physical `Report` sent on `core` after a core-birth
`.searching` `Initiate` installation `j` (with `NoInstallation` on
`W.source core` on `[j + 1, s)`) CANNOT be serviced as a non-parent debit at
`W.target core`: its `DebitRequestEpoch` pins `epoch.requestSend = a`, so
`CountedSearchSend r (W.target core) a` contradicts
`core_birth_first_send_not_counted`. Hence
`(r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core)`. -/
theorem core_birth_report_service_must_be_parent
    (run : r.IsExecution (network W.toLinks))
    {core birth a d j s d' j' w tx v ltail z u' rtail}
    (ann : CoreAnnouncementAt W.toLinks r (W.reverse core) birth
      ((r.stateAt birth (.inl (W.target core))).level + 1))
    (after : birth + 1 ≤ a)
    (stillQueued : ∀ k, birth + 1 ≤ k → k < a →
      (W.reverse core,.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
        (W.weight core) .searching) ∈ (r.stateAt k (.inl (W.target core))).outbox)
    (sentInit : r.events.get? a =
      some (.send (W.reverse core)
        (.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
          (W.weight core) .searching),tx))
    (js : j < s)
    (wmInit : WireOccurrenceMatch r (W.reverse core) a d)
    (evJ : r.events.get? j = some (.internal (W.source core) (),v))
    (headOccJ : inboxOccurrences W.toLinks r (W.source core) j =
      (d,core,.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
        (W.weight core) .searching) :: ltail)
    (steady : NoInstallation r (W.source core) (j + 1) s)
    (sentRep : r.events.get? s = some (.send core (.report w),z))
    (wmRep : WireOccurrenceMatch r core s d')
    (evJ' : r.events.get? j' = some (.internal (W.target core) (),u'))
    (headOccJ' : inboxOccurrences W.toLinks r (W.target core) j' =
      (d',W.reverse core,.report w) :: rtail)
    (originsJ' : ChildReportDebit r (W.target core) j' →
      Nonempty (CountedDebitOrigin W.toLinks r (W.target core) j')) :
    (r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core) := by
  by_contra nonPar
  have headJ' : (r.stateAt j' (.inl (W.target core))).inbox =
      (W.reverse core,.report w) :: rtail.map Prod.snd := by
    have h := (inbox_occurrences_erase W.toLinks run (W.target core) j').symm
    rw [headOccJ',List.map_cons] at h
    exact h
  obtain ⟨origin⟩ := originsJ' ⟨W.reverse core,w,u',rtail.map Prod.snd,evJ',headJ',nonPar⟩
  have hDebHead := origin.debit.head
  rw [headOccJ'] at hDebHead
  have ⟨⟨hDeliv',hPort',_⟩,_⟩ : (d' = origin.debit.deliveredAt ∧ W.reverse core = origin.debit.port ∧
      w = origin.debit.value) ∧ rtail = origin.debit.labels := by
    simpa using hDebHead
  have hDeliv : origin.debit.deliveredAt = d' := hDeliv'.symm
  have hPort : origin.debit.port = W.reverse core := hPort'.symm
  have hRevPort : W.reverse origin.debit.port = core := by
    rw [hPort,W.reverse_reverse]
  have hSentEq : origin.debit.sentAt = s := by
    have hSend := origin.debit.sendEvent
    have hMatch := origin.debit.matchOrdinal
    rw [hRevPort] at hSend hMatch
    rw [hDeliv] at hMatch
    exact wire_occurrence_send_unique hSend sentRep hMatch wmRep
  have hTgtPort : W.target origin.debit.port = W.source core := by
    rw [hPort,W.target_reverse]
  have hInstEq : origin.epoch.installation = j := by
    have instLtS : origin.epoch.installation < s := hSentEq ▸ origin.epoch.beforeReport
    rcases lt_trichotomy origin.epoch.installation j with lt | eq | gt
    · have hheadJ : (r.stateAt j (.inl (W.source core))).inbox =
          (core,.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
            (W.weight core) .searching) :: ltail.map Prod.snd := by
        have h := (inbox_occurrences_erase W.toLinks run (W.source core) j).symm
        rw [headOccJ,List.map_cons] at h
        exact h
      have hStab := origin.epoch.stable
      rw [hTgtPort,hSentEq] at hStab
      exact (hStab j (Nat.succ_le_of_lt lt) js v core
        ((r.stateAt birth (.inl (W.target core))).level + 1) (W.weight core) .searching
        (ltail.map Prod.snd) evJ hheadJ).elim
    · exact eq
    · have hEvInst := origin.epoch.installationEvent
      have hHeadInst := origin.epoch.installationHead
      rw [hTgtPort] at hEvInst hHeadInst
      have hInbInst : (r.stateAt origin.epoch.installation (.inl (W.source core))).inbox =
          (W.reverse origin.debit.port,.initiate origin.epoch.level origin.epoch.core origin.epoch.mode) ::
            origin.epoch.installationLabels.map Prod.snd := by
        have h := (inbox_occurrences_erase W.toLinks run (W.source core) origin.epoch.installation).symm
        rw [hHeadInst,List.map_cons] at h
        exact h
      exact (steady origin.epoch.installation (Nat.succ_le_of_lt gt) instLtS
        origin.epoch.installedState (W.reverse origin.debit.port)
        origin.epoch.level origin.epoch.core origin.epoch.mode
        (origin.epoch.installationLabels.map Prod.snd) hEvInst hInbInst).elim
  have hReqDeliv : origin.epoch.requestDelivery = d := by
    have hHeadInst := origin.epoch.installationHead
    rw [hTgtPort,hInstEq,headOccJ] at hHeadInst
    exact (Prod.mk.inj (List.cons.inj hHeadInst).1).1.symm
  have hReqSend : origin.epoch.requestSend = a := by
    have hSend := origin.epoch.sendEvent
    have hMatch := origin.epoch.matchOrdinal
    rw [hPort] at hSend hMatch
    rw [hReqDeliv] at hMatch
    exact wire_occurrence_send_unique hSend sentInit hMatch wmInit
  have hCounted : CountedSearchSend (G := W.toLinks) r (W.target core) a :=
    hReqSend ▸ origin.counted
  exact core_birth_first_send_not_counted run ann after stillQueued sentInit hCounted


end DistributedAlgorithms.GHS.Protocol


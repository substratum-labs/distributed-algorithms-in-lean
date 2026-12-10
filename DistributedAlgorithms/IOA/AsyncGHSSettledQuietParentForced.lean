import DistributedAlgorithms.IOA.AsyncGHSSettledQuietNoNonParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Upgrades `settled_quiet_core_birth_has_report_or_reinstall` by using
`first_queued_send_from_outbox` and `core_birth_report_service_must_be_parent`:
on an all-settled positive-level quiet minimum frontier (`coreWitness`,
`allSettled`, `certified`), the core birth's first physical `.searching`
`Initiate` send `a` is delivered at `d` and serviced at `j < n` on
`W.source core`. Either `W.source core` undergoes a strictly later `Initiate`
installation `h` (`j < h < n`), or `W.source core` stays steady
(`NoInstallation` on `[j + 1, n)`), sends a physical `Report w` on `core` at
`s < n`, which is delivered at `d'` and serviced at `j' < n` on
`W.target core` where **`parent = some (W.reverse core)` and
`phase ≠ .searching` are BOTH unconditionally forced** (eliminating both the
non-parent debit outcome AND the halt outcome). -/
theorem settled_quiet_core_birth_forces_parent_report_or_reinstall
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i core birth}
    (noSend : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m,t))
    (noRecv : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m,t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (certified : ∀ k < n, BoundaryCertificate W r k)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (deferred : ∀ x p m, (p,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m)
    (coreWitness : LogicalParticipationCore W r n i core birth)
    (allSettled : ∀ x, (CompletedJoinGraph W r n).Reachable i x →
      (r.stateAt n (.inl x)).phase = .settled) :
    let announced := (r.stateAt birth (.inl (W.target core))).level + 1
    ∃ a d j tx rx v ltail,
      birth < a ∧ a < d ∧ d < j ∧ j < n ∧
      r.events.get? a =
        some (.send (W.reverse core) (.initiate announced (W.weight core) .searching),tx) ∧
      r.events.get? d =
        some (.receive (W.reverse core) (.initiate announced (W.weight core) .searching),rx) ∧
      WireOccurrenceMatch r (W.reverse core) a d ∧
      r.events.get? j = some (.internal (W.source core) (),v) ∧
      inboxOccurrences W.toLinks r (W.source core) j =
        (d,core,.initiate announced (W.weight core) .searching) :: ltail ∧
      ((∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.source core) h q) ∨
       (NoInstallation r (W.source core) (j + 1) n ∧
        ∃ s d' j' w z rx' u' tail',
          j < s ∧ s < d' ∧ d' < j' ∧ j' < n ∧
          r.events.get? s = some (.send core (.report w),z) ∧
          r.events.get? d' = some (.receive core (.report w),rx') ∧
          r.events.get? j' = some (.internal (W.target core) (),u') ∧
          (r.stateAt j' (.inl (W.target core))).inbox =
            (W.reverse core,.report w) :: tail' ∧
          (r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core) ∧
          (r.stateAt j' (.inl (W.target core))).phase ≠ .searching)) := by
  dsimp only
  have ⟨ann,_,_⟩ :=
    coreWitness.origin.has_physical_searching_announcement fair.1 distinct onePort
      coreWitness.earlier forest certified
  let announced := (r.stateAt birth (.inl (W.target core))).level + 1
  obtain ⟨remote,rest,after,atService,head,marked,ready,rank⟩ := ann
  have weightSymm : W.weight (W.reverse core) = W.weight core := W.weight_reverse core
  have srcRev : W.source (W.reverse core) = W.target core := W.source_reverse core
  have tgtRev : W.target (W.reverse core) = W.source core := W.target_reverse core
  have effect : (after (.inl (W.source (W.reverse core)))).outbox =
      (wake (W.incident (W.source (W.reverse core))) W.weight
        {r.stateAt birth (.inl (W.source (W.reverse core))) with inbox := rest}).outbox ++
        [(W.reverse core,.initiate announced (W.weight core) .searching)] := by
    rw [service_head_effect fair.1.2 atService head]
    change (receiveConnect (W.incident (W.source (W.reverse core))) W.weight
      {r.stateAt birth (.inl (W.source (W.reverse core))) with inbox := rest}
      (W.reverse core) remote).outbox = _
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready), ite_eq_right marked]
    unfold emit
    dsimp only [announced]
    rw [weightSymm,rank]
  have queued : (W.reverse core,.initiate announced (W.weight core) .searching) ∈
      (r.stateAt (birth + 1) (.inl (W.target core))).outbox := by
    have start : r.stateAt (birth + 1) = after := by simp only [Path.stateAt,atService]
    rw [start, ← srcRev, effect]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨a,tx,aAfter,sent,stillQueued⟩ :=
    first_queued_send_from_outbox fair (fun k _ => live k (W.target core)) queued
  obtain ⟨d,ad,rx,received,ordLen⟩ :=
    PointToPoint.network_send_eventually_received (endpoints W.toLinks) (processTasks W.toLinks)
      r (W.reverse core) fair sent
  have dn : d < n := Nat.lt_of_not_ge (fun afterN => noRecv d afterN _ _ rx received)
  have ord : WireOccurrenceMatch r (W.reverse core) a d :=
    wire_match_of_link_ordinals fair.1 ordLen
  have labelAtSucc : d ∈ inboxDeliveryLabels W.toLinks r (W.source core) (d + 1) := by
    rw [← tgtRev]
    simp [inboxDeliveryLabels,inboxOccurrences,received]
  rcases label_waits_or_serviced W.toLinks (n := d + 1) (k := n) (i := W.source core)
      dn labelAtSucc with stillThere | ⟨j,dj,jn,v,ltail,service,headLabels⟩
  · exfalso
    obtain ⟨⟨d',q',m'⟩,memO,dEq⟩ := List.mem_map.mp stillThere
    dsimp only at dEq
    subst d'
    obtain ⟨_,_,recEq,_⟩ := inbox_occurrence_label_is_delivery W.toLinks memO
    have identity := congrArg Prod.fst (Option.some.inj (received.symm.trans recEq))
    obtain ⟨pEq,mEq⟩ := PointToPoint.Action.receive.inj identity
    have qEq : q' = core := by
      have := congrArg W.reverse pEq
      simpa [W.reverse_reverse] using this.symm
    subst q'
    subst m'
    have erase := inbox_occurrences_erase W.toLinks fair.1 (W.source core) n
    have inInbox : (core,.initiate announced (W.weight core) .searching) ∈
        (r.stateAt n (.inl (W.source core))).inbox := by
      rw [← erase]
      exact List.mem_map.mpr ⟨(d,core,.initiate announced (W.weight core) .searching),memO,rfl⟩
    exact deferred (W.source core) core (.initiate announced (W.weight core) .searching) inInbox
  · cases hOccJ : inboxOccurrences W.toLinks r (W.source core) j with
    | nil => simp [inboxDeliveryLabels,hOccJ] at headLabels
    | cons first restOcc =>
      obtain ⟨d',q',m'⟩ := first
      simp only [inboxDeliveryLabels,hOccJ,List.map_cons,List.cons.injEq] at headLabels
      have dEq : d' = d := headLabels.1
      subst d'
      obtain ⟨_,_,recEq,_⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccJ ▸ List.mem_cons_self ..)
      have identity := congrArg Prod.fst (Option.some.inj (received.symm.trans recEq))
      obtain ⟨pEq,mEq⟩ := PointToPoint.Action.receive.inj identity
      have qEq : q' = core := by
        have := congrArg W.reverse pEq
        simpa [W.reverse_reverse] using this.symm
      subst q'
      subst m'
      have headJ : (r.stateAt j (.inl (W.source core))).inbox =
          (core,.initiate announced (W.weight core) .searching) :: restOcc.map Prod.snd := by
        have erase := (inbox_occurrences_erase W.toLinks fair.1 (W.source core) j).symm
        rw [hOccJ,List.map_cons] at erase
        exact erase
      refine ⟨a,d,j,tx,rx,v,restOcc,aAfter,ad,dj,jn,sent,received,ord,service,hOccJ,?_⟩
      by_cases reinstalled : ∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.source core) h q
      · exact Or.inl reinstalled
      · have steady : NoInstallation r (W.source core) (j + 1) n := by
          intro h hlo hhi u q l f m tail' evH headH
          exact reinstalled ⟨h,hlo,hhi,q,u,l,f,m,tail',evH,headH⟩
        have settledSrc : (r.stateAt n (.inl (W.source core))).phase = .settled :=
          allSettled (W.source core) coreWitness.attached
        obtain ⟨s,sn,js,w,z,_,sentRep⟩ :=
          settled_search_epoch_has_report_before_quiet fair service headJ steady
            ⟨n,jn,le_rfl,settledSrc⟩ noSend (fun k _ => live k (W.source core))
        obtain ⟨d',sd',rx',recRep,ordRepLen⟩ :=
          PointToPoint.network_send_eventually_received (endpoints W.toLinks) (processTasks W.toLinks)
            r core fair sentRep
        have d'n : d' < n := Nat.lt_of_not_ge (fun afterN => noRecv d' afterN _ _ rx' recRep)
        have wmRep : WireOccurrenceMatch r core s d' := wire_match_of_link_ordinals fair.1 ordRepLen
        have reachTgt : (CompletedJoinGraph W r n).Reachable i (W.target core) :=
          coreWitness.attached.trans (coreWitness.origin.edge_after coreWitness.earlier).reachable
        have settledTgt : (r.stateAt n (.inl (W.target core))).phase = .settled :=
          allSettled (W.target core) reachTgt
        have notSearchTgt : (r.stateAt n (.inl (W.target core))).phase ≠ .searching := by
          rw [settledTgt]; decide
        have labelRep : d' ∈ inboxDeliveryLabels W.toLinks r (W.target core) (d' + 1) := by
          simp [inboxDeliveryLabels,inboxOccurrences,recRep]
        have absentAtN : d' ∉ inboxDeliveryLabels W.toLinks r (W.target core) n := by
          intro waitsRep
          obtain ⟨⟨d0,q0,m0⟩,memO,d0Eq⟩ := List.mem_map.mp waitsRep
          dsimp only at d0Eq
          subst d0
          obtain ⟨_,_,recEq,_⟩ := inbox_occurrence_label_is_delivery W.toLinks memO
          have identity := congrArg Prod.fst (Option.some.inj (recRep.symm.trans recEq))
          obtain ⟨pEq,mEq⟩ := PointToPoint.Action.receive.inj identity
          have qEq : q0 = W.reverse core := by
            have := congrArg W.reverse pEq
            simpa [W.reverse_reverse] using this.symm
          subst q0
          subst m0
          have inInb : (W.reverse core,.report w) ∈ (r.stateAt n (.inl (W.target core))).inbox := by
            rw [← inbox_occurrences_erase W.toLinks fair.1 (W.target core) n]
            exact List.mem_map.mpr ⟨(d',W.reverse core,.report w),memO,rfl⟩
          exact notSearchTgt (deferred (W.target core) (W.reverse core) (.report w) inInb).2
        -- Take the first `g ≥ d' + 1` where `d'` is no longer in `inboxDeliveryLabels` (hence non-deferring service at `g - 1`).
        classical
        have exGone : ∃ k, d' + 1 ≤ k ∧ d' ∉ inboxDeliveryLabels W.toLinks r (W.target core) k :=
          ⟨n,Nat.succ_le_of_lt d'n,absentAtN⟩
        let g := Nat.find exGone
        have gSpec : d' + 1 ≤ g ∧ d' ∉ inboxDeliveryLabels W.toLinks r (W.target core) g :=
          Nat.find_spec exGone
        have gLeN : g ≤ n := Nat.find_min' exGone ⟨Nat.succ_le_of_lt d'n,absentAtN⟩
        have d'1LtG : d' + 1 < g := by
          rcases Nat.eq_or_lt_of_le gSpec.1 with heq | lt
          · exact (gSpec.2 (heq ▸ labelRep)).elim
          · exact lt
        let j' := g - 1
        have j'Succ : j' + 1 = g := Nat.sub_add_cancel (by omega)
        have d'LtJ' : d' < j' := by omega
        have j'n : j' < n := by omega
        have inAtJ' : d' ∈ inboxDeliveryLabels W.toLinks r (W.target core) j' := by
          by_contra absJ'
          have hlt : j' < g := by omega
          exact Nat.find_min exGone hlt ⟨by omega,absJ'⟩
        have outAtSucc : d' ∉ inboxDeliveryLabels W.toLinks r (W.target core) (j' + 1) :=
          j'Succ ▸ gSpec.2
        rcases label_waits_or_serviced W.toLinks (n := j') (k := j' + 1) (i := W.target core)
            (Nat.le_succ j') inAtJ' with stillIn | ⟨j0,j'j0,j0j'1,u',rtailLbl,evJ0,headLblRep⟩
        · exact (outAtSucc stillIn).elim
        · have j0Eq : j0 = j' := by omega
          subst j0Eq
          cases hOccJ' : inboxOccurrences W.toLinks r (W.target core) j' with
          | nil => simp [inboxDeliveryLabels,hOccJ'] at headLblRep
          | cons first' restOcc' =>
            obtain ⟨d0,q0,m0⟩ := first'
            simp only [inboxDeliveryLabels,hOccJ',List.map_cons,List.cons.injEq] at headLblRep
            have d0Eq : d0 = d' := headLblRep.1
            subst d0
            obtain ⟨_,_,recEq,_⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccJ' ▸ List.mem_cons_self ..)
            have identity := congrArg Prod.fst (Option.some.inj (recRep.symm.trans recEq))
            obtain ⟨pEq,mEq⟩ := PointToPoint.Action.receive.inj identity
            have qEq : q0 = W.reverse core := by
              have := congrArg W.reverse pEq
              simpa [W.reverse_reverse] using this.symm
            subst q0
            subst m0
            have headJ' : (r.stateAt j' (.inl (W.target core))).inbox =
                (W.reverse core,.report w) :: restOcc'.map Prod.snd := by
              have erase := (inbox_occurrences_erase W.toLinks fair.1 (W.target core) j').symm
              rw [hOccJ',List.map_cons] at erase
              exact erase
            have steadyS : NoInstallation r (W.source core) (j + 1) s :=
              fun h hlo hhi => steady h hlo (hhi.trans sn)
            have parForced : (r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core) :=
              core_birth_report_service_must_be_parent fair.1
                ⟨remote,rest,after,atService,head,marked,ready,rank⟩
                aAfter stillQueued sent js ord service hOccJ steadyS sentRep wmRep evJ0 hOccJ'
                ((certified j' j'n).origins (W.target core))
            have notSearchJ' : (r.stateAt j' (.inl (W.target core))).phase ≠ .searching := by
              intro hSearch
              have hInbU : (u' (.inl (W.target core))).inbox =
                  restOcc'.map Prod.snd ++ [(W.reverse core,.report w)] := by
                rw [service_head_effect fair.1.2 evJ0 headJ']
                unfold dispatch receiveReport
                simp [parForced,hSearch,defer]
              have hLenEq : (u' (.inl (W.target core))).inbox.length =
                  ((d',W.reverse core,.report w) :: restOcc').length := by
                rw [hInbU]
                simp
              have hOccSucc : inboxOccurrences W.toLinks r (W.target core) (j' + 1) =
                  restOcc' ++ [(d',W.reverse core,.report w)] := by
                simp only [inboxOccurrences,evJ0,hOccJ',↓reduceIte,hLenEq,List.tail_cons,List.take_succ_cons,
                  List.take_zero]
              have memSucc : d' ∈ inboxDeliveryLabels W.toLinks r (W.target core) (j' + 1) := by
                simp [inboxDeliveryLabels,hOccSucc]
              exact outAtSucc memSucc
            exact Or.inr ⟨steady,s,d',j',w,z,rx',u',restOcc'.map Prod.snd,
              js,sd',d'LtJ',j'n,sentRep,recRep,evJ0,headJ',parForced,notSearchJ'⟩


end DistributedAlgorithms.GHS.Protocol


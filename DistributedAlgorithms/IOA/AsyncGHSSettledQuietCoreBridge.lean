import DistributedAlgorithms.IOA.AsyncGHSFairPositiveFrontierSplit
import DistributedAlgorithms.IOA.AsyncGHSHaltCoreBirth

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

section Fair

variable [Countable Node] [Countable Port]

/-- On an all-settled positive-level quiet minimum frontier (`n, i`), the
active `LogicalParticipationCore W r n i core birth` stages a physical
`.searching` `Initiate` at `birth < n` on `W.reverse core` (at level
`announced := (r.stateAt birth (.inl (W.target core))).level + 1 ≤
completedLevels W r n i`), which is physically sent, delivered, and serviced
at `W.source core` strictly before `n`. Because `W.source core` is `.settled`
at `n`, either `W.source core` physically sends a `Report` on `core` before `n`
(with no subsequent installation) or it undergoes a strictly later `Initiate`
installation before `n`. -/
theorem settled_quiet_core_birth_has_report_or_reinstall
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
    announced ≤ completedLevels W r n i ∧
      (announced = completedLevels W r n i ↔
        (r.stateAt birth (.inl (W.target core))).level =
          completedLevels W r birth (W.target core)) ∧
      ∃ a d j tx rx v tail,
        birth < a ∧ a < d ∧ d < j ∧ j < n ∧
        r.events.get? a = some (.send (W.reverse core) (.initiate announced (W.weight core) .searching),tx) ∧
        r.events.get? d = some (.receive (W.reverse core) (.initiate announced (W.weight core) .searching),rx) ∧
        WireOccurrenceMatch r (W.reverse core) a d ∧
        r.events.get? j = some (.internal (W.source core) (),v) ∧
        (r.stateAt j (.inl (W.source core))).inbox =
          (core,.initiate announced (W.weight core) .searching) :: tail ∧
        ((NoInstallation r (W.source core) (j+1) n ∧
            ∃ s < n, j < s ∧ ∃ w z,
              r.events.get? s = some (.send core (.report w),z)) ∨
          ∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.source core) h q) := by
  dsimp only
  have ⟨ann, annLe, annIff⟩ :=
    coreWitness.origin.has_physical_searching_announcement fair.1 distinct onePort
      coreWitness.earlier forest certified
  refine ⟨annLe, annIff, ?_⟩
  let announced := (r.stateAt birth (.inl (W.target core))).level + 1
  obtain ⟨remote, rest, after, atService, head, marked, ready, rank⟩ := ann
  have weightSymm : W.weight (W.reverse core) = W.weight core := W.weight_reverse core
  have srcRev : W.source (W.reverse core) = W.target core := W.source_reverse core
  have tgtRev : W.target (W.reverse core) = W.source core := W.target_reverse core
  have effect : (after (.inl (W.source (W.reverse core)))).outbox =
      (wake (W.incident (W.source (W.reverse core))) W.weight
        {r.stateAt birth (.inl (W.source (W.reverse core))) with inbox := rest}).outbox ++
        [(W.reverse core, .initiate announced (W.weight core) .searching)] := by
    rw [service_head_effect fair.1.2 atService head]
    change (receiveConnect (W.incident (W.source (W.reverse core))) W.weight
      {r.stateAt birth (.inl (W.source (W.reverse core))) with inbox := rest}
      (W.reverse core) remote).outbox = _
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready), ite_eq_right marked]
    unfold emit
    dsimp only [announced]
    rw [weightSymm, rank]
  have queued : (W.reverse core, .initiate announced (W.weight core) .searching) ∈
      (r.stateAt (birth+1) (.inl (W.target core))).outbox := by
    have start : r.stateAt (birth+1) = after := by simp only [Path.stateAt, atService]
    rw [start, ← srcRev, effect]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨finish, drains⟩ := fair_live_outbox_flush fair (i := W.target core) (first := birth + 1)
    (fun h _ => live h (W.target core))
  obtain ⟨a, aAfter, tx, sent, d, ad, rx, received, ordLen⟩ :=
    drains.member_sent_and_received queued
  have birthLtA : birth < a := aAfter
  have dn : d < n := Nat.lt_of_not_ge (fun afterN => noRecv d afterN _ _ rx received)
  have ord : WireOccurrenceMatch r (W.reverse core) a d :=
    wire_match_of_link_ordinals fair.1 ordLen
  have labelAtSucc : d ∈ inboxDeliveryLabels W.toLinks r (W.source core) (d + 1) := by
    rw [← tgtRev]
    simp [inboxDeliveryLabels, inboxOccurrences, received]
  rcases label_waits_or_serviced W.toLinks (n := d + 1) (k := n) (i := W.source core)
      dn labelAtSucc with stillThere | ⟨j, dj, jn, v, ltail, service, headLabels⟩
  · have inInbox : (core, .initiate announced (W.weight core) .searching) ∈
        (r.stateAt n (.inl (W.source core))).inbox := by
      have memOcc := List.mem_map.mp stillThere
      obtain ⟨⟨d', q', m'⟩, memO, dEq⟩ := memOcc
      dsimp only at dEq
      subst d'
      obtain ⟨_, _, recEq, _⟩ := inbox_occurrence_label_is_delivery W.toLinks memO
      have identity := congrArg Prod.fst (Option.some.inj (received.symm.trans recEq))
      obtain ⟨pEq, mEq⟩ := PointToPoint.Action.receive.inj identity
      have qEq : q' = core := by
        have := congrArg W.reverse pEq
        simpa [W.reverse_reverse] using this.symm
      subst q'
      subst m'
      have erase := inbox_occurrences_erase W.toLinks fair.1 (W.source core) n
      rw [← erase]
      exact List.mem_map.mpr ⟨(d, core, .initiate announced (W.weight core) .searching), memO, rfl⟩
    have defAt := deferred (W.source core) core (.initiate announced (W.weight core) .searching) inInbox
    unfold DeferredAt at defAt
    simp at defAt
  · have headInbox : (r.stateAt j (.inl (W.source core))).inbox =
        (core, .initiate announced (W.weight core) .searching) ::
          (inboxOccurrences W.toLinks r (W.source core) j).tail.map Prod.snd := by
      cases hOcc : inboxOccurrences W.toLinks r (W.source core) j with
      | nil => simp [inboxDeliveryLabels, hOcc] at headLabels
      | cons hd tl =>
        rcases hd with ⟨d', q', m'⟩
        simp only [inboxDeliveryLabels, hOcc, List.map_cons, List.cons.injEq] at headLabels
        obtain ⟨rfl, _⟩ := headLabels
        obtain ⟨_, _, recEq, _⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOcc ▸ List.mem_cons_self ..)
        have identity := congrArg Prod.fst (Option.some.inj (received.symm.trans recEq))
        obtain ⟨pEq, mEq⟩ := PointToPoint.Action.receive.inj identity
        have qEq : q' = core := by
          have := congrArg W.reverse pEq
          simpa [W.reverse_reverse] using this.symm
        subst q'
        subst m'
        have erase := inbox_occurrences_erase W.toLinks fair.1 (W.source core) j
        rw [← erase, hOcc]
        rfl
    refine ⟨a, d, j, tx, rx, v, _, birthLtA, ad, dj, jn, sent, received, ord, service, headInbox, ?_⟩
    by_cases steady : NoInstallation r (W.source core) (j + 1) n
    · have settledN : (r.stateAt n (.inl (W.source core))).phase = .settled :=
        allSettled (W.source core) coreWitness.attached
      obtain ⟨s, sn, js, w, z, _, repSent⟩ :=
        settled_search_epoch_has_report_before_quiet fair service headInbox steady
          ⟨n, jn, le_rfl, settledN⟩ noSend (fun k _ => live k (W.source core))
      exact Or.inl ⟨steady, s, sn, js, w, z, repSent⟩
    · unfold NoInstallation at steady
      push Not at steady
      obtain ⟨h, jh, hn, t', q, level', core', mode', tail', evH, headH⟩ := steady
      exact Or.inr ⟨h, jh, hn, q, t', level', core', mode', tail', evH, headH⟩

end Fair


end DistributedAlgorithms.GHS.Protocol


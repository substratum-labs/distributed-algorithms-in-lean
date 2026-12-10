import DistributedAlgorithms.IOA.AsyncGHSSettledQuietEqualWeightOverlap

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sharpens `early_core_report_service_is_counted_debit`: any early
service `j'' < j` of `(core, .report v_tgt)` at `W.source core` (strictly
before `W.source core` services the core-birth `Initiate` at `j`) forces a
physical `CountedSearchSend` by `W.source core` on `core` at some `reqSend`
strictly between `birth` and `j''` (`birth < reqSend < j'' < j`). -/
theorem early_core_report_has_post_birth_counted_search_send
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
    ∃ reqSend l f mode t,
      birth < reqSend ∧ reqSend < j'' ∧
      r.events.get? reqSend = some (.send core (.initiate l f mode), t) ∧
      CountedSearchSend (G := W.toLinks) r (W.source core) reqSend := by
  obtain ⟨_, ⟨origin⟩⟩ := early_core_report_service_is_counted_debit run cw certified ann
    stillQueued sentA evD wm headOccJ j''LtJ evJ'' headJ''
  have portEq : origin.debit.port = core := by
    have erased := inbox_occurrences_erase W.toLinks run (W.source core) j''
    rw [origin.debit.head, List.map_cons, headJ''] at erased
    exact (Prod.mk.inj (List.cons.inj erased).1).1
  have sendEv : r.events.get? origin.epoch.requestSend =
      some (.send core (.initiate origin.epoch.level origin.epoch.core origin.epoch.mode),
        origin.epoch.sendState) := by
    have h := origin.epoch.sendEvent
    rwa [portEq] at h
  have birthLtReq : birth < origin.epoch.requestSend := by
    by_contra hle
    have leBirth : origin.epoch.requestSend ≤ birth := Nat.le_of_not_gt hle
    have adj := (certified origin.epoch.requestSend).completedInitiate _ _ _ _ _ sendEv
    exact cw.origin.fresh (completed_join_graph_mono W leBirth adj)
  exact ⟨origin.epoch.requestSend, origin.epoch.level, origin.epoch.core, origin.epoch.mode,
    origin.epoch.sendState, birthLtReq, origin.before, sendEv, origin.counted⟩


end DistributedAlgorithms.GHS.Protocol


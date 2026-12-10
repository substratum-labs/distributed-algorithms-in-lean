import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A probe physically sent before the transmission of a Connect-generated
announcement at the same node precedes even the announcement's staging. -/
theorem earlier_test_send_precedes_connect_announcement_staging
    (run : r.IsExecution (network G)) {i p e a b k l f level core remote ta tb tail}
    (test : r.events.get? a = some (.send p (.test l f),ta))
    (owns : G.source p = i)
    (stage : r.events.get? b = some (.internal i (),tb))
    (head : (r.stateAt b (.inl i)).inbox = (e,.connect remote) :: tail)
    (earlier : a < k)
    (stays : ∀ j, b < j → j ≤ k →
      (e,Packet.initiate level core .searching) ∈ (r.stateAt j (.inl i)).outbox) :
    a < b := by
  have empty {j t} (localService : r.events.get? j = some (.internal i (),t)) :
      (r.stateAt j (.inl i)).outbox = [] := by
    have part : Participates (process G i) (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) :=
      (run.2 j _ t localService).2 (.inl i)
    have move : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
    exact move.2.2.2.2.1
  by_contra! notBefore
  rcases notBefore.eq_or_lt with same | bBefore
  · subst b
    have clash := congrArg Prod.fst (Option.some.inj (test.symm.trans stage))
    cases clash
  · have queued := sent_packet_in_outbox run test
    rw [owns] at queued
    obtain ⟨j,testBefore,u,q,packet,rest,origin,probeHead,cause,window⟩ :=
      staged_test_has_current_metadata run a queued
    rcases lt_trichotomy j b with stagedBefore | same | stagedAfter
    · exact (List.not_mem_nil ((empty stage) ▸ (window b stagedBefore bBefore.le).1)).elim
    · subst j
      have clash := congrArg Prod.snd (List.cons.inj (probeHead.symm.trans head)).1
      cases cause <;> cases clash
    · exact (List.not_mem_nil ((empty origin) ▸
        stays j stagedAfter (testBefore.trans earlier).le)).elim


end DistributedAlgorithms.GHS.Protocol


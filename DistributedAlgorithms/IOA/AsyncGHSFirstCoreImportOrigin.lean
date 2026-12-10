import DistributedAlgorithms.IOA.AsyncGHSCrossedProbeFirstCoreImport

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The ordinary import is staged by forwarding a matching Initiate
from a different input, or by strictly absorbing a Connect on its
outgoing port. It does not come from a successor announcement. -/
theorem FirstCoreEntryAcrossCut.has_forward_or_absorption_origin
    (run : r.IsExecution (network W.toLinks))
    {e anchor observed core} (entry : FirstCoreEntryAcrossCut W r e anchor observed core) :
    ∃ stage < entry.sendAt, ∃ state,
      r.events.get? stage = some (.internal (W.target e) (),state) ∧
      ((∃ input tail, input ≠ W.reverse e ∧
          (r.stateAt stage (.inl (W.target e))).inbox =
            (input,.initiate entry.level core entry.mode) :: tail ∧
          ∃ a d, a < d ∧ d < stage ∧ ∃ t u,
            r.events.get? a = some (.send (W.reverse input) (.initiate entry.level core entry.mode),t) ∧
            r.events.get? d = some (.receive (W.reverse input) (.initiate entry.level core entry.mode),u) ∧
            WireOccurrenceMatch r (W.reverse input) a d) ∨
        (∃ tag tail, (r.stateAt stage (.inl (W.target e))).inbox = (W.reverse e,.connect tag) :: tail ∧
          tag < (wake (W.incident (W.target e)) W.weight
            {r.stateAt stage (.inl (W.target e)) with inbox := tail}).level ∧
          JoinCompletedAt W.toLinks r e stage)) := by
  obtain ⟨stage,before,state,event,_,cause⟩ := sent_initiate_handler_cases run entry.sent
  rw [W.source_reverse] at event
  refine ⟨stage,before,state,event,?_⟩
  rcases cause with ⟨_,input,tail,other,head⟩ | ⟨tag,tail,head,_,absorbs | successor⟩
  · rw [W.source_reverse] at head
    obtain ⟨d,dj,_,u,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨a,ad,t,sent,ordinal⟩ := receive_has_wire_occurrence run received
    exact Or.inl ⟨input,tail,other,head,a,d,ad,dj,t,u,sent,received,ordinal⟩
  · rw [W.source_reverse] at head absorbs
    exact Or.inr ⟨tag,tail,head,absorbs.1,tag,state,tail,event,head,Or.inl absorbs.1⟩
  · have impossible := successor.2.1
    rw [W.source_reverse,entry.levelAtSend] at impossible
    exact (Nat.ne_of_lt (Nat.lt_succ_self entry.level) impossible).elim

/-- If a direct absorption produced the crossing Initiate, the
service is exactly the first forward completion or strictly after
a first reverse completion. -/
theorem FirstCoreEntryAcrossCut.origin_at_connecting_service
    (run : r.IsExecution (network W.toLinks))
    {e h anchor observed core} (entry : FirstCoreEntryAcrossCut W r e anchor observed core)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (first : JoinCompletedAt W.toLinks r e h ∨ JoinCompletedAt W.toLinks r (W.reverse e) h) :
    (∃ stage < entry.sendAt, ∃ state input tail,
      r.events.get? stage = some (.internal (W.target e) (),state) ∧ input ≠ W.reverse e ∧
      (r.stateAt stage (.inl (W.target e))).inbox =
        (input,.initiate entry.level core entry.mode) :: tail) ∨
    (∃ stage < entry.sendAt, JoinCompletedAt W.toLinks r e stage ∧
      (stage = h ∧ JoinCompletedAt W.toLinks r e h ∨
        h < stage ∧ JoinCompletedAt W.toLinks r (W.reverse e) h)) := by
  obtain ⟨stage,send,state,event,⟨p,tail,other,head,_⟩ | ⟨_,_,_,_,done⟩⟩ :=
    entry.has_forward_or_absorption_origin run
  · exact Or.inl ⟨stage,send,state,p,tail,event,other,head⟩
  · refine Or.inr ⟨stage,send,done,?_⟩
    rcases first with forward | reverse
    · have forwardCompletion := forward
      obtain ⟨_,_,_,event₁,head₁,completed₁⟩ := done
      obtain ⟨_,_,_,event₂,head₂,completed₂⟩ := forward
      exact Or.inl ⟨completed_connect_index_unique run event₁ head₁ completed₁ event₂ head₂ completed₂,forwardCompletion⟩
    · have neq : stage ≠ h := by
        intro same
        subst stage
        have ports := completed_join_event_unique done reverse
        have sameNode := congrArg W.source ports
        rw [W.source_reverse] at sameNode
        exact ((W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩).ne sameNode
      have notEarlier : ¬ stage < h := fun earlier =>
        fresh (Or.inl ⟨e,rfl,rfl,stage,earlier,done⟩)
      exact Or.inr ⟨lt_of_le_of_ne (Nat.le_of_not_gt notEarlier) (Ne.symm neq),reverse⟩


end DistributedAlgorithms.GHS.Protocol


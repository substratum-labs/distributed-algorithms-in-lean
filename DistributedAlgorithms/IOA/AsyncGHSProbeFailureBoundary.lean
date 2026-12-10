import DistributedAlgorithms.IOA.AsyncGHSFirstSafetyViolation
import DistributedAlgorithms.IOA.AsyncGHSCorelessTraffic
import DistributedAlgorithms.IOA.AsyncGHSSearchingInitiate
import DistributedAlgorithms.IOA.AsyncGHSSettledInitiate

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- External control does not change any queue count used by the probe
invariant. Wake adds only a Connect, and Basic-to-Branch does not
change whether the port is Rejected. -/
private theorem control_probe_fields (run : r.IsExecution (network G)) {n i t a}
    (event : r.events.get? n = some (a,t))
    (control : (∃ j, a = .invoke j ()) ∨ ∃ j, a = .stop j) :
    (t (.inl i)).inbox = (r.stateAt n (.inl i)).inbox ∧
      (∀ p, (t (.inl i)).status p = .rejected ↔
        (r.stateAt n (.inl i)).status p = .rejected) ∧
      ∀ p selectPacket, selectPacket (.connect 0) = false →
        (portPayloads p (t (.inl i)).outbox).countP selectPacket =
          (portPayloads p (r.stateAt n (.inl i)).outbox).countP selectPacket := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) := (run.2 _ _ t event).2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
    exact ⟨rfl,fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  · have move : localStep G i (r.stateAt n (.inl i)) a (t (.inl i)) := part
    rcases control with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨_,effect⟩ := move
      rw [effect]
      let s := r.stateAt n (.inl i)
      have unchanged : s.inbox = s.inbox ∧ (∀ p, s.status p = .rejected ↔ s.status p = .rejected) ∧
          ∀ (p : Port) (selectPacket : Packet → Bool), selectPacket (.connect 0) = false →
            (portPayloads p s.outbox).countP selectPacket = (portPayloads p s.outbox).countP selectPacket :=
        ⟨rfl,fun _ => Iff.rfl,fun _ _ _ => rfl⟩
      change (wakeInput G i s).inbox = s.inbox ∧
        (∀ p, (wakeInput G i s).status p = .rejected ↔ s.status p = .rejected) ∧
        ∀ p selectPacket, selectPacket (.connect 0) = false →
          (portPayloads p (wakeInput G i s).outbox).countP selectPacket =
            (portPayloads p s.outbox).countP selectPacket
      by_cases stopped : s.stopped = true
      · have same : wakeInput G i s = s := ite_eq_left stopped
        rw [same]
        exact unchanged
      · have afterWake : wakeInput G i s = wake (G.incident i) G.weight s := ite_eq_right stopped
        rw [afterWake]
        by_cases asleep : s.phase = .asleep
        · have basic (p : Port) : s.status p = .basic := (sleeping_quiet_at run n i asleep).2.2 p
          have awakened : wake (G.incident i) G.weight s =
              (match least G.weight (G.incident i) with
              | none => {s with phase := .halted}
              | some p => emit (select {s with phase := .settled,level := 0,reportsDue := 0} p)
                  p (.connect 0)) := ite_eq_left asleep
          rw [awakened]
          cases choice : least G.weight (G.incident i) with
          | none => exact unchanged
          | some chosen =>
            refine ⟨rfl,?_,?_⟩
            · intro p
              by_cases atChoice : p = chosen
              · subst p
                simp [emit,select,basic]
              · simp [emit,select,Function.update_of_ne atChoice,basic]
            · intro p selectPacket skips
              by_cases atChoice : chosen = p
              · simp [emit,select,portPayloads,List.countP_append,atChoice,skips]
              · simp [emit,select,portPayloads,atChoice]
        · have same : wake (G.incident i) G.weight s = s := ite_eq_right asleep
          rw [same]
          exact unchanged
    · obtain ⟨_,effect⟩ := move
      rw [effect]
      exact ⟨rfl,fun _ => Iff.rfl,fun _ _ _ => rfl⟩

/-- Invocation and stop preserve probe accounting just as physical
transport does. -/
theorem control_preserves_probe_messages
    (run : r.IsExecution (network G)) {n t a}
    (event : r.events.get? n = some (a,t))
    (control : (∃ i, a = .invoke i ()) ∨ ∃ i, a = .stop i)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  have step := run.2 n _ t event
  have internalImpossible (i : Node) : a ≠ .internal i () := by
    rcases control with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> intro wrong <;> cases wrong
  have wireSame (p : Port) : wirePackets t p = wirePackets (r.stateAt n) p := by
    apply wire_other_step G step
    all_goals (rcases control with ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> intro _ _ wrong <;> cases wrong
  have countSame (p : Port) (selectPacket : Packet → Bool)
      (skips : selectPacket (.connect 0) = false) :
      countOn G t p selectPacket = countOn G (r.stateAt n) p selectPacket := by
    have inboxSame := (control_probe_fields run (i := G.target p) event control).1
    have outboxSame := (control_probe_fields run (i := G.source p) event control).2.2 p selectPacket skips
    simp only [countOn,pendingOn,List.countP_append,inboxSame,wireSame,outboxSame]
  intro p
  rw [network_testing_unchanged step (internalImpossible (G.source p))]
  have localStatus := (control_probe_fields run (i := G.source p) event control).2.1 p
  have reverseStatus := (control_probe_fields run (i := G.target p) event control).2.1 (G.reverse p)
  simpa only [probeMessages,localStatus,reverseStatus,countSame _ testPacket rfl,countSame _ testReply rfl]
    using (before p)

/-- The first failed probe-count boundary is produced by an actual
local inbox service, not by delivery, send, wake, stop, or stuttering. -/
theorem first_probe_count_failure_has_internal_service
    (run : r.IsExecution (network G)) {n}
    (counts : ∀ j < n, ProbeMessageInvariant G (r.stateAt j))
    (fails : ¬ ProbeMessageInvariant G (r.stateAt n)) :
    ∃ k i p packet tail t, n = k+1 ∧
      r.events.get? k = some (.internal i (),t) ∧
      (r.stateAt k (.inl i)).inbox = (p,packet) :: tail := by
  cases n with
  | zero => exact (fails (probe_messages_initial G run.1)).elim
  | succ k =>
    have before := counts k (Nat.lt_succ_self _)
    cases event : r.events.get? k with
    | none => exact (fails (by simpa only [Path.stateAt,event] using before)).elim
    | some result =>
      obtain ⟨action,t⟩ := result
      have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      have actual := run.2 k action t event
      cases action with
      | respond _ x => exact x.elim
      | send =>
        exact (fails (post.symm ▸ probe_messages_invariant_send G actual before)).elim
      | receive =>
        exact (fails (post.symm ▸ probe_messages_invariant_receive G actual before)).elim
      | invoke i x =>
        cases x
        exact (fails (post.symm ▸ control_preserves_probe_messages run event (Or.inl ⟨i,rfl⟩) before)).elim
      | stop i =>
        exact (fails (post.symm ▸ control_preserves_probe_messages run event (Or.inr ⟨i,rfl⟩) before)).elim
      | internal i x =>
        cases x
        have part : Participates (process G i) (r.stateAt k (.inl i))
            (.internal i ()) (t (.inl i)) := actual.2 (.inl i)
        have service : localStep G i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
          simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
        cases head : (r.stateAt k (.inl i)).inbox with
        | nil => exact (service.2.2.2.1 head).elim
        | cons entry tail =>
          obtain ⟨p,packet⟩ := entry
          exact ⟨k,i,p,packet,tail,t,rfl,event,head⟩

/-- A nonparent Report debits the child counter and can relay a
Report, which is outside the probe traffic counted by the invariant. -/
theorem nonparent_report_preserves_probe_messages
    (run : r.IsExecution (network G)) {n i p t tail value}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.report value) :: tail)
    (notParent : (r.stateAt n (.inl i)).parent ≠ some p)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  let s := r.stateAt n (.inl i)
  let debit := {s with inbox := tail,reportsDue := s.reportsDue - 1}
  let updated := updateBest debit p value
  have effect : (t (.inl i)) = relayReport updated := by
    simpa only [dispatch,receiveReport,ite_eq_left notParent] using service_head_effect run.2 event head
  have fields : updated.inbox = tail ∧ updated.testing = s.testing ∧
      updated.status = s.status ∧ updated.outbox = s.outbox := by
    unfold updated updateBest
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have unchanged : (t (.inl i)).inbox = tail ∧ (t (.inl i)).testing = s.testing ∧
      (t (.inl i)).status = s.status ∧
      ∀ q selects, (∀ v, selects (.report v) = false) →
        (portPayloads q (t (.inl i)).outbox).countP selects =
          (portPayloads q s.outbox).countP selects := by
    rw [effect]
    unfold relayReport
    split
    · split
      · exact ⟨fields.1,fields.2.1,fields.2.2.1,fun q selects _ => by rw [fields.2.2.2]⟩
      · rename_i port _
        refine ⟨fields.1,fields.2.1,fields.2.2.1,?_⟩
        intro q selects quiet
        by_cases same : port = q
        · simp [emit,portPayloads,List.countP_append,fields.2.2.2,same,quiet]
        · simp [emit,portPayloads,fields.2.2.2,same]
    · exact ⟨fields.1,fields.2.1,fields.2.2.1,fun _ _ _ => by rw [fields.2.2.2]⟩
  have step := run.2 n _ t event
  have sameStatus (j : Node) : (t (.inl j)).status = (r.stateAt n (.inl j)).status := by
    by_cases same : i = j
    · subst j
      exact unchanged.2.2.1
    · rw [internal_other_node G step same]
  have sameSlot (j : Node) : (t (.inl j)).testing = (r.stateAt n (.inl j)).testing := by
    by_cases same : i = j
    · subst j
      exact unchanged.2.1
    · rw [internal_other_node G step same]
  have sameCount (q : Port) (selects : Packet → Bool) (quiet : ∀ v, selects (.report v) = false) :
      countOn G t q selects = countOn G (r.stateAt n) q selects := by
    have outbox :
        (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
        (portPayloads q (r.stateAt n (.inl (G.source q))).outbox).countP selects + 0 := by
      by_cases same : i = G.source q
      · rw [← same,Nat.add_zero]
        exact unchanged.2.2.2 q selects quiet
      · rw [internal_other_node G step same,Nat.add_zero]
    simpa [quiet] using
      serviced_head_count G run event head unchanged.1 q selects 0 outbox
  intro p
  rw [sameSlot]
  simpa only [probeMessages,sameStatus,sameCount _ testPacket (fun _ => rfl),
    sameCount _ testReply (fun _ => rfl)] using before p

/-- The packet kinds still able to cause the first count failure
after discharging the known preserving service branches. -/
def UnresolvedProbeHandler (s : State Port) (p : Port) : Packet → Prop
  | .accept | .reject | .initiate _ _ .settled => False
  | .initiate _ _ .searching => s.testing ≠ none
  | .test level _ => s.core ≠ none ∧ level ≤ s.level
  | .report _ => s.parent = some p ∧ s.phase ≠ .searching
  | .connect _ | .changeRoot => True

theorem first_probe_count_failure_has_unresolved_handler
    (run : r.IsExecution (network G)) {n}
    (counts : ∀ j < n, ProbeMessageInvariant G (r.stateAt j))
    (fails : ¬ ProbeMessageInvariant G (r.stateAt n)) :
    ∃ k i p packet tail t, n = k+1 ∧
      r.events.get? k = some (.internal i (),t) ∧
      (r.stateAt k (.inl i)).inbox = (p,packet) :: tail ∧
      UnresolvedProbeHandler (r.stateAt k (.inl i)) p packet := by
  obtain ⟨k,i,p,packet,tail,t,rfl,event,head⟩ :=
    first_probe_count_failure_has_internal_service run counts fails
  have before := counts k (Nat.lt_succ_self _)
  have next : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
  have bad : ¬ ProbeMessageInvariant G t := next ▸ fails
  refine ⟨k,i,p,packet,tail,t,rfl,event,head,?_⟩
  cases packet with
  | accept => exact bad (accept_service_matches_and_preserves G run event head before).2
  | reject => exact bad (reject_service_matches_and_preserves G run event head before).2
  | initiate level core mode =>
    cases mode with
    | settled => exact bad (settled_initiate_preserves_probe_messages G run event head before)
    | searching =>
      exact fun empty => bad (searching_initiate_preserves_of_empty_slot G run event head empty before)
  | test level core =>
    have named : (r.stateAt k (.inl i)).core ≠ none :=
      fun empty => bad (coreless_test_preserves_probe_messages run event head empty before)
    have awake : (r.stateAt k (.inl i)).phase ≠ .asleep :=
      fun asleep => named (sleeping_core_invariant.stateAt run k i asleep)
    exact ⟨named,Nat.le_of_not_gt
      (fun early => bad (awake_deferred_test_preserves_probe_messages G run.2 event head awake early before))⟩
  | report value =>
    have parent : (r.stateAt k (.inl i)).parent = some p :=
      Classical.byContradiction fun other => bad (nonparent_report_preserves_probe_messages run event head other before)
    exact ⟨parent,fun searching =>
      bad (deferred_parent_report_preserves_probe_messages G run.2 event head parent searching before)⟩
  | connect | changeRoot => trivial


end DistributedAlgorithms.GHS.Protocol


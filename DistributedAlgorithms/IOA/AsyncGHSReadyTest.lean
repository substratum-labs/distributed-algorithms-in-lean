import DistributedAlgorithms.IOA.AsyncGHSProtocolMessages

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

private def explicitTestReply (reject : Bool) : Packet :=
  if reject then .reject else .accept

private def replyToTest (s : State Port) (p : Port) (reject : Bool) : State Port :=
  emit (if reject then rejectBasic s p else s) p (explicitTestReply reject)

private theorem reply_keeps_slot (s : State Port) (p : Port) (reject : Bool) :
    (replyToTest s p reject).testing = s.testing := by
  cases reject
  · rfl
  · unfold replyToTest rejectBasic
    simp only [↓reduceIte]
    split <;> rfl

private theorem reply_keeps_inbox (s : State Port) (p : Port) (reject : Bool) :
    (replyToTest s p reject).inbox = s.inbox := by
  cases reject
  · rfl
  · unfold replyToTest rejectBasic
    simp only [↓reduceIte]
    split <;> rfl

private theorem reply_outbox (s : State Port) (p : Port) (reject : Bool) :
    (replyToTest s p reject).outbox = s.outbox ++ [(p,explicitTestReply reject)] := by
  cases reject
  · rfl
  · unfold replyToTest rejectBasic
    simp only [↓reduceIte]
    split <;> rfl

private theorem reply_status_off (s : State Port) {p q : Port} (reject : Bool)
    (different : q ≠ p) : (replyToTest s p reject).status q = s.status q := by
  cases reject
  · rfl
  · unfold replyToTest rejectBasic
    simp only [↓reduceIte]
    split <;> simp [emit, different]

private theorem reply_status_accept (s : State Port) (p : Port) :
    (replyToTest s p false).status = s.status := rfl

/-- A ready Test with a different core consumes the head and sends Accept.
A ready same-core Test sends an explicit Reject when this is not our
outstanding-test port. In each case the receiver was already awake. -/
private theorem explicit_reply_after
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test level core) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : level ≤ (r.stateAt n (.inl i)).level)
    (reject : Bool)
    (answer : if reject then core = (r.stateAt n (.inl i)).core ∧
      (r.stateAt n (.inl i)).testing ≠ some p
      else core ≠ (r.stateAt n (.inl i)).core) :
    (t (.inl i) : State Port) =
      replyToTest {r.stateAt n (.inl i) with inbox := tail} p reject := by
  have effected := service_head_effect run event head
  cases reject
  · have foreign : core ≠ (r.stateAt n (.inl i)).core := answer
    simp only [dispatch, receiveTest, wake, ite_eq_right awake, ite_eq_right (Nat.not_lt.mpr ready),
      ite_eq_left foreign] at effected
    exact effected
  · have same : core = (r.stateAt n (.inl i)).core := answer.1
    have other : (r.stateAt n (.inl i)).testing ≠ some p := answer.2
    simp only [dispatch, receiveTest, wake, ite_eq_right awake, ite_eq_right (Nat.not_lt.mpr ready),
      ite_eq_right (Classical.not_not.mpr same), ite_eq_right other] at effected
    exact effected

set_option maxHeartbeats 550000 in
private theorem explicit_test_reply_preserves
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test level core) :: tail)
    (reject : Bool)
    (after : (t (.inl i) : State Port) =
      replyToTest {r.stateAt n (.inl i) with inbox := tail} p reject)
    (ifMarking : reject = true → (r.stateAt n (.inl i)).testing ≠ some p)
    (senderActive : (r.stateAt n (.inl (G.target p))).status (G.reverse p) ≠ .rejected)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  let s := r.stateAt n
  have step := run.2 n _ t event
  obtain ⟨owns, incomingTest⟩ := buffered_count_positive G run n
    (head ▸ List.mem_cons_self (a := (p, Packet.test level core)) (l := tail)) testPacket rfl
  have owner (c : Config Node Port) : (c (.inl (G.source p)) : State Port) = c (.inl i) :=
    congrArg (fun j : Node => (c (.inl j) : State Port)) owns
  have remote (c : Config Node Port) :
      (c (.inl (G.source (G.reverse p))) : State Port) = c (.inl (G.target p)) :=
    congrArg (fun j : Node => (c (.inl j) : State Port)) (G.source_reverse p)
  have senderBefore : (s (.inl (G.source (G.reverse p)))).status (G.reverse p) ≠ .rejected := by
    rw [remote s]
    exact senderActive
  have noOtherTest (marking : reject = true)
      (active : (s (.inl (G.source p))).status p ≠ .rejected) :
      countOn G s p testPacket = 0 := by
    have zero := before p
    rw [owner (r.stateAt n), ite_eq_right (ifMarking marking)] at zero
    unfold probeMessages at zero
    change ((r.stateAt n) (.inl (G.source p))).status p ≠ .rejected at active
    simp only [ite_eq_right active] at zero
    change _ = 0 at zero
    change countOn G (r.stateAt n) p testPacket = 0
    omega
  have noMarkAlias (marking : reject = true) : G.reverse p ≠ p := by
    intro same
    have active : (s (.inl (G.source p))).status p ≠ .rejected := same ▸ senderBefore
    have zero := noOtherTest marking active
    rw [same] at incomingTest
    change 0 < countOn G s p testPacket at incomingTest
    omega
  have inbox : (t (.inl i)).inbox = tail := by
    rw [after]
    exact reply_keeps_inbox _ _ _
  have outbox (q : Port) (selects : Packet → Bool) :
      (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
        (portPayloads q (r.stateAt n (.inl (G.source q))).outbox).countP selects +
          (if q = p ∧ selects (explicitTestReply reject) = true then 1 else 0) := by
    by_cases same : i = G.source q
    · rw [← same, after, reply_outbox]
      by_cases addressed : q = p
      · subst q
        simp [portPayloads, List.countP_cons]
      · simp [portPayloads, addressed, Ne.symm addressed]
    · rw [internal_other_node G step same]
      have different : q ≠ p := fun eq => same (owns.symm.trans (eq ▸ rfl))
      simp [different]
  have testCounts (q : Port) :
      countOn G t q testPacket + (if q = G.reverse p then 1 else 0) =
        countOn G s q testPacket := by
    have act := serviced_head_count G run event head inbox q testPacket _ (outbox q testPacket)
    have inv : G.reverse q = p ↔ q = G.reverse p := by
      constructor
      · intro h
        simpa only [G.reverse_reverse] using congrArg G.reverse h
      · intro h
        rw [h, G.reverse_reverse]
    cases reject <;> simpa [testPacket, explicitTestReply, inv, s] using act
  have replyCounts (q : Port) :
      countOn G t q testReply = countOn G s q testReply + (if q = p then 1 else 0) := by
    have act := serviced_head_count G run event head inbox q testReply _ (outbox q testReply)
    cases reject <;> simpa [testReply, explicitTestReply, s] using act
  have statusEq (q : Port) (off : q ≠ p ∨ reject = false) :
      (t (.inl (G.source q))).status q = (s (.inl (G.source q))).status q := by
    by_cases here : i = G.source q
    · rw [← here, after]
      rcases off with different | accept
      · exact reply_status_off _ _ different
      · rw [accept]
        exact congrFun (reply_status_accept _ _) q
    · rw [internal_other_node G step here]
  have senderStill : (t (.inl (G.source (G.reverse p)))).status (G.reverse p) ≠ .rejected := by
    have off : G.reverse p ≠ p ∨ reject = false := by
      cases flag : reject
      · exact Or.inr rfl
      · exact Or.inl (noMarkAlias flag)
    rw [statusEq _ off]
    exact senderBefore
  have rejectedCount (q : Port) :
      (if (t (.inl (G.source q))).status q = .rejected then countOn G t q testPacket else 0) =
      (if (s (.inl (G.source q))).status q = .rejected then countOn G s q testPacket else 0) := by
    by_cases used : q = G.reverse p
    · subst q
      simp [senderBefore,senderStill]
    · have untouched : countOn G t q testPacket = countOn G s q testPacket := by
        simpa [used] using testCounts q
      rw [untouched]
      by_cases on : q = p
      · subst q
        cases flag : reject
        · rw [statusEq p (Or.inr flag)]
        · by_cases oldRejected : (s (.inl (G.source p))).status p = .rejected
          · have remains : (t (.inl (G.source p))).status p = .rejected := by
              rw [owner t, after]
              have initial : (s (.inl i)).status p = .rejected := owner s ▸ oldRejected
              simp [replyToTest, rejectBasic, emit, flag, s, initial]
            simp [oldRejected, remains]
          · rw [noOtherTest flag oldRejected]
            simp
      · rw [statusEq q (Or.inl on)]
  have forward (q : Port) :
      (if (t (.inl (G.source q))).status q = .rejected then 0 else countOn G t q testPacket) +
        (if q = G.reverse p then 1 else 0) =
      (if (s (.inl (G.source q))).status q = .rejected then 0 else countOn G s q testPacket) := by
    have partition (c : Config Node Port) :
        (if (c (.inl (G.source q))).status q = .rejected then 0 else countOn G c q testPacket) +
          (if (c (.inl (G.source q))).status q = .rejected then countOn G c q testPacket else 0) =
          countOn G c q testPacket := by
      split <;> simp
    have newTotal := partition t
    have oldTotal := partition s
    have rejected := rejectedCount q
    have tests := testCounts q
    dsimp only [s] at oldTotal rejected tests ⊢
    omega
  have equalCounts (q : Port) : probeMessages G t q = probeMessages G s q := by
    have outgoing := forward q
    have incoming := replyCounts (G.reverse q)
    have crossed := rejectedCount (G.reverse q)
    have backwards (c : Config Node Port) :
        (c (.inl (G.source (G.reverse q))) : State Port) = c (.inl (G.target q)) :=
      congrArg (fun j : Node => (c (.inl j) : State Port)) (G.source_reverse q)
    have paired : G.reverse q = p ↔ q = G.reverse p := by
      constructor
      · intro h
        simpa only [G.reverse_reverse] using congrArg G.reverse h
      · intro h
        rw [h, G.reverse_reverse]
    simp only [paired] at incoming
    unfold probeMessages
    rw [← backwards t, ← backwards s, crossed]
    omega
  intro q
  rw [equalCounts]
  have slotSame : (t (.inl (G.source q))).testing = (s (.inl (G.source q))).testing := by
    by_cases same : i = G.source q
    · rw [← same, after]
      exact reply_keeps_slot _ _ _
    · rw [internal_other_node G step same]
  rw [slotSame]
  exact before q

/-- An explicit foreign Accept retains the sender's protocol credit. The
sender's active status is a separate fragment consistency obligation. -/
theorem awake_foreign_test_preserves
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test level core) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : level ≤ (r.stateAt n (.inl i)).level)
    (foreign : core ≠ (r.stateAt n (.inl i)).core)
    (senderActive : (r.stateAt n (.inl (G.target p))).status (G.reverse p) ≠ .rejected)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  have after := explicit_reply_after G run.2 event head awake ready false foreign
  exact explicit_test_reply_preserves G run event head false after (fun flag => by cases flag) senderActive before

/-- A ready same-core Test on a different port from the receiver's slot
generates an explicit Reject and preserves the count invariant. The sender
cannot already be Rejected on this edge: that would make the incoming Test
the receiver's crossed reply and force the local slot to be this port. -/
theorem awake_same_core_test_preserves
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test level core) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : level ≤ (r.stateAt n (.inl i)).level)
    (same : core = (r.stateAt n (.inl i)).core)
    (other : (r.stateAt n (.inl i)).testing ≠ some p)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  obtain ⟨owned, incomingTest⟩ := buffered_count_positive G run n
    (head ▸ List.mem_cons_self (a := (p, Packet.test level core)) (l := tail)) testPacket rfl
  have senderActive : (r.stateAt n (.inl (G.target p))).status (G.reverse p) ≠ .rejected := by
    intro senderRejected
    have owner : (r.stateAt n (.inl (G.source p)) : State Port) = r.stateAt n (.inl i) :=
      congrArg (fun j : Node => (r.stateAt n (.inl j) : State Port)) owned
    have zero := before p
    rw [owner, ite_eq_right other] at zero
    unfold probeMessages at zero
    rw [ite_eq_left senderRejected] at zero
    omega
  have after := explicit_reply_after G run.2 event head awake ready true ⟨same,other⟩
  exact explicit_test_reply_preserves G run event head true after (fun _ => other) senderActive before


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSProtocolMessages

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

/-- The selected retry, if any, and the fields of the actual handler
poststate relevant to protocol-message accounting. -/
structure RetryUpdate (s t : Config Node Port) (i : Node) (p : Port)
    (tail : List (Port × Packet)) where
  retry : Option Port
  inbox : (t (.inl i)).inbox = tail
  slot : (t (.inl i)).testing = retry
  status : (t (.inl i)).status = (rejectBasic (s (.inl i)) p).status
  valid : ∀ q, retry = some q → G.source q = i ∧ (t (.inl i)).status q = .basic
  stagedTest : ∀ q, retry = some q →
    (t (.inl i)).outbox = (s (.inl i)).outbox ++ [(q, .test (s (.inl i)).level (s (.inl i)).core)]
  stagedReport : retry = none →
    (t (.inl i)).outbox = (s (.inl i)).outbox ∨
      ∃ q v, (t (.inl i)).outbox = (s (.inl i)).outbox ++ [(q,.report v)]

private theorem reject_preserves_fields (s : State Port) (p : Port) :
    (rejectBasic s p).inbox = s.inbox ∧ (rejectBasic s p).outbox = s.outbox ∧
    (rejectBasic s p).level = s.level ∧ (rejectBasic s p).core = s.core := by
  unfold rejectBasic
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem reject_status_pop (s : State Port) (tail : List (Port × Packet)) (p : Port) :
    (rejectBasic {s with inbox := tail} p).status = (rejectBasic s p).status := by
  unfold rejectBasic
  split <;> rfl

omit [DecidableEq Node] [DecidableEq Port] in
private theorem relay_fields (s : State Port) :
    (relayReport s).inbox = s.inbox ∧ (relayReport s).testing = s.testing ∧
    (relayReport s).status = s.status ∧
    ((relayReport s).outbox = s.outbox ∨
      ∃ q v, (relayReport s).outbox = s.outbox ++ [(q, .report v)]) := by
  unfold relayReport
  split
  · split
    · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
    · exact ⟨rfl,rfl,rfl,Or.inr ⟨_,_,rfl⟩⟩
  · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩

omit [DecidableEq Node] in
theorem retry_update_of_effect {s t : Config Node Port} {i p tail}
    (after : (t (.inl i) : State Port) =
      probe (G.incident i) G.weight (rejectBasic {s (.inl i) with inbox := tail} p)) :
    Nonempty (RetryUpdate G s t i p tail) := by
  let prior : State Port := s (.inl i)
  let marked := rejectBasic {prior with inbox := tail} p
  have effected : (t (.inl i) : State Port) = probe (G.incident i) G.weight marked := after
  have fields := reject_preserves_fields {prior with inbox := tail} p
  have statuses : marked.status = (rejectBasic prior p).status := reject_status_pop prior tail p
  unfold probe at effected
  split at effected
  · have done := relay_fields {marked with testing := none}
    refine ⟨{
      retry := none
      inbox := ?_
      slot := ?_
      status := ?_
      valid := fun _ impossible => by cases impossible
      stagedTest := fun _ impossible => by cases impossible
      stagedReport := fun _ => ?_ }⟩
    · exact (congrArg State.inbox effected).trans (done.1.trans fields.1)
    · exact (congrArg State.testing effected).trans done.2.1
    · exact (congrArg State.status effected).trans (done.2.2.1.trans statuses)
    · rw [effected]
      exact done.2.2.2.imp
        (fun same => same.trans fields.2.1)
        (fun ⟨q,v,eq⟩ => ⟨q,v,eq.trans (congrArg (· ++ [(q, .report v)]) fields.2.1)⟩)
  · rename_i q picked
    obtain ⟨inList,_⟩ := least_spec G.weight picked
    obtain ⟨incident, basic⟩ := List.mem_filter.mp inList
    refine ⟨{
      retry := some q
      inbox := (congrArg State.inbox effected).trans fields.1
      slot := congrArg State.testing effected
      status := (congrArg State.status effected).trans statuses
      valid := ?_
      stagedTest := ?_
      stagedReport := fun impossible => by cases impossible }⟩
    · intro d same
      have eq := Option.some.inj same
      subst d
      refine ⟨(G.incident_exact i q).mp incident, ?_⟩
      exact (congrArg (fun z : State Port => z.status q) effected).trans (beq_iff_eq.mp basic)
    · intro d same
      have eq := Option.some.inj same
      subst d
      rw [effected]
      change marked.outbox ++ [(q, .test marked.level marked.core)] =
        prior.outbox ++ [(q, .test prior.level prior.core)]
      rw [fields.2.1, fields.2.2.1, fields.2.2.2]

theorem reject_update {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.reject) :: tail) :
    Nonempty (RetryUpdate G (r.stateAt n) t i p tail) :=
  retry_update_of_effect G (service_head_effect run event head)

private theorem reject_not_basic (s : State Port) (p : Port) :
    (rejectBasic s p).status p ≠ .basic := by
  unfold rejectBasic
  split <;> simp_all

private theorem reject_preserves_rejected (s : State Port) (p : Port)
    (rejected : s.status p = .rejected) :
    (rejectBasic s p).status p = .rejected := by
  simp [rejectBasic, rejected]

omit [DecidableEq Node] in
theorem RetryUpdate.retry_ne_rejected_port {s t : Config Node Port} {i p tail}
    (x : RetryUpdate G s t i p tail) : x.retry ≠ some p := by
  intro same
  obtain ⟨_, basic⟩ := x.valid p same
  rw [x.status] at basic
  exact reject_not_basic (s (.inl i)) p basic

def retryCount {s t : Config Node Port} {i p tail}
    (x : RetryUpdate G s t i p tail) (q : Port) : Nat :=
  if x.retry = some q then 1 else 0

theorem retry_service_counts
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail m}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,m) :: tail)
    (x : RetryUpdate G (r.stateAt n) t i p tail) (q : Port) :
    countOn G t q testPacket + (if G.reverse q = p ∧ testPacket m = true then 1 else 0) =
        countOn G (r.stateAt n) q testPacket + retryCount G x q ∧
      countOn G t q testReply + (if G.reverse q = p ∧ testReply m = true then 1 else 0) =
        countOn G (r.stateAt n) q testReply := by
  let s := r.stateAt n
  have step := run.2 n _ t event
  have outbox (selects : Packet → Bool) (ignoresReports : ∀ v, selects (.report v) = false) :
      (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
        (portPayloads q (s (.inl (G.source q))).outbox).countP selects +
        (if x.retry = some q ∧ selects (.test (s (.inl i)).level (s (.inl i)).core) = true then 1 else 0) := by
    by_cases here : i = G.source q
    · rw [← here]
      cases selected : x.retry with
      | none =>
        rcases x.stagedReport selected with unchanged | ⟨d,v,emitted⟩
        · rw [unchanged]
          simp [s]
        · rw [emitted]
          by_cases same : d = q <;> simp [portPayloads, same, s, ignoresReports]
      | some d =>
        rw [x.stagedTest d selected]
        by_cases same : d = q <;> simp [portPayloads, same, s, List.countP_cons]
    · have different : x.retry ≠ some q := fun picked => here (x.valid q picked).1.symm
      rw [internal_other_node G step here]
      simp [different, s]
  have test := serviced_head_count G run event head x.inbox q testPacket _ (outbox testPacket (fun _ => rfl))
  have reply := serviced_head_count G run event head x.inbox q testReply _ (outbox testReply (fun _ => rfl))
  exact ⟨by simpa [testPacket, retryCount] using test, by simpa [testReply] using reply⟩

theorem reject_service_counts
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.reject) :: tail)
    (x : RetryUpdate G (r.stateAt n) t i p tail) (q : Port) :
    countOn G t q testPacket = countOn G (r.stateAt n) q testPacket + retryCount G x q ∧
      countOn G t q testReply + (if G.reverse q = p then 1 else 0) =
        countOn G (r.stateAt n) q testReply := by
  have counts := retry_service_counts G run event head x q
  simpa [testPacket, testReply] using counts

private theorem reject_status_at (s : State Port) (p q : Port) (different : q ≠ p) :
    (rejectBasic s p).status q = s.status q := by
  unfold rejectBasic
  split <;> simp [different]

theorem RetryUpdate.status_off {s t : Config Node Port} {i p tail}
    (x : RetryUpdate G s t i p tail) {r : Path (Config Node Port) (Action Node Port)}
    {n} (run : r.Legal (network G)) (event : r.events.get? n = some (.internal i (),t))
    (prior : r.stateAt n = s) {q} (different : q ≠ p) :
    (t (.inl (G.source q))).status q = (s (.inl (G.source q))).status q := by
  by_cases here : i = G.source q
  · rw [← here, x.status]
    exact reject_status_at (s (.inl i)) p q different
  · rw [internal_other_node G (run n _ t event) here, prior]

/-- Apply the same count-to-slot update for every handler that consumes the
old probe's one credit and optionally stages a new Test. -/
theorem retry_invariant_of_counts
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (x : RetryUpdate G (r.stateAt n) t i p tail)
    (owned : G.source p = i) (slot : (r.stateAt n (.inl i)).testing = some p)
    (before : ProbeMessageInvariant G (r.stateAt n))
    (net : ∀ q, probeMessages G t q + (if q = p then 1 else 0) =
       probeMessages G (r.stateAt n) q + retryCount G x q) :
    ProbeMessageInvariant G t := by
  have owner (c : Config Node Port) : (c (.inl (G.source p)) : State Port) = c (.inl i) :=
    congrArg (fun j : Node => (c (.inl j) : State Port)) owned
  have oldCount : probeMessages G (r.stateAt n) p = 1 := by
    have exactCount := before p
    rw [owner (r.stateAt n), slot] at exactCount
    simpa using exactCount
  intro q
  have count := net q
  by_cases same : q = p
  · subst q
    have retryOff := x.retry_ne_rejected_port
    simp [retryCount, retryOff, oldCount] at count
    rw [owner t, x.slot, ite_eq_right retryOff]
    omega
  · simp [same] at count
    rw [count]
    by_cases here : i = G.source q
    · have atOwner (c : Config Node Port) : (c (.inl (G.source q)) : State Port) = c (.inl i) :=
        congrArg (fun j : Node => (c (.inl j) : State Port)) here.symm
      have wasZero := before q
      rw [atOwner (r.stateAt n), slot] at wasZero
      simp [Ne.symm same] at wasZero
      rw [atOwner t, x.slot]
      change probeMessages G (r.stateAt n) q + retryCount G x q = _
      rw [wasZero, Nat.zero_add]
      rfl
    · have retryOff : x.retry ≠ some q := fun picked => here (x.valid q picked).1.symm
      rw [internal_other_node G (run n _ t event) here]
      change probeMessages G (r.stateAt n) q + retryCount G x q = _
      simp [retryCount, retryOff, before q]

/-- Retrying preserves the one-message-per-slot condition. A received
Reject already accounts for the old slot's unique message. In particular,
marking that old port Rejected cannot relabel another still-pending Test. -/
theorem reject_service_matches_and_preserves
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.reject) :: tail)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    (r.stateAt n (.inl i)).testing = some p ∧ ProbeMessageInvariant G t := by
  let s := r.stateAt n
  obtain ⟨owned, slot⟩ := buffered_test_reply_matches G run n
    (head ▸ List.mem_cons_self (a := (p, Packet.reject)) (l := tail)) rfl before
  obtain ⟨x⟩ := reject_update G run.2 event head
  have owner (c : Config Node Port) : (c (.inl (G.source p)) : State Port) = c (.inl i) :=
    congrArg (fun j : Node => (c (.inl j) : State Port)) owned
  have counts (q : Port) := reject_service_counts G run event head x q
  have oldCount : probeMessages G s p = 1 := by
    have exactCount := before p
    rw [owner (r.stateAt n), slot] at exactCount
    simpa [s] using exactCount
  have replyPositive : 0 < countOn G s (G.reverse p) testReply := by
    have dropped := (counts (G.reverse p)).2
    simp [s, G.reverse_reverse] at dropped ⊢
    omega
  have noPendingTest (oldNotRejected : (s (.inl (G.source p))).status p ≠ .rejected) :
      countOn G s p testPacket = 0 := by
    unfold probeMessages at oldCount
    rw [ite_eq_right oldNotRejected] at oldCount
    omega
  have rejectedContribution (q : Port) :
      (if (t (.inl (G.source q))).status q = .rejected then countOn G t q testPacket else 0) =
      (if (s (.inl (G.source q))).status q = .rejected then countOn G s q testPacket else 0) := by
    have sent := (counts q).1
    change countOn G t q testPacket = countOn G s q testPacket + retryCount G x q at sent
    by_cases old : q = p
    · subst q
      have retryOff := x.retry_ne_rejected_port
      simp [retryCount, retryOff] at sent
      by_cases wasRejected : (s (.inl (G.source p))).status p = .rejected
      · have stillRejected : (t (.inl (G.source p))).status p = .rejected := by
          rw [owner t, x.status]
          apply reject_preserves_rejected
          rw [owner s] at wasRejected
          exact wasRejected
        simp [wasRejected, stillRejected, sent]
      · have noTest := noPendingTest wasRejected
        simp [sent, noTest]
    · have statusSame := RetryUpdate.status_off G x run.2 event rfl old
      by_cases retry : x.retry = some q
      · obtain ⟨src, basic⟩ := x.valid q retry
        have newStatus : (t (.inl (G.source q))).status q = .basic :=
          (congrArg (fun j : Node => (t (.inl j) : State Port).status q) src).trans basic
        have oldStatus : (s (.inl (G.source q))).status q = .basic :=
          statusSame.symm.trans newStatus
        simp [newStatus, oldStatus]
      · simp [retryCount, retry] at sent
        rw [statusSame, sent]
  have forward (q : Port) :
      (if (t (.inl (G.source q))).status q = .rejected then 0 else countOn G t q testPacket) =
        (if (s (.inl (G.source q))).status q = .rejected then 0 else countOn G s q testPacket) +
          retryCount G x q := by
    have rejected := rejectedContribution q
    have all := (counts q).1
    change countOn G t q testPacket = countOn G s q testPacket + retryCount G x q at all
    by_cases afterRejected : (t (.inl (G.source q))).status q = .rejected <;>
      by_cases beforeRejected : (s (.inl (G.source q))).status q = .rejected <;>
      simp [afterRejected, beforeRejected] at rejected ⊢ <;> omega
  have net (q : Port) :
      probeMessages G t q + (if q = p then 1 else 0) =
        probeMessages G s q + retryCount G x q := by
    have consumed := (counts (G.reverse q)).2
    rw [G.reverse_reverse] at consumed
    have remote (c : Config Node Port) :
        (c (.inl (G.source (G.reverse q))) : State Port) = c (.inl (G.target q)) :=
      congrArg (fun j : Node => (c (.inl j) : State Port)) (G.source_reverse q)
    unfold probeMessages
    rw [forward q, ← remote t, ← remote s, rejectedContribution (G.reverse q)]
    change countOn G t (G.reverse q) testReply + (if q = p then 1 else 0) =
      countOn G s (G.reverse q) testReply at consumed
    omega
  exact ⟨slot, retry_invariant_of_counts G run.2 event x owned slot before net⟩


end DistributedAlgorithms.GHS.Protocol


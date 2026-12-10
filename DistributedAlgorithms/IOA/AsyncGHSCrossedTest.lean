import DistributedAlgorithms.IOA.AsyncGHSRejectPreservation

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

private def rejectedAt (s : Config Node Port) (p : Port) : Prop :=
  (s (.inl (G.source p))).status p = .rejected

private instance (s : Config Node Port) (p : Port) : Decidable (rejectedAt G s p) := by
  unfold rejectedAt
  infer_instance

private def rejectedTests (s : Config Node Port) (p : Port) : Nat :=
  if rejectedAt G s p then countOn G s p testPacket else 0

private def forwardTests (s : Config Node Port) (p : Port) : Nat :=
  if rejectedAt G s p then 0 else countOn G s p testPacket

omit [DecidableEq Node] in
private theorem test_partition (s : Config Node Port) (p : Port) :
    forwardTests G s p + rejectedTests G s p = countOn G s p testPacket := by
  unfold forwardTests rejectedTests
  split <;> simp

omit [DecidableEq Node] in
private theorem probe_message_parts (s : Config Node Port) (p : Port) :
    probeMessages G s p =
      forwardTests G s p + countOn G s (G.reverse p) testReply + rejectedTests G s (G.reverse p) := by
  have same : (s (.inl (G.source (G.reverse p))) : State Port) = s (.inl (G.target p)) :=
    congrArg (fun j : Node => (s (.inl j) : State Port)) (G.source_reverse p)
  simp only [probeMessages, forwardTests, rejectedTests, rejectedAt, same]

private theorem retry_changes_only_status_at
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (x : RetryUpdate G (r.stateAt n) t i p tail) {q} (off : q ≠ p) :
    rejectedAt G t q ↔ rejectedAt G (r.stateAt n) q := by
  unfold rejectedAt
  rw [RetryUpdate.status_off G x run event rfl off]

omit [DecidableEq Node] in
private theorem marked_rejected (s : State Port) (p : Port)
    (before : s.status p = .basic ∨ s.status p = .rejected) :
    (rejectBasic s p).status p = .rejected := by
  rcases before with basic | rejected
  · simp [rejectBasic, basic]
  · simp [rejectBasic, rejected]

set_option maxHeartbeats 600000 in
/-- Only the active old port can be changed by a crossed Test retry. A
previously Rejected remote port means that the input already represents the
local reply. Otherwise the fragment proof must supply a Basic local port
and an empty explicit-reply count on the old port. -/
private theorem crossed_retry_preserves
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test level core) :: tail)
    (x : RetryUpdate G (r.stateAt n) t i p tail)
    (distinct : G.reverse p ≠ p)
    (slot : (r.stateAt n (.inl i)).testing = some p)
    (before : ProbeMessageInvariant G (r.stateAt n))
    (liveCross : ¬ rejectedAt G (r.stateAt n) (G.reverse p) →
      (r.stateAt n (.inl i)).status p = .basic ∧ countOn G (r.stateAt n) (G.reverse p) testReply = 0) :
    ProbeMessageInvariant G t := by
  let s := r.stateAt n
  let q := G.reverse p
  have qDiff : q ≠ p := distinct
  obtain ⟨owned, incoming⟩ := buffered_count_positive G run n
    (head ▸ List.mem_cons_self (a := (p, Packet.test level core)) (l := tail)) testPacket rfl
  have owner (c : Config Node Port) : (c (.inl (G.source p)) : State Port) = c (.inl i) :=
    congrArg (fun j : Node => (c (.inl j) : State Port)) owned
  have oldOne : probeMessages G s p = 1 := by
    have value := before p
    rw [owner (r.stateAt n), slot] at value
    simpa using value
  have pieces : forwardTests G s p + countOn G s q testReply + rejectedTests G s q = 1 :=
    (probe_message_parts G s p).symm.trans oldOne
  have retryOff := x.retry_ne_rejected_port
  have rawTest (a : Port) :
      countOn G t a testPacket + (if a = q then 1 else 0) =
        countOn G s a testPacket + retryCount G x a := by
    have counts := (retry_service_counts G run event head x a).1
    have opposite : G.reverse a = p ↔ a = q := by
      constructor
      · intro h
        simpa only [G.reverse_reverse] using congrArg G.reverse h
      · intro h
        rw [h, G.reverse_reverse]
    simpa [testPacket, opposite] using counts
  have rawReply (a : Port) : countOn G t a testReply = countOn G s a testReply := by
    simpa [testReply] using (retry_service_counts G run event head x a).2
  have rawOld : countOn G t p testPacket = countOn G s p testPacket := by
    simpa [Ne.symm qDiff, retryCount, retryOff] using rawTest p
  have remoteSame : rejectedAt G t q ↔ (rejectedAt G s q) :=
    retry_changes_only_status_at G run.2 event x qDiff
  have noRetryRejected {a : Port} (rejected : rejectedAt G t a) : x.retry ≠ some a := by
    intro retry
    obtain ⟨here, basic⟩ := x.valid a retry
    have eq : (t (.inl (G.source a)) : State Port) = t (.inl i) :=
      congrArg (fun j : Node => (t (.inl j) : State Port)) here
    unfold rejectedAt at rejected
    rw [eq, basic] at rejected
    cases rejected
  have notCrossedOld (active : ¬ (rejectedAt G s q)) :
      ¬ rejectedAt G s p ∧ countOn G s p testPacket = 1 ∧ rejectedAt G t p := by
    obtain ⟨basic, noReplies⟩ := liveCross active
    have initial : ¬ rejectedAt G s p := by
      unfold rejectedAt
      rw [owner s, basic]
      simp
    have marked : rejectedAt G t p := by
      unfold rejectedAt
      rw [owner t, x.status]
      exact marked_rejected (s (.inl i)) p (Or.inl basic)
    have noReplies' : countOn G s q testReply = 0 := noReplies
    have count : countOn G s p testPacket = 1 := by
      simpa [forwardTests, rejectedTests, initial, active, noReplies'] using pieces
    exact ⟨initial,count,marked⟩
  have rejectedEffect (a : Port) :
      rejectedTests G t a + (if a = q ∧ (rejectedAt G s q) then 1 else 0) =
        rejectedTests G s a + (if a = p ∧ ¬ (rejectedAt G s q) then 1 else 0) := by
    by_cases old : a = p
    · subst a
      by_cases present : (rejectedAt G s q)
      · have reverseCounts : rejectedTests G s q = countOn G s q testPacket := by
          simp [rejectedTests, present]
        have forwardZero : forwardTests G s p = 0 := by
          rw [reverseCounts] at pieces
          have positive : 0 < countOn G s q testPacket := incoming
          omega
        by_cases wasRejected : rejectedAt G s p
        · have unchanged : rejectedAt G t p := by
            have statusOld : (s (.inl i)).status p = .rejected := by
              unfold rejectedAt at wasRejected
              rwa [owner s] at wasRejected
            unfold rejectedAt
            rw [owner t, x.status]
            exact marked_rejected (s (.inl i)) p (Or.inr statusOld)
          simp [rejectedTests, unchanged, wasRejected, rawOld, Ne.symm qDiff, present]
        · have zeroTest : countOn G s p testPacket = 0 := by
            simpa [forwardTests, wasRejected] using forwardZero
          simp [rejectedTests, rawOld, zeroTest, Ne.symm qDiff, present]
      · obtain ⟨initial, count, marked⟩ := notCrossedOld present
        simp [rejectedTests, rawOld, initial, count, marked, Ne.symm qDiff, present]
    · by_cases reverse : a = q
      · subst a
        by_cases present : (rejectedAt G s q)
        · have rejected := remoteSame.mpr present
          have retryNone := noRetryRejected rejected
          have count := rawTest q
          simp [rejectedTests, rejected, present, qDiff, retryCount, retryNone] at count ⊢
          exact count
        · have active : ¬ rejectedAt G t q := fun rejected => present (remoteSame.mp rejected)
          simp [rejectedTests, present, active, qDiff]
      · have same := retry_changes_only_status_at G run.2 event x old
        by_cases rejected : rejectedAt G t a
        · have initial : rejectedAt G s a := same.mp rejected
          have retryNone := noRetryRejected rejected
          have count := rawTest a
          simp [rejectedTests, rejected, initial, retryCount, retryNone, old, reverse] at count ⊢
          exact count
        · have initial : ¬ rejectedAt G s a := fun h => rejected (same.mpr h)
          simp [rejectedTests, rejected, initial, old, reverse]
  have net (a : Port) :
      probeMessages G t a + (if a = p then 1 else 0) =
        probeMessages G s a + retryCount G x a := by
    have all := rawTest a
    have newPart := test_partition G t a
    have oldPart := test_partition G s a
    have rejected := rejectedEffect a
    have remoteRejected := rejectedEffect (G.reverse a)
    have replies := rawReply (G.reverse a)
    have firstFlip : G.reverse a = q ↔ a = p := by
      unfold q
      constructor
      · intro same
        simpa only [G.reverse_reverse] using congrArg G.reverse same
      · intro same
        rw [same]
    have secondFlip : G.reverse a = p ↔ a = q := by
      constructor
      · intro same
        simpa only [G.reverse_reverse] using congrArg G.reverse same
      · intro same
        simp only [same, q, G.reverse_reverse]
    simp only [firstFlip, secondFlip] at remoteRejected
    simp only [probe_message_parts]
    by_cases atOld : a = p <;> by_cases atReverse : a = q <;>
      by_cases wasCrossed : (rejectedAt G s q) <;>
      simp [atOld, atReverse, wasCrossed, s] at all rejected remoteRejected replies newPart oldPart ⊢ <;> omega
  exact retry_invariant_of_counts G run.2 event x owned slot before net

/-- The awake crossed-Test handler follows the same local retry program as
Reject. This theorem gives both crossed accounting regimes; in the regime
with an active remote sender the Basic-port and no-reply facts remain
fragment-invariant obligations. -/
theorem awake_crossed_test_preserves
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test level core) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : level ≤ (r.stateAt n (.inl i)).level)
    (sameCore : core = (r.stateAt n (.inl i)).core)
    (slot : (r.stateAt n (.inl i)).testing = some p)
    (distinct : G.reverse p ≠ p)
    (before : ProbeMessageInvariant G (r.stateAt n))
    (liveCross : (r.stateAt n (.inl (G.target p))).status (G.reverse p) ≠ .rejected →
      (r.stateAt n (.inl i)).status p = .basic ∧ countOn G (r.stateAt n) (G.reverse p) testReply = 0) :
    ProbeMessageInvariant G t := by
  have after := service_head_effect run.2 event head
  simp only [dispatch, receiveTest, wake, ite_eq_right awake, ite_eq_right (Nat.not_lt.mpr ready),
    ite_eq_right (Classical.not_not.mpr sameCore), ite_eq_left slot] at after
  obtain ⟨x⟩ := retry_update_of_effect G after
  refine crossed_retry_preserves G run event head x distinct slot before ?_
  intro active
  apply liveCross
  have remote :
      (r.stateAt n (.inl (G.source (G.reverse p))) : State Port) = r.stateAt n (.inl (G.target p)) :=
    congrArg (fun j : Node => (r.stateAt n (.inl j) : State Port)) (G.source_reverse p)
  unfold rejectedAt at active
  rwa [remote] at active

omit [DecidableEq Node] [DecidableEq Port] in
theorem weighted_port_reverse_ne_self (W : WeightedLinks Node Port) (p : Port) :
    W.reverse p ≠ p := by
  have incident : W.graph.Adj (W.source p) (W.target p) :=
    (W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩
  intro same
  exact incident.ne (by simpa only [same] using W.source_reverse p)


end DistributedAlgorithms.GHS.Protocol


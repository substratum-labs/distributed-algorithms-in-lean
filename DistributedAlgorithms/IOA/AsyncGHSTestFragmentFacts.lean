import DistributedAlgorithms.IOA.AsyncGHSCrossedTest
import DistributedAlgorithms.IOA.AsyncGHSReadyTest
import DistributedAlgorithms.IOA.AsyncGHSDeferredTraffic

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

def slotAt (s : Config Node Port) (p : Port) : Prop :=
  (s (.inl (G.source p))).testing = some p

def portStatus (s : Config Node Port) (p : Port) : Status :=
  (s (.inl (G.source p))).status p

/-- Fragment consistency facts used by Test service. The fragment
identifier in this interface describes the abstract membership view,
whereas the core read from an endpoint is its physical local field.
Each implication still needs a reachable-state invariant proof. -/
structure ProbeCoreRelations (s : Config Node Port) (fragment : Node → Node) : Prop where
  rejectedTestHasReceiverCore : ∀ p l f,
    portStatus G s p = .rejected → .test l f ∈ pendingOn G s p →
    f = (s (.inl (G.target p))).core
  sameCoreTestSameFragment : ∀ p l f,
    portStatus G s p ≠ .rejected → .test l f ∈ pendingOn G s p →
    f = (s (.inl (G.target p))).core → fragment (G.source p) = fragment (G.target p)
  acceptSeparatesFragments : ∀ p, .accept ∈ pendingOn G s p →
    fragment (G.source p) ≠ fragment (G.target p)

/-- The local Test proof also needs mutual exclusion of opposite probes on
a Branch edge. The prefix-count proof derives this field for executions. -/
structure ProbeFragmentRelations (s : Config Node Port) (fragment : Node → Node)
    : Prop extends ProbeCoreRelations G s fragment where
  branchExcludesMutualTests : ∀ p, slotAt G s p → portStatus G s p = .branch →
    ¬ slotAt G s (G.reverse p)

/-- The local Test analysis also uses an explicit Reject on a non-Basic
port. The reachable-state version derives that additional fact separately. -/
structure ProbeFragmentFacts (s : Config Node Port) (fragment : Node → Node)
    : Prop extends ProbeFragmentRelations G s fragment where
  activeNotRejected : ∀ p, slotAt G s p → portStatus G s p ≠ .rejected
  rejectUsesNonbasicPort : ∀ p, .reject ∈ pendingOn G s p → portStatus G s p ≠ .basic

omit [DecidableEq Node] in
private theorem pending_forward_test_has_slot {s : Config Node Port} {p : Port}
    (invariant : ProbeMessageInvariant G s)
    (senderActive : portStatus G s p ≠ .rejected)
    {l : Nat} {f : Option Nat} (found : .test l f ∈ pendingOn G s p) :
    slotAt G s p := by
  have positive : 0 < countOn G s p testPacket :=
    List.countP_pos_iff.mpr ⟨.test l f, found, rfl⟩
  by_contra missing
  have count := invariant p
  unfold slotAt at missing
  rw [ite_eq_right missing] at count
  unfold probeMessages at count
  change (s (.inl (G.source p))).status p ≠ .rejected at senderActive
  rw [ite_eq_right senderActive] at count
  omega

omit [DecidableEq Node] in
/-- The fragment facts imply the Basic-port and empty-explicit-reply
premises for the case where both probes are still active. -/
theorem active_crossed_test_preconditions
    {s : Config Node Port} {fragment : Node → Node}
    (facts : ProbeFragmentFacts G s fragment)
    (count : ProbeMessageInvariant G s) {p : Port} {l : Nat} {f : Option Nat}
    (mine : slotAt G s p)
    (senderActive : portStatus G s (G.reverse p) ≠ .rejected)
    (found : .test l f ∈ pendingOn G s (G.reverse p))
    (core : f = (s (.inl (G.source p))).core) :
    portStatus G s p = .basic ∧ countOn G s (G.reverse p) testReply = 0 := by
  let q := G.reverse p
  have other : slotAt G s q := pending_forward_test_has_slot G count senderActive found
  have otherBack : slotAt G s (G.reverse q) := by simpa only [q, G.reverse_reverse] using mine
  have noBranch : portStatus G s p ≠ .branch := fun branch =>
    facts.branchExcludesMutualTests p mine branch other
  have remoteNoBranch : portStatus G s q ≠ .branch := fun branch =>
    facts.branchExcludesMutualTests q other branch otherBack
  have basic : portStatus G s p = .basic := by
    cases h : portStatus G s p
    · rfl
    · exact False.elim (noBranch h)
    · exact False.elim (facts.activeNotRejected p mine h)
  have remoteBasic : portStatus G s q = .basic := by
    cases h : portStatus G s q
    · rfl
    · exact False.elim (remoteNoBranch h)
    · exact False.elim (senderActive h)
  have sameCore : f = (s (.inl (G.target q))).core := by
    have node : (s (.inl (G.target q)) : State Port) = s (.inl (G.source p)) :=
      congrArg (fun j : Node => (s (.inl j) : State Port)) (G.target_reverse p)
    rw [node]
    exact core
  have cofragment := facts.sameCoreTestSameFragment q l f senderActive found sameCore
  refine ⟨basic, List.countP_eq_zero.mpr ?_⟩
  intro m mem
  cases m with
  | accept => exact fun _ => facts.acceptSeparatesFragments q mem cofragment
  | reject => exact fun _ => facts.rejectUsesNonbasicPort q mem remoteBasic
  | connect | initiate | test | report | changeRoot => simp [testReply]

set_option maxHeartbeats 500000 in
/-- Under the fragment view facts, every actual Test service at an awake
receiver preserves the message-count invariant. -/
theorem awake_test_preserves_of_fragment_facts
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail l f} {fragment : Node → Node}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (distinct : G.reverse p ≠ p)
    (count : ProbeMessageInvariant G (r.stateAt n))
    (facts : ProbeFragmentFacts G (r.stateAt n) fragment) :
    ProbeMessageInvariant G t := by
  let s := r.stateAt n
  let q := G.reverse p
  let msg := Packet.test l f
  have front : (p,msg) ∈ (s (.inl i)).inbox :=
    head ▸ List.mem_cons_self ..
  obtain ⟨owned, positive⟩ := buffered_count_positive G run n front
    (fun m => decide (m = msg)) (by simp)
  obtain ⟨m, inList, equal⟩ := List.countP_pos_iff.mp positive
  have labelled : m = msg := of_decide_eq_true equal
  rw [labelled] at inList
  have found : .test l f ∈ pendingOn G s q := inList
  have owner : (s (.inl (G.source p)) : State Port) = s (.inl i) :=
    congrArg (fun j : Node => (s (.inl j) : State Port)) owned
  have target : (s (.inl (G.target q)) : State Port) = s (.inl i) :=
    congrArg (fun j : Node => (s (.inl j) : State Port)) ((G.target_reverse p).trans owned)
  have source : (s (.inl (G.source q)) : State Port) = s (.inl (G.target p)) :=
    congrArg (fun j : Node => (s (.inl j) : State Port)) (G.source_reverse p)
  by_cases ready : l ≤ (s (.inl i)).level
  · by_cases same : f = (s (.inl i)).core
    · by_cases mine : (s (.inl i)).testing = some p
      · refine awake_crossed_test_preserves G run event head awake ready same mine distinct count ?_
        intro sender
        have active : portStatus G s q ≠ .rejected := by
          unfold portStatus
          rw [source]
          exact sender
        have here : slotAt G s p := by
          unfold slotAt
          rw [owner]
          exact mine
        have core : f = (s (.inl (G.source p))).core := by
          rw [owner]
          exact same
        obtain ⟨basic, empty⟩ := active_crossed_test_preconditions G facts count here active found core
        change (s (.inl (G.source p))).status p = .basic at basic
        rw [owner] at basic
        exact ⟨basic, empty⟩
      · exact awake_same_core_test_preserves G run event head awake ready same mine count
    · have active : (s (.inl (G.target p))).status (G.reverse p) ≠ .rejected := by
        intro sender
        have rejected : portStatus G s q = .rejected := by
          unfold portStatus
          rw [source]
          exact sender
        have equalCore := facts.rejectedTestHasReceiverCore q l f rejected found
        change f = (s (.inl (G.target q))).core at equalCore
        rw [target] at equalCore
        exact same equalCore
      exact awake_foreign_test_preserves G run event head awake ready same active count
  · exact awake_deferred_test_preserves_probe_messages G run.2 event head awake
      (Nat.lt_of_not_ge ready) count


end DistributedAlgorithms.GHS.Protocol


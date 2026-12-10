import DistributedAlgorithms.IOA.AsyncGHSTestNamed
import DistributedAlgorithms.IOA.AsyncGHSRejectStatus
import DistributedAlgorithms.IOA.AsyncGHSProbeSafety
import DistributedAlgorithms.IOA.AsyncGHSBestBasic

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private def Unrejected (s : State Port) : Prop := ∀ p, s.status p ≠ .rejected

private theorem select_unrejected {s : State Port} {p : Port} (all : Unrejected s) :
    Unrejected (select s p) := by
  intro q
  by_cases same : q = p
  · simp [select, same]
  · simpa [select, same] using all q

private theorem wake_unrejected {ports : List Port} {w : Port → Nat} {s : State Port}
    (all : Unrejected s) : Unrejected (wake ports w s) := by
  unfold wake
  split
  · split
    · exact all
    · exact select_unrejected all
  · exact all

private theorem follow_unrejected {s : State Port} (all : Unrejected s) :
    Unrejected (followBest s) := by
  unfold followBest
  split
  · exact all
  · split
    · exact all
    · exact select_unrejected all

private theorem connect_unrejected {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {k : Nat} (all : Unrejected s) : Unrejected (receiveConnect ports w s p k) := by
  have awakened : Unrejected (wake ports w s) := wake_unrejected all
  have selected : Unrejected (select (wake ports w s) p) := select_unrejected awakened
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact selected
    · split <;> exact selected
  · split <;> exact awakened

private theorem report_unrejected {s : State Port} {p : Port} {v : Option Nat}
    (all : Unrejected s) : Unrejected (receiveReport s p v) := by
  unfold receiveReport
  split
  · unfold updateBest
    split <;> unfold relayReport <;> split <;> first | exact all | (split <;> exact all)
  · split
    · exact all
    · split
      · exact follow_unrejected all
      · split <;> exact all

omit [DecidableEq Node] in
private theorem wake_input_unrejected {s : State Port} {i : Node} (all : Unrejected s) :
    Unrejected (wakeInput G i s) := by
  unfold wakeInput
  split
  · exact all
  · exact wake_unrejected all

private theorem coreless_step_unrejected (run : r.IsExecution (network G))
    {n i a t} (event : r.events.get? n = some (a,t)) (empty : (t (.inl i)).core = none)
    (before : Unrejected (r.stateAt n (.inl i))) : Unrejected (t (.inl i)) := by
  let s := r.stateAt n
  have step := run.2 n a t event
  have old : (s (.inl i)).core = none :=
    (network_coreless step (sleeping_core_invariant.stateAt run n i) empty).1
  have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
    exact before
  · have localMove : localStep G i (s (.inl i)) a (t (.inl i)) := part
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_, effect⟩ := localMove
      rw [effect]
      exact wake_input_unrejected before
    | stop | receive =>
      obtain ⟨_, effect⟩ := localMove
      rw [effect]
      exact before
    | send =>
      obtain ⟨_, _, _, _, effect⟩ := localMove
      rw [effect]
      exact before
    | internal j x =>
      cases x
      obtain ⟨rfl, _, _, nonempty, _, _⟩ := localMove
      cases head : (s (.inl j)).inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p,packet⟩ := entry
        have effect := service_head_effect run.2 event head
        have mem : (p,packet) ∈ (s (.inl j)).inbox := head ▸ List.mem_cons_self ..
        cases packet with
        | connect k =>
          rw [effect]
          exact connect_unrejected before
        | initiate l f m =>
          rw [effect, dispatch_initiate_stores_core] at empty
          cases empty
        | test l f =>
          rw [coreless_receiver_defers_test run event head old]
          exact wake_unrejected before
        | accept => exact (inbox_reply_receiver_has_core run mem (Or.inl rfl) old).elim
        | reject => exact (inbox_reply_receiver_has_core run mem (Or.inr rfl) old).elim
        | report v =>
          rw [effect]
          exact report_unrejected before
        | changeRoot =>
          rw [effect]
          exact follow_unrejected before

theorem coreless_port_not_rejected (run : r.IsExecution (network G)) (n : Nat) (i : Node)
    (empty : (r.stateAt n (.inl i)).core = none) (p : Port) :
    (r.stateAt n (.inl i)).status p ≠ .rejected := by
  suffices all : Unrejected (r.stateAt n (.inl i)) from all p
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp only [Path.stateAt, initialized]
    intro q
    simp [initial]
  | succ n ih =>
    cases event : r.events.get? n with
    | none =>
      simp only [Path.stateAt,event] at empty ⊢
      exact ih empty
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [next] at empty ⊢
      have step := run.2 n a t event
      have old := (network_coreless step (sleeping_core_invariant.stateAt run n i) empty).1
      exact coreless_step_unrejected run event empty (ih old)

private theorem wake_buffers {ports : List Port} {w : Port → Nat} (s : State Port) :
    (wake ports w s).testing = s.testing ∧ (wake ports w s).inbox = s.inbox ∧
      ((wake ports w s).outbox = s.outbox ∨
        ∃ e, (wake ports w s).outbox = s.outbox ++ [(e, .connect 0)]) := by
  unfold wake
  split
  · split
    · exact ⟨rfl,rfl,Or.inl rfl⟩
    · exact ⟨rfl,rfl,Or.inr ⟨_,rfl⟩⟩
  · exact ⟨rfl,rfl,Or.inl rfl⟩

/-- A coreless process may wake on a Test and add a Connect. Neither the
deferred Test nor the wake changes any port's probe-to-slot count. -/
theorem coreless_test_preserves_probe_messages (run : r.IsExecution (network G))
    {n i p l f t tail} (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (empty : (r.stateAt n (.inl i)).core = none)
    (before : ProbeMessageInvariant G (r.stateAt n)) : ProbeMessageInvariant G t := by
  let s := r.stateAt n
  let packet := Packet.test l f
  let woken := wake (G.incident i) G.weight {s (.inl i) with inbox := tail}
  have effect : (t (.inl i) : State Port) = defer woken p packet :=
    coreless_receiver_defers_test run event head empty
  have step := run.2 n _ t event
  have clean : Unrejected (s (.inl i)) := coreless_port_not_rejected run n i empty
  have cleanAfter : Unrejected (t (.inl i)) := by
    rw [effect]
    exact wake_unrejected clean
  obtain ⟨untouchedSlot, untouchedInbox, staged⟩ :=
    wake_buffers (ports := G.incident i) (w := G.weight) {s (.inl i) with inbox := tail}
  have statuses (j : Node) (q : Port) :
      ((t (.inl j)).status q = .rejected) ↔ ((s (.inl j)).status q = .rejected) := by
    by_cases here : i = j
    · subst j
      exact ⟨fun h => (cleanAfter q h).elim, fun h => (clean q h).elim⟩
    · rw [internal_other_node G step here]
  have slots (j : Node) : (t (.inl j)).testing = (s (.inl j)).testing := by
    by_cases here : i = j
    · subst j
      rw [effect]
      exact untouchedSlot
    · rw [internal_other_node G step here]
  have inbox (q : Port) (selects : Packet → Bool) :
      (portPayloads (G.reverse q) (t (.inl (G.target q))).inbox).countP selects =
      (portPayloads (G.reverse q) (s (.inl (G.target q))).inbox).countP selects := by
    by_cases here : i = G.target q
    · rw [← here, effect]
      change (portPayloads _ (woken.inbox ++ [(p,packet)])).countP selects = _
      rw [show woken.inbox = tail from untouchedInbox, head]
      by_cases same : p = G.reverse q <;>
        simp [portPayloads, same, packet, List.countP_cons, Nat.add_comm]
    · rw [internal_other_node G step here]
  have outbox (q : Port) (selects : Packet → Bool) (ignored : selects (.connect 0) = false) :
      (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
      (portPayloads q (s (.inl (G.source q))).outbox).countP selects := by
    by_cases here : i = G.source q
    · rw [← here, effect]
      change (portPayloads q woken.outbox).countP selects = _
      rcases staged with unchanged | ⟨e,added⟩
      · rw [show woken.outbox = (s (.inl i)).outbox from unchanged]
      · rw [show woken.outbox = (s (.inl i)).outbox ++ [(e,.connect 0)] from added]
        by_cases same : e = q <;> simp [portPayloads,same,ignored]
    · rw [internal_other_node G step here]
  have count (q : Port) (selects : Packet → Bool) (ignored : selects (.connect 0) = false) :
      countOn G t q selects = countOn G s q selects := by
    simp only [countOn, pendingOn, List.countP_append, internal_preserves_wire G step,
      outbox q selects ignored, inbox, s]
  intro q
  simpa only [probeMessages, statuses, count q testPacket rfl, count (G.reverse q) testReply rfl,
    count (G.reverse q) testPacket rfl, slots] using before q

/-- The previous awake case analysis and the coreless deferral cover every
actual Test service under the same six fragment-view facts. -/
theorem test_preserves_of_fragment_facts (run : r.IsExecution (network G))
    {n i p l f t tail} {fragment : Node → Node}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (distinct : G.reverse p ≠ p)
    (count : ProbeMessageInvariant G (r.stateAt n))
    (facts : ProbeFragmentFacts G (r.stateAt n) fragment) : ProbeMessageInvariant G t := by
  by_cases empty : (r.stateAt n (.inl i)).core = none
  · exact coreless_test_preserves_probe_messages run event head empty count
  · exact awake_test_preserves_of_fragment_facts G run event head
      (fun asleep => empty (sleeping_core_invariant.stateAt run n i asleep)) distinct count facts

/-- In an actual execution the Reject/non-Basic fact follows from the message
history and the active-slot fact follows from the local slot transition.
Every Test handler needs only the remaining fragment relations. -/
theorem test_preserves_of_fragment_relations (run : r.IsExecution (network G))
    {n i p l f t tail} {fragment : Node → Node}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (distinct : G.reverse p ≠ p)
    (count : ProbeMessageInvariant G (r.stateAt n))
    (relations : ProbeFragmentRelations G (r.stateAt n) fragment) :
    ProbeMessageInvariant G t :=
  test_preserves_of_fragment_facts run event head distinct count
    ⟨relations, fun p active => active_port_unrejected_invariant.stateAt run n (G.source p) p active,
      fun _ mem => pending_reject_uses_nonbasic_port run n mem⟩

/-- A prefix induction supplies mutual exclusion from its earlier count
hypotheses. Only the three fragment/core relations remain at Test service. -/
theorem test_preserves_from_prefix_count (run : r.IsExecution (network G))
    {n i p l f t tail} {fragment : Node → Node}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (distinct : G.reverse p ≠ p)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k))
    (relations : ProbeCoreRelations G (r.stateAt n) fragment) :
    ProbeMessageInvariant G t :=
  test_preserves_of_fragment_relations run event head distinct (counts n le_rfl)
    ⟨relations, fun _ live branch =>
      branch_excludes_mutual_from_prefix_count run (fun k earlier => counts k earlier.le) live branch⟩


end DistributedAlgorithms.GHS.Protocol


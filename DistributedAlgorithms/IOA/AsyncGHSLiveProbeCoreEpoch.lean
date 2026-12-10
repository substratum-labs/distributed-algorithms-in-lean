import DistributedAlgorithms.IOA.AsyncGHSReadyTestFailure
import DistributedAlgorithms.IOA.AsyncGHSSettledSnapshotCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- On the source Basic port, the physical Test keeps its slot live from
send prestate to its actual ready service at the peer. -/
theorem ReadyTestOccurrence.basic_source_keeps_slot
    (run : r.IsExecution (network G)) {n} (test : ReadyTestOccurrence G r n)
    (basic : (r.stateAt n (.inl (G.source test.wire))).status test.wire = .basic)
    (counts : ∀ j ≤ n, ProbeMessageInvariant G (r.stateAt j))
    {k} (begins : test.sentAt ≤ k) (before : k ≤ n) :
    (r.stateAt k (.inl (G.source test.wire))).testing = some test.wire := by
  have priorBasic : (r.stateAt k (.inl (G.source test.wire))).status test.wire = .basic := by
    by_contra nonbasic
    exact nonbasic_persists run.2 before nonbasic basic
  have pending : Packet.test test.level test.core ∈ pendingOn G (r.stateAt k) test.wire := by
    rcases begins.eq_or_lt with equal | later
    · rw [← equal]
      exact List.mem_append_right _ (mem_portPayloads.mpr (sent_packet_in_outbox run test.sent))
    · rcases test.pending_until_service run later before with wired | buffered
      · exact List.mem_append_left _ (List.mem_append_right _ wired)
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr buffered))
  have positive : 0 < countOn G (r.stateAt k) test.wire testPacket :=
    List.countP_pos_iff.mpr ⟨_, pending, rfl⟩
  have old := counts k before test.wire
  by_contra missing
  unfold probeMessages at old
  have notRejected : (r.stateAt k (.inl (G.source test.wire))).status test.wire ≠ .rejected := by
    rw [priorBasic]
    decide
  rw [ite_eq_right notRejected, ite_eq_right missing] at old
  omega

/-- The actual installation of a newly observed core while a probe is live.
The receive matches its send by FIFO ordinal, and the settled wave has
an actual strict Connect absorption at its root. -/
structure SettledProbeCoreEntry (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (k core : Nat) where
  probe : Port
  probeOwner : G.source probe = i
  liveAtInstallation : (r.stateAt k (.inl i)).testing = some probe
  input : Port
  level : Nat
  tail : List (Port × Packet)
  afterInstallation : Config Node Port
  installation : r.events.get? k = some (.internal i (), afterInstallation)
  head : (r.stateAt k (.inl i)).inbox = (input, .initiate level core .settled) :: tail
  previous : (r.stateAt k (.inl i)).core ≠ some core
  installed : (afterInstallation (.inl i)).core = some core
  inputOwner : G.source input = i
  sendAt : Nat
  deliverAt : Nat
  afterSend : Config Node Port
  afterDelivery : Config Node Port
  beforeDelivery : sendAt < deliverAt
  beforeInstallation : deliverAt < k
  sent : r.events.get? sendAt = some (.send (G.reverse input) (.initiate level core .settled), afterSend)
  delivered : r.events.get? deliverAt =
    some (.receive (G.reverse input) (.initiate level core .settled), afterDelivery)
  ordinal : WireOccurrenceMatch r (G.reverse input) sendAt deliverAt
  chain : SettledInitiateChain G r level core (G.reverse input) sendAt

/-- Entering a specified new core while a probe remains occupied requires a
settled installation of that core, with its actual incoming wave. -/
theorem live_probe_core_entry_has_settled_wave
    (run : r.IsExecution (network G)) {start finish i p core}
    (ordered : start ≤ finish) (owner : G.source p = i)
    (counts : ∀ k ≤ finish, ProbeMessageInvariant G (r.stateAt k))
    (live : ∀ k, start ≤ k → k < finish → (r.stateAt k (.inl i)).testing = some p)
    (previous : (r.stateAt start (.inl i)).core ≠ some core)
    (named : (r.stateAt finish (.inl i)).core = some core) :
    ∃ k, start ≤ k ∧ k < finish ∧ Nonempty (SettledProbeCoreEntry G r i k core) := by
  obtain ⟨k, startK, kFinish, t, q, l, mode, tail, event, head, old, entered, _⟩ :=
    enter_core_has_initiate run ordered previous named
  have settled : mode = .settled := by
    cases mode with
    | settled => rfl
    | searching =>
      have after : r.stateAt (k+1) = t := by simp only [Path.stateAt, event]
      have safe := (searching_initiate_preserves_iff_no_owned_slot G run event head (counts k kFinish.le)).1
        (after ▸ counts (k+1) kFinish)
      exact (safe p owner (live k startK kFinish)).elim
  subst mode
  have inputOwner := (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
  obtain ⟨d, dk, _, v, _, received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a, ad, u, sent, ordinal⟩ := receive_has_wire_occurrence run received
  exact ⟨k, startK, kFinish, ⟨⟨p, owner, live k startK kFinish, q, l, tail, t, event, head, old, entered, inputOwner, a, d, u, v,
    ad, dk, sent, received, ordinal, sent_settled_initiate_has_chain run a sent rfl⟩⟩⟩

/-- On a continuously occupied slot, choose the first actual core change
after a named observation. The earlier core persists all the way to that
service, and the new wave is settled. -/
theorem first_live_probe_core_change_has_settled_wave
    (run : r.IsExecution (network G)) {start finish i p old}
    (ordered : start ≤ finish) (owner : G.source p = i)
    (counts : ∀ k ≤ finish, ProbeMessageInvariant G (r.stateAt k))
    (live : ∀ k, start ≤ k → k < finish → (r.stateAt k (.inl i)).testing = some p)
    (initialCore : (r.stateAt start (.inl i)).core = some old)
    (changed : (r.stateAt finish (.inl i)).core ≠ some old) :
    ∃ k core, start ≤ k ∧ k < finish ∧ core ≠ old ∧
      (∀ j, start ≤ j → j ≤ k → (r.stateAt j (.inl i)).core = some old) ∧
      Nonempty (SettledProbeCoreEntry G r i k core) := by
  classical
  let altered (j : Nat) := start ≤ j ∧ (r.stateAt j (.inl i)).core ≠ some old
  have occurs : ∃ j, altered j := ⟨finish, ordered, changed⟩
  let first := Nat.find occurs
  have firstAltered : altered first := Nat.find_spec occurs
  have bound : first ≤ finish := Nat.find_min' occurs ⟨ordered, changed⟩
  have pastStart : start < first := by
    exact lt_of_le_of_ne firstAltered.1 (fun eq => firstAltered.2 (eq ▸ initialCore))
  obtain ⟨k, step⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : first ≠ 0)
  have startK : start ≤ k := by omega
  have stays (j : Nat) (fromStart : start ≤ j) (before : j ≤ k) :
      (r.stateAt j (.inl i)).core = some old := by
    by_contra diff
    exact Nat.find_min occurs (show j < first by omega) ⟨fromStart, diff⟩
  have earlierNamed : (r.stateAt start (.inl i)).core ≠ none := by
    rw [initialCore]
    exact Option.some_ne_none _
  have stillNamed := core_present_persists run firstAltered.1 earlierNamed
  cases named : (r.stateAt first (.inl i)).core with
  | none => exact (stillNamed named).elim
  | some core =>
    have different : core ≠ old := by
      intro equal
      exact firstAltered.2 (named.trans (congrArg some equal))
    have notYet : (r.stateAt k (.inl i)).core ≠ some core := by
      rw [stays k startK le_rfl]
      exact fun same => different (Option.some.inj same).symm
    obtain ⟨h, kh, hFirst, entry⟩ :=
      live_probe_core_entry_has_settled_wave run (by omega : k ≤ first) owner
        (fun j before => counts j (before.trans bound))
        (fun j after before => live j (startK.trans after) (before.trans_le bound))
        notYet named
    have hk : h = k := by omega
    subst h
    exact ⟨k, core, startK, by omega, different, stays, entry⟩

/-- The absorbing endpoint of the installed wave is already connected to
the installer before the installation, under the completed-link prefix. -/
theorem SettledProbeCoreEntry.has_connected_absorption
    {W : WeightedLinks Node Port} (run : r.IsExecution (network W.toLinks))
    {i k core} (entry : SettledProbeCoreEntry W.toLinks r i k core)
    (linked : InitiatesUseCompletedLinks W r k) :
    ∃ root stage, stage < entry.sendAt ∧
      Nonempty (SettledAbsorption W.toLinks r root stage entry.level core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) i := by
  obtain ⟨root, stage, early, source, connection⟩ := entry.chain.connected_root run
    (entry.beforeDelivery.trans entry.beforeInstallation)
  have target : W.target (W.reverse entry.input) = i :=
    (W.target_reverse entry.input).trans entry.inputOwner
  rw [target] at connection
  exact ⟨root, stage, early, source, linked.reachable le_rfl connection⟩


end DistributedAlgorithms.GHS.Protocol


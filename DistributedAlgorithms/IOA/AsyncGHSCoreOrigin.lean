import DistributedAlgorithms.IOA.AsyncGHSCoreState
import DistributedAlgorithms.IOA.AsyncGHSInitiateOrigin
import DistributedAlgorithms.IOA.AsyncGHSProbeOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

/-- An originating announcement is an actual Connect service with the protocol's
non-Basic guard. The witness retains the original edge and the generated pair. -/
def CoreSeedBefore (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n level core : Nat) : Prop :=
  ∃ j < n, ∃ i p k tail after,
    r.events.get? j = some (.internal i (), after) ∧
    (r.stateAt j (.inl i)).inbox = (p, .connect k) :: tail ∧
    G.source p = i ∧
    let s := wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
    s.status p ≠ .basic ∧ s.level ≤ k ∧ level = s.level + 1 ∧ core = G.weight p

omit [DecidableEq Node] in
private theorem CoreSeedBefore.mono {r : Path (Config Node Port) (Action Node Port)}
    {a b l f : Nat} (seed : CoreSeedBefore G r a l f) (le : a ≤ b) :
    CoreSeedBefore G r b l f := by
  obtain ⟨j, earlier, witness⟩ := seed
  exact ⟨j, earlier.trans_le le, witness⟩

variable {r : Path (Config Node Port) (Action Node Port)}

private def StoredSeeds (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) : Prop :=
  ∀ i f, (r.stateAt n (.inl i)).core = some f →
    CoreSeedBefore G r n (r.stateAt n (.inl i)).level f

private def QueuedSeeds (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) : Prop :=
  ∀ i e l f m, (e, Packet.initiate l f m) ∈ (r.stateAt n (.inl i)).outbox →
    CoreSeedBefore G r n l f

private theorem inbox_initiate_seed (run : r.IsExecution (network G)) {n : Nat}
    (earlier : ∀ j < n, QueuedSeeds G r j)
    {i p l f m} (mem : (p, Packet.initiate l f m) ∈ (r.stateAt n (.inl i)).inbox) :
    CoreSeedBefore G r n l f := by
  obtain ⟨_, k, receivedEarlier, t, received⟩ := inbox_packet_has_receive run n mem
  obtain ⟨j, sentEarlier, u, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  have before := sentEarlier.trans receivedEarlier
  exact (earlier j before _ _ _ _ _ (sent_packet_in_outbox run sent)).mono before.le

private theorem all_core_seeds (run : r.IsExecution (network G)) (n : Nat) :
    StoredSeeds G r n ∧ QueuedSeeds G r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro i f stored
      cases n with
      | zero =>
        have init : r.start (.inl i) = initial := run.1 (.inl i)
        simp [Path.stateAt, init, initial] at stored
      | succ k =>
        have retained (core : (r.stateAt k (.inl i)).core = some f)
            (level : (r.stateAt (k + 1) (.inl i)).level = (r.stateAt k (.inl i)).level) :
            CoreSeedBefore G r (k + 1) (r.stateAt (k + 1) (.inl i)).level f :=
          level ▸ ((ih k (Nat.lt_succ_self k)).1 i f core).mono (Nat.le_succ k)
        cases event : r.events.get? k with
        | none =>
          have same : r.stateAt (k+1) = r.stateAt k := by simp only [Path.stateAt, event]
          exact retained (same ▸ stored) (congrArg (fun s : Config Node Port => (s (.inl i)).level) same)
        | some hit =>
          obtain ⟨a,t⟩ := hit
          have same : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
          have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
            (run.2 _ _ _ event).2 (.inl i)
          unfold Participates at part
          split at part
          · have eq : r.stateAt (k + 1) (.inl i) = r.stateAt k (.inl i) := by rw [same, part]
            exact retained (eq ▸ stored) (congrArg State.level eq)
          · rw [same] at stored ⊢
            obtain old | ⟨p, mode, tail, _, head⟩ :=
              (local_core_cases part (sleeping_core_invariant.stateAt run k i)).2 f stored
            · exact old.2 ▸ ((ih k (Nat.lt_succ_self k)).1 i f old.1).mono (Nat.le_succ k)
            · exact (inbox_initiate_seed run (fun j h => (ih j (h.trans (Nat.lt_succ_self k))).2)
                (head ▸ List.mem_cons_self ..)).mono (Nat.le_succ k)
    · intro i e l f m pending
      obtain ⟨j, prior, t, p, packet, tail, event, head, origin⟩ :=
        queued_initiate_has_origin run n pending
      have atHead : (p,packet) ∈ (r.stateAt j (.inl i)).inbox :=
        head ▸ List.mem_cons_self ..
      cases origin with
      | forward =>
        exact (inbox_initiate_seed run (fun a ha => (ih a (ha.trans prior)).2) atHead).mono prior.le
      | absorb _ core =>
        have well : SleepingCore {r.stateAt j (.inl i) with inbox := tail} :=
          sleeping_core_invariant.stateAt run j i
        obtain ⟨old, level⟩ := wake_stored_core well core
        exact level ▸ ((ih j prior).1 i _ old).mono prior.le
      | announce ready marked =>
        exact ⟨j, prior, i, _, _, tail, t, event, head,
          (inbox_packet_has_receive run j atHead).1, marked, ready, rfl, rfl⟩

/-- Every stored core name traces to an earlier physical Connect handler. -/
theorem stored_core_has_seed (run : r.IsExecution (network G)) {n i f}
    (stored : (r.stateAt n (.inl i)).core = some f) :
    CoreSeedBefore G r n (r.stateAt n (.inl i)).level f :=
  (all_core_seeds run n).1 i f stored

/-- Every sent Initiate traces to an earlier physical Connect handler. -/
theorem sent_initiate_has_seed (run : r.IsExecution (network G)) {n e l f m t}
    (sent : r.events.get? n = some (.send e (.initiate l f m), t)) :
    CoreSeedBefore G r n l f :=
  (all_core_seeds run n).2 _ e l f m (sent_packet_in_outbox run sent)

private theorem queued_test_has_seed (run : r.IsExecution (network G)) {n i e l f}
    (pending : (e, Packet.test l (some f)) ∈ (r.stateAt n (.inl i)).outbox) :
    CoreSeedBefore G r n l f := by
  -- Generalize the optional tag so that each ProbeOrigin constructor can refine it.
  suffices all : ∀ tag, (e, Packet.test l tag) ∈ (r.stateAt n (.inl i)).outbox →
      ∀ name, tag = some name → CoreSeedBefore G r n l name by
    exact all (some f) pending f rfl
  intro tag mem
  obtain ⟨j, prior, t, p, packet, tail, _, head, origin⟩ :=
    pending_test_has_probe_origin run n mem
  cases origin with
  | initiate =>
    intro name eq
    cases eq
    exact (inbox_initiate_seed run (fun a _ => (all_core_seeds run a).2)
      (head ▸ List.mem_cons_self ..)).mono prior.le
  | reject =>
    intro name eq
    exact (stored_core_has_seed run eq).mono prior.le
  | crossed =>
    intro name eq
    have well : SleepingCore {r.stateAt j (.inl i) with inbox := tail} :=
      sleeping_core_invariant.stateAt run j i
    obtain ⟨old, level⟩ := wake_stored_core well eq
    exact level ▸ (stored_core_has_seed run old).mono prior.le

/-- A Test with a present core has the same causal provenance as a stored core or
an Initiate. This includes retries and the first probe on a searching Initiate. -/
theorem sent_test_has_core_seed (run : r.IsExecution (network G)) {n e l f t}
    (sent : r.events.get? n = some (.send e (.test l (some f)), t)) :
    CoreSeedBefore G r n l f :=
  queued_test_has_seed run (sent_packet_in_outbox run sent)

theorem inbox_test_has_core_seed (run : r.IsExecution (network G)) {n i p l f}
    (mem : (p, Packet.test l (some f)) ∈ (r.stateAt n (.inl i)).inbox) :
    CoreSeedBefore G r n l f := by
  obtain ⟨_, k, before, t, received⟩ := inbox_packet_has_receive run n mem
  obtain ⟨j, earlier, u, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  exact (sent_test_has_core_seed run sent).mono (earlier.trans before).le

omit [DecidableEq Node] in
theorem CoreSeedBefore.positive_level_and_edge {n l f : Nat}
    (seed : CoreSeedBefore G r n l f) : 0 < l ∧ ∃ p, G.weight p = f := by
  obtain ⟨_, _, _, p, _, _, _, _, _, _, _, _, level, name⟩ := seed
  exact ⟨level ▸ Nat.zero_lt_succ _, p, name.symm⟩

/-- The edge naming a core had already been marked Branch by the Connect sender
when the receiver announced the core. -/
theorem CoreSeedBefore.remote_branch (run : r.IsExecution (network G))
    {n l f : Nat} (seed : CoreSeedBefore G r n l f) :
    ∃ j < n, ∃ p, G.weight p = f ∧
      HasBranch (r.stateAt j) (G.target p) (G.reverse p) := by
  obtain ⟨j, prior, i, p, k, tail, _, _, head, _, _, _, _, name⟩ := seed
  have mem : (p, Packet.connect k) ∈ (r.stateAt j (.inl i)).inbox :=
    head ▸ List.mem_cons_self ..
  exact ⟨j, prior, p, name.symm, (inbox_connect_has_remote_branch run j mem).2⟩


end DistributedAlgorithms.GHS.Protocol


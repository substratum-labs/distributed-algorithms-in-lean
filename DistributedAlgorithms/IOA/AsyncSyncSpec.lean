import DistributedAlgorithms.Synchronous
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskDeadlines

/-!
# Chapter 16 (§§16.1–16.2): The Synchronizer Problem & Local Synchronizer

This module defines:
1. The **Synchronizer simulation specification** (§16.1) relating an asynchronous
   `PointToPoint` FIFO network execution to `Synchronous.run p input`.
2. The **Local Synchronizer (`LocalSync`)** (§16.2): every node sends an explicit
   round-tagged `Option M` packet on each outgoing edge in every round, buffers
   incoming packets by `(round, sender)`, and advances from round `r` to `r + 1`
   once all outgoing round-`r` packets have been sent and all incoming round-`r`
   packets have been received.
-/

namespace DistributedAlgorithms.Synchronizers

open IOA
open DistributedAlgorithms.Synchronous

/-- Directed edges of a synchronous protocol `p.edge`. -/
abbrev SyncEdge {n : Nat} (edge : Fin n → Fin n → Bool) :=
  { uv : Fin n × Fin n // edge uv.1 uv.2 = true }

/-- Point-to-point topology induced by `edge : Fin n → Fin n → Bool`. -/
def syncTopology {n : Nat} (edge : Fin n → Fin n → Bool) :
    PointToPoint.Topology (Fin n) (SyncEdge edge) where
  source e := e.1.1
  target e := e.1.2

/-- Synchronous simulation specification (§16.1): an asynchronous execution simulates
`Synchronous.Protocol p` on `input` if every node's local state at every boundary matches
`Synchronous.run p input` at its current round, rounds never regress, and every node
reaches every round `R`. -/
structure SimulatesSynchronous {n : Nat} {I S M : Type}
    (p : Protocol n I S M) (input : Fin n → I)
    {Cfg Act : Type} (r : Path Cfg Act)
    (roundOf : Cfg → Fin n → Nat) (simStateOf : Cfg → Fin n → S) : Prop where
  startZero : ∀ v, roundOf (r.stateAt 0) v = 0
  roundMono : ∀ v, Monotone (fun k => roundOf (r.stateAt k) v)
  stateSound : ∀ k v, simStateOf (r.stateAt k) v = Synchronous.run p input (roundOf (r.stateAt k) v) v
  allRoundsReached : ∀ R v, ∃ k, roundOf (r.stateAt k) v = R

namespace LocalSync

/-- Round-tagged packet carrying an explicit `Option M` (so `none` acts as a null/dummy
synchronization message on edges where the synchronous protocol sends nothing). -/
structure Packet (M : Type) where
  round : Nat
  payload : Option M
  deriving DecidableEq

instance {M : Type} : Nonempty (Packet M) := ⟨⟨0, none⟩⟩

/-- Local state of node `v` in `LocalSync`. -/
structure Local (n : Nat) (S M : Type) where
  round : Nat
  state : S
  sent : Fin n → Bool
  inbox : Nat → Fin n → Option (Option M)
  stopped : Bool

/-- Initial local state of node `v` in `LocalSync`. -/
def initialLocal {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (v : Fin n) : Local n S M where
  round := 0
  state := p.init v (input v)
  sent := fun _ => false
  inbox := fun _ _ => none
  stopped := false

/-- Actions of `LocalSync`: point-to-point FIFO sends/receives, per-node `advance`
(`.internal v ()`), and external `stop` inputs. -/
abbrev Act {n : Nat} (edge : Fin n → Fin n → Bool) (M : Type) :=
  PointToPoint.Action (Fin n) (SyncEdge edge) (Packet M) Empty Empty Unit

/-- Global configuration of `LocalSync`. -/
abbrev Config {n : Nat} (edge : Fin n → Fin n → Bool) (S M : Type) :=
  (c : PointToPoint.Component (Fin n) (SyncEdge edge)) →
    PointToPoint.LocalState (fun _ : Fin n => Local n S M) (Packet M) c

/-- Extract node `v`'s local state from a `LocalSync` configuration. -/
def node {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (s : Config edge S M) (v : Fin n) : Local n S M := s (.inl v)

/-- Extract the FIFO transit queue on edge `e` from a `LocalSync` configuration. -/
def transit {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (s : Config edge S M) (e : SyncEdge edge) : List (Packet M) := s (.inr e)

/-- Readiness predicate for node `v` to advance from `st.round` to `st.round + 1`:
all outgoing edges for `st.round` have been sent, and all incoming edges for `st.round`
have delivered their packet into `st.inbox st.round`. -/
def readyToAdvance {n : Nat} {S M : Type} (edge : Fin n → Fin n → Bool)
    (v : Fin n) (st : Local n S M) : Prop :=
  st.stopped = false ∧
  (∀ w : Fin n, edge v w = true → st.sent w = true) ∧
  (∀ u : Fin n, edge u v = true → (st.inbox st.round u).isSome = true)

/-- Reconstruct the synchronous inbox `Fin n → Option M` for node `v` at `st.round`. -/
def roundInbox {n : Nat} {S M : Type} (edge : Fin n → Fin n → Bool)
    (v : Fin n) (st : Local n S M) : Fin n → Option M :=
  fun u => if edge u v = true then (st.inbox st.round u).join else none

/-- Next local state of node `v` upon executing `advance`. -/
def advanceState {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (v : Fin n) (st : Local n S M) : Local n S M where
  round := st.round + 1
  state := p.update v st.state (roundInbox p.edge v st)
  sent := fun _ => false
  inbox := st.inbox
  stopped := st.stopped

/-- Local transition relation of node `v` in `LocalSync`. -/
def localStep {n : Nat} {I S M : Type} (p : Protocol n I S M) (v : Fin n)
    (s : Local n S M) (a : Act p.edge M) (t : Local n S M) : Prop :=
  match a with
  | .invoke _ x => x.elim
  | .respond _ y => y.elim
  | .stop j => j = v ∧ t = { s with stopped := true }
  | .send e pkt =>
      e.1.1 = v ∧
      s.stopped = false ∧
      s.sent e.1.2 = false ∧
      pkt = ⟨s.round, p.send v s.state e.1.2⟩ ∧
      t = { s with sent := Function.update s.sent e.1.2 true }
  | .receive e pkt =>
      e.1.2 = v ∧
      t = { s with inbox := fun r' u' =>
        if r' = pkt.round ∧ u' = e.1.1 then some pkt.payload else s.inbox r' u' }
  | .internal j () =>
      j = v ∧
      readyToAdvance p.edge v s ∧
      t = advanceState p v s

/-- Process automaton for node `v` in `LocalSync`. -/
def process {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I)
    (v : Fin n) : Automaton (Local n S M) (Act p.edge M) where
  role a := PointToPoint.role (syncTopology p.edge) (.inl v) a
  initial s := s = initialLocal p input v
  initialized := ⟨initialLocal p input v, rfl⟩
  step := localStep p v
  step_labeled {s a t} h := by
    cases a with
    | invoke _ x => exact x.elim
    | respond _ y => exact y.elim
    | stop j =>
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | send e _ =>
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control, syncTopology]
    | receive e _ =>
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology]
    | internal j _ =>
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control]
  input_enabled s a h := by
    cases a with
    | invoke _ x => exact x.elim
    | respond _ y => exact y.elim
    | internal j _ =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at h; split_ifs at h
    | send e _ =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at h; split_ifs at h
    | stop j =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at h
      exact ⟨{ s with stopped := true }, h, rfl⟩
    | receive e pkt =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at h
      exact ⟨{ s with inbox := fun r' u' =>
        if r' = pkt.round ∧ u' = e.1.1 then some pkt.payload else s.inbox r' u' }, h, rfl⟩

/-- Point-to-point endpoint family for `LocalSync`. -/
def endpoints {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I) :
    PointToPoint.Endpoints (syncTopology p.edge) (fun _ : Fin n => Local n S M)
      (Packet M) Empty Empty Unit where
  process := process p input
  interface _ _ := rfl

/-- Composed asynchronous FIFO network for `LocalSync`. -/
noncomputable def network {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I) :
    Automaton (Config p.edge S M) (Act p.edge M) :=
  PointToPoint.network (endpoints p input)

/-- Local task identifier at node `v`: either an outgoing edge send task or the local
`advance` task. -/
abbrev LocalTask {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) :=
  { e : SyncEdge edge // e.1.1 = v } ⊕ Unit

/-- Map controlled local actions of node `v` to their `LocalTask`. -/
def taskOf {n : Nat} {edge : Fin n → Fin n → Bool} {M : Type} (v : Fin n) :
    Act edge M → Option (LocalTask edge v)
  | .send e _ => if h : e.1.1 = v then some (.inl ⟨e, h⟩) else none
  | .internal j () => if j = v then some (.inr ()) else none
  | _ => none

/-- Local task partition for node `v`. -/
def processTasks {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I)
    (v : Fin n) : TaskPartition (process p input v) where
  Task := LocalTask p.edge v
  member c a := taskOf v a = some c
  nonempty c := by
    cases c with
    | inl e => exact ⟨.send e.1 ⟨0, none⟩, by simp [taskOf, e.2]⟩
    | inr u => exact ⟨.internal v (), by simp [taskOf]⟩
  covers a := by
    constructor
    · intro h
      cases a with
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop _ | receive _ _ =>
        rcases h with h | h <;>
          (simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] at h; split_ifs at h)
      | send e _ =>
        have he : e.1.1 = v := by
          by_contra hne
          rcases h with h | h <;>
            simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at h
        exact ⟨.inl ⟨e, he⟩, by simp [taskOf, he]⟩
      | internal j _ =>
        have hj : j = v := by
          by_contra hne
          rcases h with h | h <;>
            simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at h
        exact ⟨.inr (), by simp [taskOf, hj]⟩
    · rintro ⟨c, h⟩
      cases a with
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop _ | receive _ _ => simp [taskOf] at h
      | send e _ =>
        simp only [taskOf] at h
        split_ifs at h with he
        · left; simp [process, PointToPoint.role, PointToPoint.control, syncTopology, he]
      | internal j _ =>
        simp only [taskOf] at h
        split_ifs at h with hj
        · right; simp [process, PointToPoint.role, PointToPoint.control, hj]
  disjoint hc hd := Option.some.inj (hc.symm.trans hd)

/-- Network-wide task partition for `LocalSync` (per-edge sends, per-node advances,
and per-edge FIFO deliveries). -/
noncomputable def tasks {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I) :
    TaskPartition (network p input) :=
  PointToPoint.tasks (endpoints p input) (processTasks p input)

/-- Stop-free predicate for `LocalSync` executions. -/
def NoStops {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Prop :=
  ∀ k j u, r.events.get? k ≠ some (.stop j, u)

/-- Count of `.send` events in the prefix `[0, k)` of execution `r`. -/
def prefixSends {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    prefixSends r k +
      match r.events.get? k with
      | some (.send _ _, _) => 1
      | _ => 0

end LocalSync

end DistributedAlgorithms.Synchronizers

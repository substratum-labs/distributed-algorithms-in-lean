import DistributedAlgorithms.IOA.AsyncSyncSpec

/-!
# §16.3 The Safe Synchronizer: Front-End, Ack-Based Channels, and Safe Interface

Models Lynch's Safe Synchronizer front-end and acknowledgement-based channels (§§16.3.1–16.3.3)
as a real `PointToPoint.network` IOA over a symmetric graph `p.edge`:
- **Packets (`SafePacket M`)**:
  - `.app round msg`: application message sent on `e = (u, v)` ONLY when `p.send u state v = some msg`
    (zero dummy packets on silent edges!).
  - `.ack round`: acknowledgement sent on the reverse edge `(v, u)` upon receiving `.app round msg`.
- **External interface with any Safe Controller**:
  - `Output := Nat`: `respond v r` emits `safe(v, r)` once `v` has sent all non-`none` round-`r`
    application messages and received `ack(r)` for every one of them.
  - `Input := Nat`: `invoke v r` delivers `go(v, r)` from the Safe Controller (Alpha, Beta, Gamma, etc.).
- **Local transitions**:
  - `send (.app r msg)` on `e = (v, w)` when `p.send v state w = some msg` and `sentApp w = false`.
  - `receive (.app r' msg)` on `e = (u, v)`: stores `inbox r' u := some msg` and marks `pendingAck r' u := true`.
  - `send (.ack r')` on `e = (v, u)` when `pendingAck r' u = true`: clears `pendingAck r' u := false`.
  - `receive (.ack r')` on `e = (w, v)`: marks `acked r' w := true`.
  - `respond v r` (`safe(v, r)`): enabled when `r = round`, `safeEmitted r = false`, and every outgoing
    edge `(v, w)` with `(p.send v state w).isSome = true` has `sentApp w = true ∧ acked r w = true`.
  - `invoke v r` (`go(v, r)`): input-enabled; marks `goReceived r := true`.
  - `internal v ()` (`advance`): enabled when `safeEmitted round = true` and `goReceived round = true`;
    advances `round := round + 1`, computes `state := p.update v state (roundInbox ...)`, and resets `sentApp`.
-/

namespace DistributedAlgorithms.Synchronizers.SafeSync

open IOA
open DistributedAlgorithms.Synchronous

/-- Packets on the ack-based channel layer (§16.3.2). -/
inductive SafePacket (M : Type) : Type where
  | app (round : Nat) (msg : M)
  | ack (round : Nat)
  deriving DecidableEq

instance {M : Type} : Nonempty (SafePacket M) := ⟨.ack 0⟩

/-- Actions of the `SafeSync` front-end + ack-channel network.
`Input = Nat` is `go(v, r)`; `Output = Nat` is `safe(v, r)`; `Local = Unit` is `advance`. -/
abbrev Act {n : Nat} (edge : Fin n → Fin n → Bool) (M : Type) : Type :=
  PointToPoint.Action (Fin n) (SyncEdge edge) (SafePacket M) Nat Nat Unit

/-- Local state of node `v` in `SafeSync`. -/
structure Local (n : Nat) (S M : Type) where
  round : Nat
  state : S
  sentApp : Fin n → Bool
  acked : Nat → Fin n → Bool
  pendingAck : Nat → Fin n → Bool
  inbox : Nat → Fin n → Option M
  safeEmitted : Nat → Bool
  goReceived : Nat → Bool
  stopped : Bool

/-- Initial local state of node `v`. -/
def initialLocal {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I)
    (v : Fin n) : Local n S M where
  round := 0
  state := p.init v (input v)
  sentApp := fun _ => false
  acked := fun _ _ => false
  pendingAck := fun _ _ => false
  inbox := fun _ _ => none
  safeEmitted := fun _ => false
  goReceived := fun _ => false
  stopped := false

/-- Reconstructs the round-`r` incoming message vector from `st.inbox st.round`. -/
def roundInbox {n : Nat} {S M : Type} (edge : Fin n → Fin n → Bool)
    (v : Fin n) (st : Local n S M) : Fin n → Option M :=
  fun u => if edge u v then st.inbox st.round u else none

/-- Local safety condition for `v` at its current round: every outgoing edge with a non-`none`
application message has been sent and acknowledged. -/
def locallySafe {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (v : Fin n) (st : Local n S M) : Prop :=
  st.stopped = false ∧
  st.safeEmitted st.round = false ∧
  ∀ w : Fin n, p.edge v w = true → (p.send v st.state w).isSome = true →
    st.sentApp w = true ∧ st.acked st.round w = true

/-- State after advancing from `st.round` to `st.round + 1`. -/
def advanceState {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (v : Fin n) (st : Local n S M) : Local n S M :=
  { st with
    round := st.round + 1
    state := p.update v st.state (roundInbox p.edge v st)
    sentApp := fun _ => false }

/-- Local transition relation of node `v` in `SafeSync`. -/
def localStep {n : Nat} {I S M : Type} (p : Protocol n I S M) (v : Fin n)
    (st : Local n S M) (a : Act p.edge M) (st' : Local n S M) : Prop :=
  match a with
  | .invoke j r =>
      j = v ∧ st' = { st with goReceived := Function.update st.goReceived r true }
  | .respond j r =>
      j = v ∧ r = st.round ∧ locallySafe p v st ∧
      st' = { st with safeEmitted := Function.update st.safeEmitted r true }
  | .stop j =>
      j = v ∧ st' = { st with stopped := true }
  | .send e (.app r msg) =>
      e.1.1 = v ∧ st.stopped = false ∧ r = st.round ∧
      st.sentApp e.1.2 = false ∧ p.send v st.state e.1.2 = some msg ∧
      st' = { st with sentApp := Function.update st.sentApp e.1.2 true }
  | .send e (.ack r) =>
      e.1.1 = v ∧ st.stopped = false ∧ st.pendingAck r e.1.2 = true ∧
      st' = { st with
        pendingAck := fun r' u => if r' = r ∧ u = e.1.2 then false else st.pendingAck r' u }
  | .receive e (.app r msg) =>
      e.1.2 = v ∧
      st' = { st with
        inbox := fun r' u => if r' = r ∧ u = e.1.1 then some msg else st.inbox r' u
        pendingAck := fun r' u => if r' = r ∧ u = e.1.1 then true else st.pendingAck r' u }
  | .receive e (.ack r) =>
      e.1.2 = v ∧
      st' = { st with
        acked := fun r' w => if r' = r ∧ w = e.1.1 then true else st.acked r' w }
  | .internal j () =>
      j = v ∧ st.stopped = false ∧
      st.safeEmitted st.round = true ∧ st.goReceived st.round = true ∧
      st' = advanceState p v st

/-- Process automaton for node `v` in `SafeSync`. -/
def process {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I)
    (v : Fin n) : Automaton (Local n S M) (Act p.edge M) where
  role a := PointToPoint.role (syncTopology p.edge) (.inl v) a
  initial s := s = initialLocal p input v
  step := localStep p v
  initialized := ⟨initialLocal p input v, rfl⟩
  step_labeled := by
    intro s a t h
    cases a with
    | invoke j r =>
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | respond j r =>
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control]
    | stop j =>
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | send e pkt =>
      cases pkt with
      | app r msg =>
        rcases h with ⟨rfl, _⟩
        simp [PointToPoint.role, PointToPoint.control, syncTopology]
      | ack r =>
        rcases h with ⟨rfl, _⟩
        simp [PointToPoint.role, PointToPoint.control, syncTopology]
    | receive e pkt =>
      cases pkt with
      | app r msg =>
        rcases h with ⟨rfl, _⟩
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology]
      | ack r =>
        rcases h with ⟨rfl, _⟩
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology]
    | internal j d =>
      cases d
      rcases h with ⟨rfl, _⟩
      simp [PointToPoint.role, PointToPoint.control]
  input_enabled := by
    intro s a hRole
    cases a with
    | invoke j r =>
      have hEq : j = v := by
        by_contra hne
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hRole
      subst hEq
      exact ⟨{ s with goReceived := Function.update s.goReceived r true }, rfl, rfl⟩
    | stop j =>
      have hEq : j = v := by
        by_contra hne
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hRole
      subst hEq
      exact ⟨{ s with stopped := true }, rfl, rfl⟩
    | receive e pkt =>
      have hEq : e.1.2 = v := by
        by_contra hne
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hRole
      subst hEq
      cases pkt with
      | app r msg => exact ⟨_, rfl, rfl⟩
      | ack r => exact ⟨_, rfl, rfl⟩
    | respond j r =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hRole
      split_ifs at hRole
    | send e pkt =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at hRole
      split_ifs at hRole
    | internal j d =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hRole
      split_ifs at hRole

/-- Endpoints record for `SafeSync`. -/
def endpoints {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I) :
    PointToPoint.Endpoints (syncTopology p.edge) (fun _ => Local n S M)
      (SafePacket M) Nat Nat Unit where
  process := process p input
  interface _ _ := rfl

/-- Global configuration of `SafeSync`. -/
abbrev Config {n : Nat} (edge : Fin n → Fin n → Bool) (S M : Type) : Type :=
  (c : PointToPoint.Component (Fin n) (SyncEdge edge)) →
    PointToPoint.LocalState (fun _ : Fin n => Local n S M) (SafePacket M) c

/-- Composed `PointToPoint` network automaton for `SafeSync`. -/
noncomputable def network {n : Nat} {I S M : Type} (p : Protocol n I S M) (input : Fin n → I) :
    Automaton (Config p.edge S M) (Act p.edge M) :=
  PointToPoint.network (endpoints p input)

/-- Node projection from a global `SafeSync` configuration. -/
def node {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (s : Config edge S M) (v : Fin n) : Local n S M :=
  s (.inl v)

/-- Channel queue projection from a global `SafeSync` configuration. -/
def transit {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (s : Config edge S M) (e : SyncEdge edge) : List (SafePacket M) :=
  s (.inr e)

/-- Per-node locally controlled task index for `SafeSync`:
- `.inl e`: send round-`r` application message on outgoing edge `e`
- `.inr (.inl (e, r))`: send `ack(r)` on outgoing edge `e`
- `.inr (.inr (.inl ()))`: emit `respond v r` (`safe(v, r)`)
- `.inr (.inr (.inr ()))`: execute `internal v ()` (`advance`) -/
abbrev NodeTask {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) : Type :=
  { e : SyncEdge edge // e.1.1 = v } ⊕ ({ e : SyncEdge edge // e.1.1 = v } × Nat) ⊕ Unit ⊕ Unit

/-- Maps each locally controlled action of node `v` to its `NodeTask`. -/
def taskOf {n : Nat} {edge : Fin n → Fin n → Bool} {M : Type} (v : Fin n) :
    Act edge M → Option (NodeTask edge v)
  | .send e (.app _ _) => if h : e.1.1 = v then some (.inl ⟨e, h⟩) else none
  | .send e (.ack r) => if h : e.1.1 = v then some (.inr (.inl (⟨e, h⟩, r))) else none
  | .respond j _ => if j = v then some (.inr (.inr (.inl ()))) else none
  | .internal j () => if j = v then some (.inr (.inr (.inr ()))) else none
  | _ => none

/-- Task partition for node `v` in `SafeSync`. Requires `[Nonempty M]` so every `appSend` task
class is inhabited. -/
def processTasks {n : Nat} {I S M : Type} [hM : Nonempty M]
    (p : Protocol n I S M) (input : Fin n → I)
    (v : Fin n) : TaskPartition (process p input v) where
  Task := NodeTask p.edge v
  member t a := taskOf v a = some t
  nonempty t := by
    rcases t with e | ⟨e, r⟩ | ⟨⟩ | ⟨⟩
    · obtain ⟨m⟩ := hM
      exact ⟨.send e.1 (.app 0 m), by simp [taskOf, e.2]⟩
    · exact ⟨.send e.1 (.ack r), by simp [taskOf, e.2]⟩
    · exact ⟨.respond v 0, by simp [taskOf]⟩
    · exact ⟨.internal v (), by simp [taskOf]⟩
  covers a := by
    constructor
    · intro hLoc
      cases a with
      | invoke _ _ | stop _ =>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hLoc
        split_ifs at hLoc <;> simp at hLoc
      | receive e pkt =>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at hLoc
        split_ifs at hLoc <;> simp at hLoc
      | send e pkt =>
        have hSrc : e.1.1 = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hLoc
        cases pkt with
        | app r m => exact ⟨.inl ⟨e, hSrc⟩, by simp [taskOf, hSrc]⟩
        | ack r => exact ⟨.inr (.inl (⟨e, hSrc⟩, r)), by simp [taskOf, hSrc]⟩
      | respond j r =>
        have hEq : j = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hLoc
        exact ⟨.inr (.inr (.inl ())), by simp [taskOf, hEq]⟩
      | internal j d =>
        cases d
        have hEq : j = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hLoc
        exact ⟨.inr (.inr (.inr ())), by simp [taskOf, hEq]⟩
    · rintro ⟨t, ht⟩
      cases a with
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at ht
      | send e pkt =>
        cases pkt <;> simp only [taskOf] at ht <;> split_ifs at ht with hSrc <;>
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, syncTopology, hSrc]
      | respond j r =>
        simp only [taskOf] at ht; split_ifs at ht with hEq
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, hEq]
      | internal j d =>
        cases d
        simp only [taskOf] at ht; split_ifs at ht with hEq
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, hEq]
  disjoint h1 h2 := Option.some.inj (h1.symm.trans h2)

/-- Full network task partition for `SafeSync`. -/
noncomputable def tasks {n : Nat} {I S M : Type} [Nonempty M]
    (p : Protocol n I S M) (input : Fin n → I) :
    TaskPartition (network p input) :=
  PointToPoint.tasks (endpoints p input) (processTasks p input)

/-- Fault-free execution: the environment never delivers `.stop`. -/
def NoStops {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Prop :=
  ∀ k j u, r.events.get? k ≠ some (.stop j, u)

/-- **§16.3.3 Safe Controller Soundness**: whenever the controller delivers `go(v, r')` (`invoke v r'`)
at step `k`, every in-neighbor `u` of `v` has already emitted `safe(u, r')` by step `k`. -/
def SafeControllerSound {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Prop :=
  ∀ (k : Nat) (v : Fin n) (r' : Nat) (u : Config edge S M),
    r.events.get? k = some (.invoke v r', u) →
    ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).safeEmitted r' = true

/-- **§16.3.3 Safe Controller Liveness**: whenever every in-neighbor `w` of `v` has emitted
`safe(w, r')` by step `k`, the controller eventually delivers `go(v, r')` (`invoke v r'`). -/
def SafeControllerLive {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Prop :=
  ∀ (k : Nat) (v : Fin n) (r' : Nat),
    (∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).safeEmitted r' = true) →
    ∃ j, ∃ u, r.events.get? j = some (.invoke v r', u)

/-- **§16.3.3 Safe Controller Timed Latency `T_ctrl`**: whenever every in-neighbor `w` of `v` has
emitted `safe(w, r')` by step `k`, `go(v, r')` is delivered at some step `j` with
`time (j + 1) ≤ time k + T_ctrl`. -/
def SafeControllerTimed {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) (time : Nat → NNReal) (T_ctrl : NNReal) : Prop :=
  ∀ (k : Nat) (v : Fin n) (r' : Nat),
    (∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).safeEmitted r' = true) →
    ∃ j, ∃ u, r.events.get? j = some (.invoke v r', u) ∧ time (j + 1) ≤ time k + T_ctrl

/-- Counts `.app` sends in the prefix `[0, k)`. -/
def appSends {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    appSends r k + match r.events.get? k with
      | some (.send _ (.app _ _), _) => 1
      | _ => 0

/-- Counts `.ack` sends in the prefix `[0, k)`. -/
def ackSends {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    ackSends r k + match r.events.get? k with
      | some (.send _ (.ack _), _) => 1
      | _ => 0

end DistributedAlgorithms.Synchronizers.SafeSync

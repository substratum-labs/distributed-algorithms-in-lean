import DistributedAlgorithms.HS
import DistributedAlgorithms.IOA.PointToPoint

/-! Asynchronous Hirschberg–Sinclair with two FIFO ports at each endpoint. -/
namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Side Packet)
open PointToPoint (Topology Endpoints)

inductive Task where
  | send (side : Side)
  | advancePhase
  | announce

local instance : Countable Task :=
  ⟨⟨fun
    | .send .left => 0
    | .send .right => 1
    | .advancePhase => 2
    | .announce => 3, by
      intro a b same
      cases a <;> cases b
      all_goals first | rfl | (rename_i side; cases side <;> contradiction) |
        (rename_i d₁ d₂; cases d₁ <;> cases d₂ <;> first | rfl | contradiction) |
        contradiction⟩⟩

variable {n : Nat} [NeZero n]

abbrev Edge (n : Nat) := Fin n × Side
abbrev Act (n : Nat) := PointToPoint.Action (Fin n) (Edge n) Packet Empty Unit Unit

structure Local where
  search : HS.Local
  pending : Side → List Packet
  reported : Bool
  stopped : Bool

abbrev Config (n : Nat) := PointToPoint.NetworkState (fun _ : Fin n => Local) (Edge n) Packet

def topology : Topology (Fin n) (Edge n) :=
  ⟨Prod.fst, fun (i, side) => HS.route i side⟩

scoped instance : Countable Side :=
  ⟨⟨fun side => if side = .left then 0 else 1, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩⟩

scoped instance : Nonempty Packet := ⟨.reply 0 0 .left⟩

/-- Each emitted packet is appended to the corresponding local port queue. -/
def appendOut (before : Side → List Packet) (out : HS.Outbox) (side : Side) : List Packet :=
  before side ++ (out.filterMap fun (port, packet) =>
    if port = side then some packet else none)

def initial (own : Nat) : Local :=
  ⟨HS.initial 0, appendOut (fun _ => []) (HS.probes own 0), false, false⟩

/-- Process one received packet. Election is latched separately from reporting. -/
def incoming (own : Nat) (s : Local) (packet : Packet) : Local :=
  if s.stopped then s
  else
    let (search, out) := HS.receive own s.search packet
    {s with search := {search with announced := false}, pending := appendOut s.pending out}

def ready (s : Local) : Prop :=
  s.search.leftAck = true ∧ s.search.rightAck = true ∧ s.search.elected = false

def nextPhase (own : Nat) (s : Local) : Local :=
  let (search, out) := HS.finish own s.search
  {s with search := search, pending := appendOut s.pending out}

/-- The endpoint uses its own identifier, incoming packet and local queues. -/
def localStep (uid : Fin n → Nat) (i : Fin n) (s : Local) : Act n → Local → Prop
  | .send (j, side) packet, t =>
      j = i ∧ s.stopped = false ∧
        ∃ rest, s.pending side = packet :: rest ∧
          t = {s with pending := Function.update s.pending side rest}
  | .receive e packet, t => topology.target e = i ∧ t = incoming (uid i) s packet
  | .internal j _, t =>
      j = i ∧ s.stopped = false ∧ ready s ∧ t = nextPhase (uid i) s
  | .respond j _, t =>
      j = i ∧ s.stopped = false ∧ s.search.elected = true ∧ s.reported = false ∧
        t = {s with reported := true}
  | .stop j, t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x, _ => nomatch x

def process (uid : Fin n → Nat) (i : Fin n) : Automaton Local (Act n) where
  role := PointToPoint.role topology (.inl i)
  initial s := s = initial (uid i)
  step := localStep uid i
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | send e packet =>
      obtain ⟨j, side⟩ := e
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, topology]
    | receive e packet =>
      obtain ⟨hit, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hit]
    | respond j _ | stop j | internal j _ =>
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x => exact x.elim
    | send | respond | internal =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at role
      split at role <;> contradiction
    | stop j =>
      have hit : j = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      exact ⟨_, hit, rfl⟩
    | receive e packet =>
      have hit : topology.target e = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      exact ⟨_, hit, rfl⟩

def endpoints (uid : Fin n → Nat) : Endpoints (topology (n := n)) (fun _ => Local)
    Packet Empty Unit Unit :=
  ⟨process uid, fun _ _ => rfl⟩

noncomputable abbrev network (uid : Fin n → Nat) : Automaton (Config n) (Act n) :=
  PointToPoint.network (endpoints uid)

def processTasks (uid : Fin n → Nat) (i : Fin n) : TaskPartition (process uid i) where
  Task := Task
  member c a := match a with
    | .send (j, side) _ => j = i ∧ c = .send side
    | .internal j _ => j = i ∧ c = .advancePhase
    | .respond j _ => j = i ∧ c = .announce
    | _ => False
  nonempty
    | .send side => ⟨.send (i, side) (.reply (uid i) 0 side), rfl, rfl⟩
    | .advancePhase => ⟨.internal i (), rfl, rfl⟩
    | .announce => ⟨.respond i (), rfl, rfl⟩
  covers a := by
    cases a
    case invoke _ x => exact x.elim
    case' send e _ => cases e
    all_goals
      simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener, topology]
      split <;> simp_all
  disjoint := by
    intro c d a hc hd
    cases a
    case' send e _ => cases e
    all_goals simp_all

abbrev tasks (uid : Fin n → Nat) : TaskPartition (network uid) :=
  PointToPoint.tasks (endpoints uid) (processTasks uid)

abbrev node (s : Config n) (i : Fin n) : Local := s (.inl i)
abbrev queue (s : Config n) (e : Edge n) : List Packet := s (.inr e)

theorem node_step {uid : Fin n → Nat} {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (i : Fin n) :
    Participates (process uid i) (node s i) a (node t i) := step.2 (.inl i)

omit [NeZero n] in
/-- The port remains distinct when both neighbors are the same process. -/
theorem ports_distinct (i : Fin n) :
    ((i, .left) : Edge n) ≠ (i, .right) := by
  intro same
  cases congrArg Prod.snd same

theorem initial_node {uid : Fin n → Nat} {s : Config n}
    (init : (network uid).initial s) (i : Fin n) : node s i = initial (uid i) := init (.inl i)

theorem initial_queue {uid : Fin n → Nat} {s : Config n}
    (init : (network uid).initial s) (e : Edge n) : queue s e = [] := init (.inr e)

theorem send_node {uid : Fin n → Nat} {s t : Config n} {i : Fin n} {d : Side} {p : Packet}
    (step : (network uid).step s (.send (i, d) p) t) :
    (node s i).stopped = false ∧ ∃ rest, (node s i).pending d = p :: rest ∧
      node t i = {node s i with pending := Function.update (node s i).pending d rest} := by
  have piece := node_step step i
  simpa [Participates, process, PointToPoint.role, PointToPoint.control, topology, localStep]
    using piece

theorem receive_node {uid : Fin n → Nat} {s t : Config n} {e : Edge n} {p : Packet}
    (step : (network uid).step s (.receive e p) t) :
    node t (topology.target e) = incoming (uid (topology.target e)) (node s (topology.target e)) p := by
  have piece := node_step step (topology.target e)
  simpa [Participates, process, PointToPoint.role, PointToPoint.control,
    PointToPoint.listener, localStep] using piece

theorem advance_node {uid : Fin n → Nat} {s t : Config n} {i : Fin n}
    (step : (network uid).step s (.internal i ()) t) :
    (node s i).stopped = false ∧ ready (node s i) ∧ node t i = nextPhase (uid i) (node s i) := by
  have piece := node_step step i
  simpa [Participates, process, PointToPoint.role, PointToPoint.control, localStep] using piece

theorem respond_node {uid : Fin n → Nat} {s t : Config n} {i : Fin n}
    (step : (network uid).step s (.respond i ()) t) :
    (node s i).stopped = false ∧ (node s i).search.elected = true ∧
      (node s i).reported = false ∧ node t i = {node s i with reported := true} := by
  have piece := node_step step i
  simpa [Participates, process, PointToPoint.role, PointToPoint.control, localStep] using piece

theorem stop_node {uid : Fin n → Nat} {s t : Config n} {i : Fin n}
    (step : (network uid).step s (.stop i) t) :
    node t i = {node s i with stopped := true} := by
  have piece := node_step step i
  simpa [Participates, process, PointToPoint.role, PointToPoint.control,
    PointToPoint.listener, localStep] using piece

def affectedNode : Act n → Fin n
  | .send e _ => e.1
  | .receive e _ => topology.target e
  | .respond i _ | .stop i | .internal i _ | .invoke i _ => i

theorem other_node {uid : Fin n → Nat} {s t : Config n} {a : Act n} {i : Fin n}
    (step : (network uid).step s a t) (other : i ≠ affectedNode a) :
    node t i = node s i := by
  have piece := node_step step i
  cases a <;>
    simp_all [affectedNode, Participates, process, PointToPoint.role,
      PointToPoint.control, PointToPoint.listener, topology, Ne.symm]

theorem send_queue {uid : Fin n → Nat} {s t : Config n} {e : Edge n} {p : Packet}
    (step : (network uid).step s (.send e p) t) :
    queue t e = queue s e ++ [p] := by
  have piece := step.2 (.inr e)
  simpa [Participates, PointToPoint.family, PointToPoint.port, LabeledFIFO.channel,
    SerialFIFO.single, SerialFIFO.channel] using piece

theorem receive_queue {uid : Fin n → Nat} {s t : Config n} {e : Edge n} {p : Packet}
    (step : (network uid).step s (.receive e p) t) :
    queue s e = p :: queue t e := by
  have piece := step.2 (.inr e)
  simpa [Participates, PointToPoint.family, PointToPoint.port, LabeledFIFO.channel,
    SerialFIFO.single, SerialFIFO.channel] using piece

def messagesOn (e : Edge n) : Act n → Bool
  | .send d _ | .receive d _ => decide (d = e)
  | _ => false

theorem other_queue {uid : Fin n → Nat} {s t : Config n} {a : Act n} {e : Edge n}
    (step : (network uid).step s a t) (other : messagesOn e a = false) :
    queue t e = queue s e := by
  have piece := step.2 (.inr e)
  cases a <;> simp_all [messagesOn, Participates, PointToPoint.family, PointToPoint.port,
    LabeledFIFO.channel, queue] <;> rfl

end DistributedAlgorithms.AsyncHS

import DistributedAlgorithms.IOA.LabeledFIFO
import DistributedAlgorithms.IOA.Hide

/-! A directed asynchronous network of endpoint automata and FIFO links. -/
namespace DistributedAlgorithms.IOA.PointToPoint

open SerialFIFO

/-- A link has one source and one destination. Parallel edges are distinct. -/
structure Topology (Node Edge : Type) where
  source : Edge → Node
  target : Edge → Node

inductive Action (Node Edge M Input Output Local : Type) where
  | invoke (atNode : Node) (x : Input)
  | respond (atNode : Node) (y : Output)
  | stop (atNode : Node)
  | internal (atNode : Node) (detail : Local)
  | send (edge : Edge) (msg : M)
  | receive (edge : Edge) (msg : M)

variable {Node Edge M Input Output Local : Type}
local notation "Act" => Action Node Edge M Input Output Local
abbrev Component (Node Edge : Type) := Node ⊕ Edge

/-- One controlling component, if any. Internal actions remain private. -/
def control (G : Topology Node Edge) : Act → Option (Component Node Edge × Role)
  | .invoke .. | .stop .. => none
  | .respond i _ => some (.inl i, .output)
  | .internal i _ => some (.inl i, .internal)
  | .send e _ => some (.inl (G.source e), .output)
  | .receive e _ => some (.inr e, .output)

/-- An input belongs to one endpoint or link. Stopping is an external input. -/
def listener (G : Topology Node Edge) : Act → Option (Component Node Edge)
  | .invoke i _ | .stop i => some (.inl i)
  | .respond .. | .internal .. => none
  | .send e _ => some (.inr e)
  | .receive e _ => some (.inl (G.target e))

variable [DecidableEq Node] [DecidableEq Edge]

def role (G : Topology Node Edge) (c : Component Node Edge) (a : Act) : Role :=
  if control G a = some (c, .output) then .output
  else if control G a = some (c, .internal) then .internal
  else if listener G a = some c then .input else .absent

structure Endpoints (G : Topology Node Edge) (State : Node → Type)
    (M Input Output Local : Type) where
  process : (i : Node) → Automaton (State i) (Action Node Edge M Input Output Local)
  interface : ∀ i a, (process i).role a = role G (.inl i) a

def port (e : Edge) : Act → Option (Port × M)
  | .send d m => if d = e then some (.send, m) else none
  | .receive d m => if d = e then some (.receive, m) else none
  | _ => none

/-- A link uses the same FIFO queue as a standalone channel. -/
abbrev fifo (e : Edge) : Automaton (List M) Act := LabeledFIFO.channel (port e)

def LocalState (State : Node → Type) (M : Type) : Component Node Edge → Type
  | .inl i => State i
  | .inr _ => List M

variable {State : Node → Type} {G : Topology Node Edge}

def family (P : Endpoints G State M Input Output Local)
    (c : Component Node Edge) : Automaton (LocalState State M c) Act :=
  match c with
  | .inl i => P.process i
  | .inr e => fifo e

theorem family_role (P : Endpoints G State M Input Output Local) (c : Component Node Edge)
    (a : Act) : (family P c).role a = role G c a := by
  cases c with
  | inl i => exact P.interface i a
  | inr e =>
    cases a <;> simp [family, fifo, LabeledFIFO.channel, port, role, control, listener]
    all_goals split <;> simp_all

private theorem output_iff (c : Component Node Edge) (a : Act) :
    role G c a = .output ↔ control G a = some (c, .output) := by
  unfold role
  split <;> grind

private theorem internal_iff (c : Component Node Edge) (a : Act) :
    role G c a = .internal ↔ control G a = some (c, .internal) := by
  unfold role
  split <;> grind

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem internal_unheard {c : Component Node Edge} {a : Act}
    (h : control G a = some (c, .internal)) : listener G a = none := by
  cases a <;> simp_all [control, listener]

private theorem other_absent {c d : Component Node Edge} {a : Act} (ne : c ≠ d)
    (h : role G c a = .internal) : role G d a = .absent := by
  have owned := (internal_iff c a).1 h
  simp [role, owned, internal_unheard owned, ne]

/-- Every label has at most one controller and one listener, even when the
underlying graph is infinite. Thus each label has finite participation. -/
theorem compatible (P : Endpoints G State M Input Output Local) : FamilyCompatible (family P) where
  pairwise c d ne a := by
    rw [family_role, family_role]
    refine ⟨?_, other_absent ne, other_absent (Ne.symm ne)⟩
    intro hc hd
    rw [output_iff] at hc hd
    exact ne (congrArg Prod.fst (Option.some.inj (hc.symm.trans hd)))
  finite_participation a := by
    refine ⟨((control G a).map Prod.fst).toList ++ (listener G a).toList, ?_⟩
    intro c
    rw [family_role]
    cases owned : control G a with
    | none => simp [role, owned]
    | some pair =>
      rcases pair with ⟨owner, kind⟩
      have hk : kind = .output ∨ kind = .internal := by
        cases a <;> simp_all [control]
      rcases hk with rfl | rfl <;> simp [role, owned] <;> grind

noncomputable def network (P : Endpoints G State M Input Output Local) :=
  familyProduct (family P) (compatible P)

/-- Link traffic is hidden from the endpoint service trace. Stop inputs stay visible. -/
def communication : Act → Bool
  | .send .. | .receive .. => true
  | _ => false

noncomputable def service (P : Endpoints G State M Input Output Local) :=
  hide (network P) communication

/-- Hiding changes observability, while the original execution remains available
for communication accounting. -/
theorem service_observable (P : Endpoints G State M Input Output Local)
    (r : Path ((c : Component Node Edge) → LocalState State M c) Act) :
    r.observable (service P) =
      (r.observable (network P)).filter (fun a => !communication a) := by
  unfold Path.observable Word.filter
  rw [Word.filterMap_filterMap]
  congr 1
  funext a
  cases hr : (network P).role a <;> cases hh : communication a <;>
    simp [service, hide, external, hr, hh, Option.guard]

/-- Count transmissions in a global event prefix, retaining multiplicity. -/
def sendCount {W : Type} (r : Path W Act) (n : Nat) : Nat :=
  r.events.count (fun event => match event.1 with
    | .send _ _ => some ()
    | _ => none) n

/-- Stop inputs stay visible when the communication labels are hidden. -/
theorem stop_visible (P : Endpoints G State M Input Output Local) (i : Node) :
    external (service P) (.stop i) = true := by
  have shape (c : Component Node Edge) :
      (family P c).role (.stop i) = if c = .inl i then .input else .absent := by
    rw [family_role]
    unfold role
    simp [control, listener, eq_comm]
  have actual : (network P).role (.stop i) = .input := by
    classical
    change familyRole (family P) (.stop i) = .input
    unfold familyRole
    have noOutput : ¬ ∃ c, (family P c).role (.stop i) = .output := by
      rintro ⟨c, eq⟩
      rw [shape] at eq
      split at eq <;> cases eq
    have noInternal : ¬ ∃ c, (family P c).role (.stop i) = .internal := by
      rintro ⟨c, eq⟩
      rw [shape] at eq
      split at eq <;> cases eq
    have input : ∃ c, (family P c).role (.stop i) = .input := ⟨.inl i, by simp [shape]⟩
    simp [noOutput, noInternal, input]
  simp [service, external, hide, actual, communication]

omit [DecidableEq Node] [DecidableEq Edge] in
theorem sendCount_at_send {W : Type} {r : Path W Act} {n : Nat} {e : Edge} {m : M} {t : W}
    (event : r.events.get? n = some (.send e m, t)) :
    sendCount r (n + 1) = sendCount r n + 1 := by
  unfold sendCount
  simp [Word.count_succ, event]

section Delivery

variable [Countable Node] [Countable Edge] [Nonempty M]
variable (P : Endpoints G State M Input Output Local)
variable (processTasks : ∀ i, TaskPartition (P.process i))

omit [DecidableEq Node] [Countable Node] [Countable Edge] [Nonempty M] in
private theorem port_receive (e : Edge) (m : M) :
    port e (Action.receive (Node := Node) (Input := Input) (Output := Output)
      (Local := Local) e m) = some (.receive, m) := by
  simp [port]

/-- The product scheduler owns endpoint tasks and one delivery task per link. -/
def localTasks (c : Component Node Edge) : TaskPartition (family P c) :=
  match c with
  | .inl i => processTasks i
  | .inr e => LabeledFIFO.deliveryTask (port e) (.receive e) (port_receive e)

abbrev tasks : TaskPartition (network P) :=
  familyTaskPartition (compatible P) (localTasks P processTasks)

abbrev NetworkState (ProcState : Node → Type) (Link Payload : Type) :=
  (c : Component Node Link) → LocalState ProcState Payload c

local notation "Config" => NetworkState State Edge M

/-- Retain exactly the send and delivery events on this edge. -/
noncomputable def linkPath (r : Path Config Act) (e : Edge) : Path (List M) Act :=
  r.project (fifo e) (fun s => s (.inr e))

/-- Fairness of the actual network path projects to fairness of this link. -/
theorem link_fair (r : Path Config Act) (e : Edge) (run : r.IsFairExecution (tasks P processTasks)) :
    (linkPath r e).IsFairExecution
      (LabeledFIFO.deliveryTask (port e) (.receive e) (port_receive e)) :=
  family_fair_execution_projection (compatible P) (localTasks P processTasks) r run (.inr e)

omit [DecidableEq Node] [Countable Node] [Countable Edge] [Nonempty M] in
private theorem link_send_present (e : Edge) (m : M) : signature (fifo e : Automaton (List M) Act)
    (.send e m) = true := by
  simp [signature, fifo, LabeledFIFO.channel, port]

omit [DecidableEq Node] [Countable Node] [Countable Edge] [Nonempty M] in
private theorem link_receive_present (e : Edge) (m : M) : signature (fifo e : Automaton (List M) Act)
    (.receive e m) = true := by
  simp [signature, fifo, LabeledFIFO.channel, port]

omit [DecidableEq Node] [Countable Node] [Countable Edge] [Nonempty M] in
private theorem port_receiving (e : Edge) {a : Act} {m : M}
    (h : port e a = some (.receive, m)) : a = .receive e m := by
  cases a <;> simp_all [port]

omit [DecidableEq Node] [Countable Node] [Countable Edge] [Nonempty M] in
private theorem port_sending (e : Edge) {a : Act} {m : M}
    (h : port e a = some (.send, m)) : a = .send e m := by
  cases a <;> simp_all [port]

/-- Ordinals on the link ignore the interleaving of other processes and links. -/
noncomputable def linkSent (r : Path Config Act) (e : Edge) (n : Nat) : List M :=
  ReliableFIFO.sent (LabeledFIFO.portPath (port e) (linkPath r e)) (r.localCount (fifo e) n)

noncomputable def linkReceived (r : Path Config Act) (e : Edge) (n : Nat) : List M :=
  ReliableFIFO.received (LabeledFIFO.portPath (port e) (linkPath r e)) (r.localCount (fifo e) n)

omit [Countable Node] [Countable Edge] in
/-- Queue balance holds at the original global boundary, without fairness. -/
theorem link_queue_balance (r : Path Config Act) (e : Edge) (run : r.IsExecution (network P)) (n : Nat) :
    linkReceived r e n ++ (show List M from r.stateAt n (.inr e)) = linkSent r e n := by
  have exec : (linkPath r e).IsExecution (fifo e) :=
    family_execution_projection (compatible P) r run (.inr e)
  have globalStep {s a t} (h : (network P).step s a t) :
      Participates (fifo e) (s (.inr e)) a (t (.inr e)) := h.2 (.inr e)
  have state : (linkPath r e).stateAt (r.localCount (fifo e) n) = r.stateAt n (.inr e) :=
    Path.project_stateAt (coord := fun s : Config => s (.inr e)) run.2 globalStep n
  have proved := ReliableFIFO.queue_balance (LabeledFIFO.portPath_execution exec)
    (r.localCount (fifo e) n)
  rw [LabeledFIFO.portPath_stateAt, state] at proved
  exact proved

/-- The receive that fairness supplies is an actual later global event.
Payload and ordinal agree, even when unrelated network traffic interleaves. -/
theorem network_send_eventually_received (r : Path Config Act) (e : Edge) (run : r.IsFairExecution (tasks P processTasks))
    {n : Nat} {m : M} {s} (event : r.events.get? n = some (.send e m, s)) :
    ∃ k > n, ∃ t, r.events.get? k = some (.receive e m, t) ∧
      (linkReceived r e k).length = (linkSent r e n).length := by
  have projected : (linkPath r e).events.get? (r.localCount (fifo e) n) =
      some (.send e m, s (.inr e)) :=
    (r.project_event_iff (fifo e) (fun s => s (.inr e)) _ _ _).2
    ⟨n, s, event, link_send_present e m, rfl, rfl⟩
  obtain ⟨j, hj, a, q, he, decode, rank⟩ :=
    LabeledFIFO.send_eventually_received (link_fair P processTasks r e run)
      projected (show port e (.send e m : Act) = some (.send, m) by simp [port])
  have action := port_receiving e decode
  subst a
  obtain ⟨k, t, hit, _, index, _⟩ := (r.project_event_iff (fifo e) (fun s => s (.inr e)) ..).1 he
  have after : n < k := by
    by_contra! before
    have mono : r.localCount (fifo e) k ≤ r.localCount (fifo e) n := Word.rank_mono _ before
    omega
  exact ⟨k, after, t, hit, by simpa [linkReceived, linkSent, index] using rank⟩

omit [Countable Node] [Countable Edge] in
/-- Safety gives an actual earlier send on the same directed edge. -/
theorem network_receive_has_earlier_send (r : Path Config Act) (e : Edge) (run : r.IsExecution (network P))
    {n : Nat} {m : M} {s} (event : r.events.get? n = some (.receive e m, s)) :
    ∃ k < n, ∃ t, r.events.get? k = some (.send e m, t) ∧
      (linkSent r e k).length = (linkReceived r e n).length := by
  have exec : (linkPath r e).IsExecution (fifo e) :=
    family_execution_projection (compatible P) r run (.inr e)
  have projected : (linkPath r e).events.get? (r.localCount (fifo e) n) =
      some (.receive e m, s (.inr e)) :=
    (r.project_event_iff (fifo e) (fun s => s (.inr e)) _ _ _).2
    ⟨n, s, event, link_receive_present e m, rfl, rfl⟩
  obtain ⟨j, hj, a, q, he, decode, rank⟩ :=
    LabeledFIFO.receive_has_earlier_send exec projected (port_receive e m)
  have action := port_sending e decode
  subst a
  obtain ⟨k, t, hit, _, index, _⟩ := (r.project_event_iff (fifo e) (fun s => s (.inr e)) ..).1 he
  have before : k < n := by
    by_contra! after
    have mono : r.localCount (fifo e) n ≤ r.localCount (fifo e) k := Word.rank_mono _ after
    omega
  exact ⟨k, before, t, hit, by simpa [linkReceived, linkSent, index] using rank⟩

end Delivery

end DistributedAlgorithms.IOA.PointToPoint

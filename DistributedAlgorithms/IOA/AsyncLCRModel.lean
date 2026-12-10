import DistributedAlgorithms.Ring
import DistributedAlgorithms.LCR
import DistributedAlgorithms.IOA.PointToPoint

/-! Asynchronous LCR, built from local endpoint automata and Chapter 14 FIFO links. -/

namespace DistributedAlgorithms.AsyncLCR

open Ring IOA
open IOA.PointToPoint (Topology Endpoints Component)

variable {n : Nat} [NeZero n]

inductive Status where
  | searching | chosen | reported | stopped
  deriving DecidableEq

structure Local where
  pending : List Nat
  status : Status

abbrev Act (n : Nat) := PointToPoint.Action (Fin n) (Fin n) Nat Empty Unit Empty
abbrev Config (n : Nat) := PointToPoint.NetworkState (fun _ : Fin n => Local) (Fin n) Nat

def topology : Topology (Fin n) (Fin n) :=
  ⟨id, fun i => advance i 1⟩

/-- A larger ID joins the outbound queue. A returning own ID selects a
searching node. The reported state is a one-shot announcement latch. -/
def incoming (own v : Nat) (s : Local) : Local :=
  if s.status = .stopped then s
  else if own < v then {s with pending := s.pending ++ [v]}
  else if own = v ∧ s.status = .searching then {s with status := .chosen}
  else s

/-- Each transition tests only the local state and the current action. -/
def localStep (uid : Fin n → Nat) (i : Fin n) (s : Local) : Act n → Local → Prop
  | .send e v, t => e = i ∧ s.status ≠ .stopped ∧
      s.pending = v :: t.pending ∧ t.status = s.status
  | .receive e v, t => advance e 1 = i ∧ t = incoming (uid i) v s
  | .respond j _, t => j = i ∧ s.status = .chosen ∧ t = {s with status := .reported}
  | .stop j, t => j = i ∧ t = {s with status := .stopped}
  | .invoke _ x, _ => nomatch x
  | .internal _ x, _ => nomatch x

def process (uid : Fin n → Nat) (i : Fin n) : Automaton Local (Act n) where
  role := PointToPoint.role topology (.inl i)
  initial s := s = ⟨[uid i], .searching⟩
  step := localStep uid i
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond j _ | stop j =>
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | send e v =>
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, topology]
    | receive e v =>
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, topology]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond j _ =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at role
      split at role <;> contradiction
    | stop j =>
      have eq : j = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      exact ⟨_, eq, rfl⟩
    | send e v =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, topology] at role
      split at role <;> contradiction
    | receive e v =>
      have eq : advance e 1 = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener, topology] using role
      exact ⟨_, eq, rfl⟩

def endpoints (uid : Fin n → Nat) : Endpoints (topology (n := n)) (fun _ => Local) Nat Empty Unit Empty :=
  ⟨process uid, fun _ _ => rfl⟩

noncomputable abbrev network (uid : Fin n → Nat) : Automaton (Config n) (Act n) :=
  PointToPoint.network (endpoints uid)

def processTasks (uid : Fin n → Nat) (i : Fin n) : TaskPartition (process uid i) where
  Task := Bool
  member c a := match a with
    | .send e _ => e = i ∧ c = false
    | .respond j _ => j = i ∧ c = true
    | _ => False
  nonempty
    | false => ⟨.send i (uid i), rfl, rfl⟩
    | true => ⟨.respond i (), rfl, rfl⟩
  covers a := by
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | send | respond =>
      simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener, topology]
      split <;> simp_all
    | receive | stop =>
      simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener, topology]
      split <;> simp_all
  disjoint := by
    intro c d a hc hd
    cases a <;> simp_all

abbrev tasks (uid : Fin n → Nat) : TaskPartition (network uid) :=
  PointToPoint.tasks (endpoints uid) (processTasks uid)

abbrev node (s : Config n) (i : Fin n) : Local := s (.inl i)
abbrev queue (s : Config n) (i : Fin n) : List Nat := s (.inr i)

theorem node_step {uid : Fin n → Nat} {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (i : Fin n) :
    Participates (process uid i) (node s i) a (node t i) := step.2 (.inl i)

theorem queue_step {uid : Fin n → Nat} {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (e : Fin n) :
    Participates (PointToPoint.fifo e : Automaton (List Nat) (Act n))
      (queue s e) a (queue t e) := step.2 (.inr e)

/-- A process send changes only its outgoing buffer. -/
theorem send_node {uid : Fin n → Nat} {s t : Config n} {i : Fin n} {v : Nat}
    (step : (network uid).step s (.send i v) t) :
    (node s i).status ≠ .stopped ∧ (node s i).pending = v :: (node t i).pending ∧
      (node t i).status = (node s i).status := by
  have piece := node_step step i
  simpa [Participates, process, PointToPoint.role, PointToPoint.control, topology, localStep] using piece

theorem receive_node {uid : Fin n → Nat} {s t : Config n} {e : Fin n} {v : Nat}
    (step : (network uid).step s (.receive e v) t) :
    node t (advance e 1) = incoming (uid (advance e 1)) v (node s (advance e 1)) := by
  have piece := node_step step (advance e 1)
  simpa [Participates, process, PointToPoint.role, PointToPoint.control,
    PointToPoint.listener, topology, localStep] using piece

theorem respond_node {uid : Fin n → Nat} {s t : Config n} {i : Fin n}
    (step : (network uid).step s (.respond i ()) t) :
    (node s i).status = .chosen ∧ node t i = {node s i with status := .reported} := by
  have piece := node_step step i
  simpa [Participates, process, PointToPoint.role, PointToPoint.control, localStep] using piece

theorem stop_node {uid : Fin n → Nat} {s t : Config n} {i : Fin n}
    (step : (network uid).step s (.stop i) t) :
    node t i = {node s i with status := .stopped} := by
  have piece := node_step step i
  simpa [Participates, process, PointToPoint.role, PointToPoint.control,
    PointToPoint.listener, localStep] using piece

def affectedNode : Act n → Fin n
  | .send i _ | .respond i _ | .stop i | .invoke i _ | .internal i _ => i
  | .receive e _ => advance e 1

theorem other_node {uid : Fin n → Nat} {s t : Config n} {a : Act n} {i : Fin n}
    (step : (network uid).step s a t) (other : i ≠ affectedNode a) : node t i = node s i := by
  have piece := node_step step i
  cases a <;>
    simp_all [affectedNode, Participates, process, PointToPoint.role,
      PointToPoint.control, PointToPoint.listener, topology, Ne.symm]

theorem send_queue {uid : Fin n → Nat} {s t : Config n} {e : Fin n} {v : Nat}
    (step : (network uid).step s (.send e v) t) :
    queue t e = queue s e ++ [v] := by
  have piece := queue_step step e
  simpa [Participates, PointToPoint.port, LabeledFIFO.channel, SerialFIFO.single, SerialFIFO.channel]
    using piece

theorem receive_queue {uid : Fin n → Nat} {s t : Config n} {e : Fin n} {v : Nat}
    (step : (network uid).step s (.receive e v) t) :
    queue s e = v :: queue t e := by
  have piece := queue_step step e
  simpa [Participates, PointToPoint.port, LabeledFIFO.channel, SerialFIFO.single, SerialFIFO.channel]
    using piece

def messagesOn (e : Fin n) : Act n → Bool
  | .send d _ | .receive d _ => decide (d = e)
  | _ => false

theorem other_queue {uid : Fin n → Nat} {s t : Config n} {a : Act n} {e : Fin n}
    (step : (network uid).step s a t) (other : messagesOn e a = false) :
    queue t e = queue s e := by
  have piece := queue_step step e
  cases a <;> simp_all [messagesOn, Participates, PointToPoint.port, LabeledFIFO.channel]

/-- These are all possible changes of an endpoint's announcement status. -/
theorem status_step {uid : Fin n → Nat} {s t : Config n} {a : Act n} (i : Fin n)
    (step : (network uid).step s a t) :
    (node t i).status = (node s i).status ∨
      (a = .stop i ∧ (node t i).status = .stopped) ∨
      (a = .respond i () ∧ (node s i).status = .chosen ∧ (node t i).status = .reported) ∨
      ((node s i).status = .searching ∧ (node t i).status = .chosen) := by
  by_cases other : i ≠ affectedNode a
  · exact Or.inl (congrArg Local.status (other_node step other))
  · have eq : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | send e v => exact Or.inl (send_node step).2.2
    | stop i => exact Or.inr (Or.inl ⟨rfl, congrArg Local.status (stop_node step)⟩)
    | respond i u =>
      cases u
      exact Or.inr (Or.inr (Or.inl ⟨rfl, (respond_node step).1,
        congrArg Local.status (respond_node step).2⟩))
    | receive e v =>
      simp only [affectedNode]
      rw [receive_node step]
      unfold incoming
      split
      · exact Or.inl rfl
      split
      · exact Or.inl rfl
      split
      next selected => exact Or.inr (Or.inr (Or.inr ⟨selected.2, rfl⟩))
      · exact Or.inl rfl

/-- Only a local send can remove elements of the pending queue. -/
theorem pending_prefix {uid : Fin n → Nat} {s t : Config n} {a : Act n} (i : Fin n)
    (step : (network uid).step s a t) (noSend : ∀ v, a ≠ .send i v) :
    (node s i).pending <+: (node t i).pending := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node step other]
    exact ⟨[], by simp⟩
  · have eq : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | send e v => exact (noSend v rfl).elim
    | stop i =>
      change (node s i).pending <+: (node t i).pending
      rw [stop_node step]
      exact ⟨[], by simp⟩
    | respond i u =>
      cases u
      change (node s i).pending <+: (node t i).pending
      rw [(respond_node step).2]
      exact ⟨[], by simp⟩
    | receive e v =>
      change (node s (advance e 1)).pending <+: (node t (advance e 1)).pending
      rw [receive_node step]
      unfold incoming
      split
      · exact ⟨[], by simp⟩
      split
      · exact ⟨[v], rfl⟩
      split <;> exact ⟨[], by simp⟩

end DistributedAlgorithms.AsyncLCR

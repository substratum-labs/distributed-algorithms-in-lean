import DistributedAlgorithms.Ring
import DistributedAlgorithms.IOA.PointToPoint

/-! The Lynch lecture variant of asynchronous unidirectional Peterson election. -/
namespace DistributedAlgorithms.AsyncPeterson

open IOA
open PointToPoint (Topology Endpoints)

inductive Stage where
  | first (candidate : Nat)
  | second (candidate firstReceived : Nat)
  | compare (candidate firstReceived secondReceived : Nat)
  | relay
  deriving DecidableEq

inductive Status where
  | searching | chosen | reported
  deriving DecidableEq

inductive Control where
  | first | second | advance | retire | relay
  deriving DecidableEq

structure Local where
  stage : Stage
  status : Status
  outgoing : List Nat
  incoming : List Nat
  stopped : Bool

def initial (own : Nat) : Local :=
  ⟨.first own, .searching, [own], [], false⟩

/-- The active receiver forwards its first arrival and uses the second
arrival for comparison. A relay forwards every arrival in FIFO order. -/
def perform (s : Local) : Control → Option Local
  | .first =>
    match s.stage, s.incoming with
    | .first candidate, firstSeen :: tail =>
      let status := if firstSeen = candidate ∧ s.status = .searching then .chosen else s.status
      some {s with
        stage := .second candidate firstSeen
        status := status
        incoming := tail
        outgoing := s.outgoing ++ [firstSeen]}
    | _, _ => none
  | .second =>
    match s.stage, s.incoming with
    | .second candidate firstSeen, secondSeen :: tail =>
      some {s with stage := .compare candidate firstSeen secondSeen, incoming := tail}
    | _, _ => none
  | .advance =>
    match s.stage with
    | .compare candidate firstSeen secondSeen =>
      if max candidate secondSeen < firstSeen then
        some {s with stage := .first firstSeen, outgoing := s.outgoing ++ [firstSeen]}
      else none
    | _ => none
  | .retire =>
    match s.stage with
    | .compare candidate firstSeen secondSeen =>
      if firstSeen ≤ max candidate secondSeen then some {s with stage := .relay} else none
    | _ => none
  | .relay =>
    match s.stage, s.incoming with
    | .relay, head :: tail =>
      some {s with incoming := tail, outgoing := s.outgoing ++ [head]}
    | _, _ => none

variable {n : Nat} [NeZero n]

abbrev Act (n : Nat) := PointToPoint.Action (Fin n) (Fin n) Nat Empty Unit Control
abbrev Config (n : Nat) := PointToPoint.NetworkState (fun _ : Fin n => Local) (Fin n) Nat

def topology : Topology (Fin n) (Fin n) :=
  ⟨id, fun i => Ring.advance i 1⟩

def localStep (i : Fin n) (s : Local) : Act n → Local → Prop
  | .send e p, t => e = i ∧ s.stopped = false ∧
      ∃ tail, s.outgoing = p :: tail ∧ t = {s with outgoing := tail}
  | .receive e p, t => Ring.advance e 1 = i ∧
      t = if s.stopped then s else {s with incoming := s.incoming ++ [p]}
  | .internal j action, t => j = i ∧ s.stopped = false ∧ perform s action = some t
  | .respond j _, t => j = i ∧ s.stopped = false ∧ s.status = .chosen ∧
      t = {s with status := .reported}
  | .stop j, t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x, _ => nomatch x

def process (uid : Fin n → Nat) (i : Fin n) : Automaton Local (Act n) where
  role := PointToPoint.role topology (.inl i)
  initial s := s = initial (uid i)
  step := localStep i
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | send e p =>
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, topology]
    | receive e p =>
      obtain ⟨dest, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, topology, dest]
    | respond j _ | stop j | internal j _ =>
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x => exact x.elim
    | send | respond | internal =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, topology] at role
      split at role <;> contradiction
    | stop j =>
      have same : j = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      exact ⟨_, same, rfl⟩
    | receive e p =>
      have same : Ring.advance e 1 = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener, topology] using role
      exact ⟨_, same, rfl⟩

def endpoints (uid : Fin n → Nat) :
    Endpoints (topology (n := n)) (fun _ => Local) Nat Empty Unit Control :=
  ⟨process uid, fun _ _ => rfl⟩

noncomputable abbrev network (uid : Fin n → Nat) : Automaton (Config n) (Act n) :=
  PointToPoint.network (endpoints uid)

def processTasks (uid : Fin n → Nat) (i : Fin n) : TaskPartition (process uid i) where
  Task := Fin 3
  member c a := match a with
    | .send e _ => e = i ∧ c = 0
    | .internal j _ => j = i ∧ c = 1
    | .respond j _ => j = i ∧ c = 2
    | _ => False
  nonempty c := by
    have cases : c = 0 ∨ c = 1 ∨ c = 2 := by
      have bound := c.isLt
      rcases Nat.lt_or_ge c.val 1 with zero | nonzero
      · exact Or.inl (Fin.ext (by omega))
      · rcases Nat.lt_or_ge c.val 2 with one | two
        · exact Or.inr (Or.inl (Fin.ext (by omega)))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    rcases cases with rfl | rfl | rfl
    · exact ⟨.send i (uid i), rfl, rfl⟩
    · exact ⟨.internal i .first, rfl, rfl⟩
    · exact ⟨.respond i (), rfl, rfl⟩
  covers a := by
    cases a
    case' invoke j x => exact x.elim
    all_goals
      simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener, topology]
      split <;> simp_all
  disjoint := by
    intro c d a hc hd
    cases a <;> simp_all

abbrev tasks (uid : Fin n → Nat) : TaskPartition (network uid) :=
  PointToPoint.tasks (endpoints uid) (processTasks uid)

/-- Adoption chooses exactly the middle of the three compared candidates. -/
theorem advance_adopts {s t : Local} {own middle other : Nat}
    (stage : s.stage = .compare own middle other) (actual : perform s .advance = some t) :
    max own other < middle ∧ t.stage = .first middle ∧ t.outgoing = s.outgoing ++ [middle] := by
  simp only [perform,stage] at actual
  split at actual
  · cases actual
    exact ⟨by assumption,rfl,rfl⟩
  · contradiction

/-- In the compare stage the strict test chooses between advancing and relaying. -/
theorem compare_progress {s : Local} {own middle other : Nat}
    (stage : s.stage = .compare own middle other) :
    (∃ t, perform s .advance = some t) ∨ (∃ t, perform s .retire = some t) := by
  by_cases larger : max own other < middle
  · left
    simp [perform,stage,larger]
  · right
    simp [perform,stage,Nat.le_of_not_gt larger]

/-- Only an active first read can enter the chosen state, and it does
so exactly at a match with the current candidate. -/
theorem control_status {s t : Local} {c : Control} (action : perform s c = some t) :
    t.status = s.status ∨
      ∃ value tail, c = .first ∧ s.stage = .first value ∧ s.incoming = value :: tail ∧
        s.status = .searching ∧ t.status = .chosen := by
  cases c with
  | first =>
    cases atStage : s.stage <;> cases inbox : s.incoming <;> simp [perform,atStage,inbox] at action
    rename_i own head tail
    by_cases matchOwn : head = own ∧ s.status = .searching
    · obtain ⟨rfl,searching⟩ := matchOwn
      subst t
      exact Or.inr ⟨head,tail,rfl,rfl,rfl,searching,by simp [searching]⟩
    · subst t
      exact Or.inl (by simp [matchOwn])
  | second =>
    cases atStage : s.stage <;> cases inbox : s.incoming <;> simp [perform,atStage,inbox] at action
    subst t
    exact Or.inl rfl
  | advance =>
    cases atStage : s.stage <;> simp [perform,atStage] at action
    obtain ⟨_,rfl⟩ := action
    exact Or.inl rfl
  | retire =>
    cases atStage : s.stage <;> simp [perform,atStage] at action
    obtain ⟨_,rfl⟩ := action
    exact Or.inl rfl
  | relay =>
    cases atStage : s.stage <;> cases inbox : s.incoming <;> simp [perform,atStage,inbox] at action
    subst t
    exact Or.inl rfl

/-- No local internal action restores the active mode of a relay. -/
theorem relay_stays_relay {s t : Local} {c : Control} (retired : s.stage = .relay)
    (action : perform s c = some t) : t.stage = .relay := by
  cases c <;> simp [perform,retired] at action
  cases seen : s.incoming <;> simp [seen] at action
  subst t
  rfl


abbrev node (s : Config n) (i : Fin n) : Local := s (.inl i)
abbrev queue (s : Config n) (i : Fin n) : List Nat := s (.inr i)

variable {uid : Fin n → Nat}

theorem initial_node {s : Config n} (start : (network uid).initial s) (i : Fin n) :
    node s i = initial (uid i) := start (.inl i)

theorem initial_queue {s : Config n} (start : (network uid).initial s) (i : Fin n) :
    queue s i = [] := start (.inr i)

private theorem node_step {s t : Config n} {a : Act n}
    (move : (network uid).step s a t) (i : Fin n) :
    Participates (process uid i) (node s i) a (node t i) := move.2 (.inl i)

theorem send_node {s t : Config n} {i : Fin n} {v : Nat}
    (move : (network uid).step s (.send i v) t) :
    (node s i).stopped = false ∧ ∃ tail, (node s i).outgoing = v :: tail ∧
      node t i = {node s i with outgoing := tail} := by
  have localMove := node_step move i
  simpa [Participates,process,PointToPoint.role,PointToPoint.control,topology,localStep] using localMove

theorem receive_node {s t : Config n} {e : Fin n} {v : Nat}
    (move : (network uid).step s (.receive e v) t) :
    node t (Ring.advance e 1) = if (node s (Ring.advance e 1)).stopped
      then node s (Ring.advance e 1)
      else {node s (Ring.advance e 1) with
        incoming := (node s (Ring.advance e 1)).incoming ++ [v]} := by
  have localMove := node_step move (Ring.advance e 1)
  simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
    topology,localStep] using localMove

theorem internal_node {s t : Config n} {i : Fin n} {c : Control}
    (move : (network uid).step s (.internal i c) t) :
    (node s i).stopped = false ∧ perform (node s i) c = some (node t i) := by
  have localMove := node_step move i
  simpa [Participates,process,PointToPoint.role,PointToPoint.control,localStep] using localMove

theorem respond_node {s t : Config n} {i : Fin n}
    (move : (network uid).step s (.respond i ()) t) :
    (node s i).stopped = false ∧ (node s i).status = .chosen ∧
      node t i = {node s i with status := .reported} := by
  have localMove := node_step move i
  simpa [Participates,process,PointToPoint.role,PointToPoint.control,localStep] using localMove

theorem stop_node {s t : Config n} {i : Fin n}
    (move : (network uid).step s (.stop i) t) : node t i = {node s i with stopped := true} := by
  have localMove := node_step move i
  simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
    localStep] using localMove

def affectedNode : Act n → Fin n
  | .receive e _ => Ring.advance e 1
  | .send i _ | .respond i _ | .stop i | .invoke i _ | .internal i _ => i

theorem other_node {s t : Config n} {a : Act n} {i : Fin n}
    (move : (network uid).step s a t) (other : i ≠ affectedNode a) : node t i = node s i := by
  have localMove := node_step move i
  cases a <;>
    simp_all [affectedNode,Participates,process,PointToPoint.role,PointToPoint.control,
      PointToPoint.listener,topology,Ne.symm]

theorem send_queue {s t : Config n} {e : Fin n} {v : Nat}
    (move : (network uid).step s (.send e v) t) : queue t e = queue s e ++ [v] := by
  have localMove := move.2 (.inr e)
  simpa [Participates,PointToPoint.family,PointToPoint.port,LabeledFIFO.channel,
    SerialFIFO.single,SerialFIFO.channel] using localMove

theorem receive_queue {s t : Config n} {e : Fin n} {v : Nat}
    (move : (network uid).step s (.receive e v) t) : queue s e = v :: queue t e := by
  have localMove := move.2 (.inr e)
  simpa [Participates,PointToPoint.family,PointToPoint.port,LabeledFIFO.channel,
    SerialFIFO.single,SerialFIFO.channel] using localMove

def messagesOn (e : Fin n) : Act n → Bool
  | .send d _ | .receive d _ => decide (d = e)
  | _ => false

theorem other_queue {s t : Config n} {a : Act n} {e : Fin n}
    (move : (network uid).step s a t) (other : messagesOn e a = false) : queue t e = queue s e := by
  have localMove := move.2 (.inr e)
  cases a <;> simp_all [messagesOn,Participates,PointToPoint.family,PointToPoint.port,
    LabeledFIFO.channel,queue] <;> rfl

end DistributedAlgorithms.AsyncPeterson

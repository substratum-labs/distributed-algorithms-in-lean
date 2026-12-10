import DistributedAlgorithms.IOA.AsyncGHSProtocol

namespace DistributedAlgorithms.GHS.Protocol

open IOA
open AsyncSpanningTree (Wiring)

structure Links (Node Port : Type) extends Wiring Node Port where
  incident : Node → List Port
  incident_exact : ∀ i p, p ∈ incident i ↔ source p = i
  incident_nodup : ∀ i, (incident i).Nodup
  weight : Port → Nat
  weight_reverse : ∀ p, weight (reverse p) = weight p

abbrev Action (Node Port : Type) := PointToPoint.Action Node Port Packet Unit Empty Unit
abbrev Config (Node Port : Type) :=
  PointToPoint.NetworkState (fun _ : Node => State Port) Port Packet

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

def wakeInput (i : Node) (s : State Port) : State Port :=
  if s.stopped then s else wake (G.incident i) G.weight s

/-- A local delivery can always append to the inbox. When a response generates
multiple sends, it finishes draining its pending transmissions before another
packet can be handled. Neither a transport send nor a delivery examines the
remote node's current phase. -/
def localStep (i : Node) (s : State Port) : Action Node Port → State Port → Prop
  | .invoke j (), t => j = i ∧ t = wakeInput G i s
  | .stop j, t => j = i ∧ t = {s with stopped := true}
  | .internal j (), t => j = i ∧ s.stopped = false ∧ s.phase ≠ .halted ∧
      s.inbox ≠ [] ∧ s.outbox = [] ∧ t = handle (G.incident i) G.weight s
  | .send p m, t => G.source p = i ∧ s.stopped = false ∧
      ∃ tail, s.outbox = (p,m) :: tail ∧ t = {s with outbox := tail}
  | .receive p m, t => G.target p = i ∧ t = {s with inbox := s.inbox ++ [(G.reverse p,m)]}
  | .respond _ x, _ => nomatch x

def process (i : Node) : Automaton (State Port) (Action Node Port) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = initial
  step := localStep G i
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t legal
    cases a with
    | respond _ x => exact x.elim
    | invoke j x | internal j x =>
      cases x
      obtain ⟨rfl, _⟩ := legal
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | stop j =>
      obtain ⟨rfl, _⟩ := legal
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | send p m | receive p m =>
      obtain ⟨here, _⟩ := legal
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, here]
  input_enabled := by
    intro s a role
    cases a with
    | respond _ x => exact x.elim
    | send | internal =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at role
      split at role <;> contradiction
    | invoke j x =>
      cases x
      have here : j = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      exact ⟨_, here, rfl⟩
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      exact ⟨_, here, rfl⟩
    | receive p m =>
      have here : G.target p = i := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      exact ⟨_, here, rfl⟩

def endpoints : PointToPoint.Endpoints G.toTopology (fun _ => State Port) Packet Unit Empty Unit :=
  ⟨process G, fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Port) (Action Node Port) :=
  PointToPoint.network (endpoints G)

instance : Nonempty Packet := ⟨.accept⟩

/-- The handler is scheduled independently from sends and from the FIFO links.
Spontaneous wakeup is an input: fairness need not wake every process externally. -/
def processTasks [Countable Port] (i : Node) : TaskPartition (process G i) where
  Task := Unit ⊕ {p : Port // G.source p = i}
  member c a :=
    match a with
    | .internal j () => c = .inl () ∧ j = i
    | .send p _ => ∃ port : {p : Port // G.source p = i}, c = .inr port ∧ p = port.val
    | _ => False
  nonempty
    | .inl () => ⟨.internal i (), rfl, rfl⟩
    | .inr p => ⟨.send p.val .accept, p, rfl, rfl⟩
  covers a := by
    cases a with
    | respond _ x => exact x.elim
    | invoke | stop | receive =>
      simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener]
      split <;> simp
    | internal j x =>
      cases x
      by_cases here : j = i <;>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
          PointToPoint.listener, here]
    | send p _ =>
      have localIff : LocallyControlled (process G i) (.send p .accept) ↔ G.source p = i := by
        by_cases here : G.source p = i <;>
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
            PointToPoint.listener, here]
      change (LocallyControlled (process G i) (.send p .accept)) ↔ _
      rw [localIff]
      constructor
      · intro here
        exact ⟨.inr ⟨p,here⟩, ⟨p,here⟩, rfl, rfl⟩
      · rintro ⟨_, port, _, rfl⟩
        exact port.property
  disjoint := by
    intro c d a hc hd
    cases a with
    | respond _ x => exact x.elim
    | internal j x =>
      cases x
      exact hc.1.trans hd.1.symm
    | send p m =>
      obtain ⟨first, rfl, eqFirst⟩ := hc
      obtain ⟨second, rfl, eqSecond⟩ := hd
      exact congrArg Sum.inr (Subtype.ext (eqFirst.symm.trans eqSecond))
    | invoke | stop | receive => exact hc.elim

abbrev tasks [Countable Node] [Countable Port] : TaskPartition (network G) :=
  PointToPoint.tasks (endpoints G) (processTasks G)

end DistributedAlgorithms.GHS.Protocol


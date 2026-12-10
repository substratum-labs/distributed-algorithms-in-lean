import DistributedAlgorithms.IOA.AsyncGHSBranch

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

/-- Every stored port used to route a packet locally belongs to the
process, including ports of packets available to the dispatcher. -/
private structure RoutePorts (owns : Port → Prop) (s : State Port) : Prop where
  parent : ∀ p, s.parent = some p → owns p
  best : ∀ p, s.bestHop = some p → owns p
  inbox : ∀ p m, (p,m) ∈ s.inbox → owns p
  outbox : ∀ p m, (p,m) ∈ s.outbox → owns p

private theorem RoutePorts.emit {owns : Port → Prop} {s : State Port} {p m}
    (old : RoutePorts owns s) (port : owns p) : RoutePorts owns (emit s p m) := by
  refine ⟨old.parent,old.best,old.inbox,?_⟩
  intro q msg queued
  change (q,msg) ∈ s.outbox ++ [(p,m)] at queued
  rcases List.mem_append.mp queued with prior | added
  · exact old.outbox q msg prior
  · have eq := Prod.mk.inj (List.mem_singleton.mp added)
    exact eq.1 ▸ port

private theorem RoutePorts.defer {owns : Port → Prop} {s : State Port} {p m}
    (old : RoutePorts owns s) (port : owns p) : RoutePorts owns (defer s p m) := by
  refine ⟨old.parent,old.best,?_,old.outbox⟩
  intro q msg queued
  change (q,msg) ∈ s.inbox ++ [(p,m)] at queued
  rcases List.mem_append.mp queued with prior | added
  · exact old.inbox q msg prior
  · have eq := Prod.mk.inj (List.mem_singleton.mp added)
    exact eq.1 ▸ port

private theorem RoutePorts.select [DecidableEq Port]
    {owns : Port → Prop} {s : State Port} (old : RoutePorts owns s) (p : Port) :
    RoutePorts owns (select s p) :=
  ⟨old.parent,old.best,old.inbox,old.outbox⟩

private theorem RoutePorts.rejectBasic [DecidableEq Port]
    {owns : Port → Prop} {s : State Port} (old : RoutePorts owns s) (p : Port) :
    RoutePorts owns (rejectBasic s p) := by
  unfold DistributedAlgorithms.GHS.Protocol.rejectBasic
  split
  · exact ⟨old.parent,old.best,old.inbox,old.outbox⟩
  · exact old

private theorem RoutePorts.updateBest {owns : Port → Prop} {s : State Port} {p w}
    (old : RoutePorts owns s) (port : owns p) : RoutePorts owns (updateBest s p w) := by
  unfold DistributedAlgorithms.GHS.Protocol.updateBest
  split
  · refine ⟨old.parent,?_,old.inbox,old.outbox⟩
    intro q eq
    exact Option.some.inj eq ▸ port
  · exact old

private theorem RoutePorts.relayReport {owns : Port → Prop} {s : State Port}
    (old : RoutePorts owns s) : RoutePorts owns (relayReport s) := by
  unfold DistributedAlgorithms.GHS.Protocol.relayReport
  split
  · split
    · exact old
    · rename_i p hp
      exact RoutePorts.emit ⟨old.parent,old.best,old.inbox,old.outbox⟩ (old.parent p hp)
  · exact old

variable [DecidableEq Port]
variable {owns : Port → Prop} {ports : List Port} {weight : Port → Nat}
variable {s : State Port}

private theorem RoutePorts.wake (old : RoutePorts owns s)
    (listed : ∀ p ∈ ports, owns p) : RoutePorts owns (wake ports weight s) := by
  unfold DistributedAlgorithms.GHS.Protocol.wake
  split
  · split
    · exact ⟨old.parent,old.best,old.inbox,old.outbox⟩
    · rename_i p picked
      exact RoutePorts.emit ⟨old.parent,old.best,old.inbox,old.outbox⟩
        (listed p (least_spec weight picked).1)
  · exact old

omit [DecidableEq Port] in
private theorem RoutePorts.probe (old : RoutePorts owns s)
    (listed : ∀ p ∈ ports, owns p) : RoutePorts owns (probe ports weight s) := by
  unfold DistributedAlgorithms.GHS.Protocol.probe
  split
  · exact RoutePorts.relayReport ⟨old.parent,old.best,old.inbox,old.outbox⟩
  · rename_i p picked
    exact RoutePorts.emit ⟨old.parent,old.best,old.inbox,old.outbox⟩
      (listed p (List.mem_filter.mp (least_spec weight picked).1).1)

private theorem RoutePorts.followBest (old : RoutePorts owns s) :
    RoutePorts owns (followBest s) := by
  unfold DistributedAlgorithms.GHS.Protocol.followBest
  split
  · exact old
  · rename_i p saved
    split
    · exact old.emit (old.best p saved)
    · exact (old.select p).emit (old.best p saved)

private theorem RoutePorts.receiveConnect (old : RoutePorts owns s)
    (listed : ∀ p ∈ ports, owns p) {p l} (port : owns p) :
    RoutePorts owns (receiveConnect ports weight s p l) := by
  have awake := RoutePorts.wake (weight := weight) old listed
  unfold DistributedAlgorithms.GHS.Protocol.receiveConnect
  dsimp only
  split
  · split
    · exact awake.select p
    · split
      · exact RoutePorts.emit ⟨awake.parent,awake.best,awake.inbox,awake.outbox⟩ port
      · exact (awake.select p).emit port
  · split
    · exact awake.defer port
    · exact awake.emit port

private theorem RoutePorts.receiveInitiate (old : RoutePorts owns s)
    (listed : ∀ p ∈ ports, owns p) {p l f m} (port : owns p) :
    RoutePorts owns (receiveInitiate ports weight s p l f m) := by
  unfold DistributedAlgorithms.GHS.Protocol.receiveInitiate
  dsimp only
  let children := ports.filter fun e => e != p && s.status e == .branch
  have ownChildren : ∀ q msg, (q,msg) ∈ s.outbox ++ children.map
      (fun e => (e,Packet.initiate l f m)) → owns q := by
    intro q msg queued
    rcases List.mem_append.mp queued with prior | forwarded
    · exact old.outbox q msg prior
    · obtain ⟨e,child,eq⟩ := List.mem_map.mp forwarded
      exact (Prod.mk.inj eq).1 ▸ listed e (List.mem_filter.mp child).1
  split
  · apply RoutePorts.probe _ listed
    exact ⟨fun _ eq => Option.some.inj eq ▸ port,(fun _ eq => by cases eq),old.inbox,ownChildren⟩
  · exact ⟨fun _ eq => Option.some.inj eq ▸ port,(fun _ eq => by cases eq),old.inbox,ownChildren⟩

private theorem RoutePorts.receiveTest (old : RoutePorts owns s)
    (listed : ∀ p ∈ ports, owns p) {p l f} (port : owns p) :
    RoutePorts owns (receiveTest ports weight s p l f) := by
  have awake := RoutePorts.wake (weight := weight) old listed
  unfold DistributedAlgorithms.GHS.Protocol.receiveTest
  dsimp only
  split
  · exact awake.defer port
  · split
    · exact awake.emit port
    · split
      · exact (awake.rejectBasic p).probe listed
      · exact (awake.rejectBasic p).emit port

private theorem RoutePorts.receiveReport (old : RoutePorts owns s) {p w}
    (port : owns p) : RoutePorts owns (receiveReport s p w) := by
  unfold DistributedAlgorithms.GHS.Protocol.receiveReport
  split
  · exact RoutePorts.relayReport
      (RoutePorts.updateBest ⟨old.parent,old.best,old.inbox,old.outbox⟩ port)
  · split
    · exact old.defer port
    · split
      · exact old.followBest
      · split
        · exact ⟨old.parent,old.best,old.inbox,old.outbox⟩
        · exact old

private theorem RoutePorts.dispatch (old : RoutePorts owns s)
    (listed : ∀ p ∈ ports, owns p) {p} (port : owns p) (m : Packet) :
    RoutePorts owns (dispatch ports weight s p m) := by
  cases m
  · exact old.receiveConnect listed port
  · exact old.receiveInitiate listed port
  · exact old.receiveTest listed port
  · exact RoutePorts.relayReport
      (RoutePorts.updateBest ⟨old.parent,old.best,old.inbox,old.outbox⟩ port)
  · exact (old.rejectBasic p).probe listed
  · exact old.receiveReport port
  · exact old.followBest

private theorem RoutePorts.handle (old : RoutePorts owns s)
    (listed : ∀ p ∈ ports, owns p) : RoutePorts owns (handle ports weight s) := by
  unfold DistributedAlgorithms.GHS.Protocol.handle
  split
  · exact old
  · rename_i p m rest head
    have port := old.inbox p m (head ▸ List.mem_cons_self ..)
    have retained : ∀ q msg, (q,msg) ∈ rest → owns q := fun q msg h =>
      old.inbox q msg (head ▸ List.mem_cons_of_mem _ h)
    exact RoutePorts.dispatch (s := {s with inbox := rest})
      ⟨old.parent,old.best,retained,old.outbox⟩ listed port m

variable [DecidableEq Node]
variable {G : Links Node Port}

omit [DecidableEq Node] in
private theorem route_ports_step {i : Node} {s t : State Port} {a : Action Node Port}
    (move : localStep G i s a t) (old : RoutePorts (fun p => G.source p = i) s) :
    RoutePorts (fun p => G.source p = i) t := by
  have listed : ∀ p ∈ G.incident i, G.source p = i := fun p h => (G.incident_exact i p).mp h
  cases a with
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact old
    · exact old.wake listed
  | respond _ x => exact x.elim
  | stop =>
    obtain ⟨_,rfl⟩ := move
    exact ⟨old.parent,old.best,old.inbox,old.outbox⟩
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact old.handle listed
  | send p m =>
    obtain ⟨_,_,tail,head,rfl⟩ := move
    exact ⟨old.parent,old.best,old.inbox,fun q msg h =>
      old.outbox q msg (head ▸ List.mem_cons_of_mem _ h)⟩
  | receive p m =>
    obtain ⟨atTarget,rfl⟩ := move
    exact old.defer ((G.source_reverse p).trans atTarget)

private theorem route_ports_invariant
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    (n : Nat) (i : Node) : RoutePorts (fun p => G.source p = i) (r.stateAt n (.inl i)) := by
  induction n with
  | zero =>
    have init : r.stateAt 0 (.inl i) = initial := run.1 (.inl i)
    rw [init]
    refine ⟨?_,?_,?_,?_⟩ <;> simp [initial]
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
        (run.2 n a t event).2 (.inl i)
      simp only [Path.stateAt,event]
      unfold Participates at part
      split at part
      · exact part.symm ▸ ih
      · exact route_ports_step part ih

/-- Every packet in a reachable outbox is staged at the source
of its directed port. This includes packets behind the head. -/
theorem outbox_packet_at_source
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {n i p m} (queued : (p,m) ∈ (r.stateAt n (.inl i)).outbox) :
    G.source p = i :=
  (route_ports_invariant run n i).outbox p m queued


end DistributedAlgorithms.GHS.Protocol


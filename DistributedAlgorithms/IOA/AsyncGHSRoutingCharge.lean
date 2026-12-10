import DistributedAlgorithms.IOA.AsyncGHSChangeRootFinite

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Port]
variable {G : Links Node Port}

private def isChangeRoot (entry : Port × Packet) : Bool :=
  match entry.2 with
  | .changeRoot => true
  | _ => false

private def routingCount (s : State Port) : Nat := s.outbox.countP isChangeRoot

private theorem follow_best_routing_count (s : State Port) (empty : s.outbox = []) :
    routingCount (followBest s) ≤ 1 := by
  unfold followBest
  split
  · simp [routingCount,empty]
  · split <;> simp [routingCount,emit,select,empty,isChangeRoot]

private theorem wake_routing_count (ports : List Port) (weight : Port → Nat) (s : State Port) :
    routingCount (wake ports weight s) = routingCount s := by
  unfold wake
  split
  · split
    · rfl
    · simp [routingCount,emit,select,isChangeRoot]
  · rfl

private theorem dispatch_routing_count_bound {ports : List Port} {w : Port → Nat}
    {s : State Port} {p : Port} (m : Packet) (empty : s.outbox = []) :
    routingCount (dispatch ports w s p m) ≤ 1 := by
  have zeroIf (noTrigger : ¬ ChangeRootTrigger s p m) :
      routingCount (dispatch ports w s p m) = 0 := by
    apply List.countP_eq_zero.mpr
    intro entry mem
    obtain ⟨e,msg⟩ := entry
    cases msg with
    | changeRoot =>
      rcases dispatch_changeRoot_origin mem with old | new
      · simp [empty] at old
      · exact (noTrigger new.2.2).elim
    | connect | initiate | test | accept | reject | report => simp [isChangeRoot]
  cases m with
  | changeRoot => exact follow_best_routing_count s empty
  | report value =>
    by_cases trigger : ChangeRootTrigger s p (.report value)
    · rcases trigger with impossible | ⟨v,eq,parent,ready,better⟩
      · cases impossible
      · obtain rfl := Packet.report.inj eq
        change routingCount (receiveReport s p value) ≤ 1
        unfold receiveReport
        rw [ite_eq_right (not_not_intro parent),ite_eq_right ready,ite_eq_left better]
        exact follow_best_routing_count s empty
    · rw [zeroIf trigger]
      exact Nat.zero_le _
  | connect | initiate | test | accept | reject =>
    rw [zeroIf (by simp [ChangeRootTrigger])]
    exact Nat.zero_le _

private theorem local_routing_count_bound {s t : State Port} {i : Node} {a : Action Node Port}
    (move : localStep G i s a t) (bound : routingCount s ≤ 1) :
    routingCount t ≤ 1 := by
  cases a with
  | respond _ impossible => exact impossible.elim
  | stop | receive => obtain ⟨_,rfl⟩ := move; exact bound
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact bound
    · rwa [wake_routing_count]
  | send =>
    obtain ⟨_,_,tail,front,rfl⟩ := move
    change tail.countP isChangeRoot ≤ 1
    simp only [routingCount,front,List.countP_cons] at bound
    omega
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,empty,rfl⟩ := move
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,packet⟩ := entry
      simp only [handle,head]
      exact dispatch_routing_count_bound (s := {s with inbox := tail}) packet empty

variable [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}

private theorem routing_count_at (run : r.IsExecution (network G)) (n : Nat) (i : Node) :
    routingCount (r.stateAt n (.inl i)) ≤ 1 := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,routingCount,initial]
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using ih
    | some step =>
      obtain ⟨a,t⟩ := step
      have part := (run.2 n a t event).2 (.inl i)
      rw [show r.stateAt (n+1) = t from by simp only [Path.stateAt,event]]
      unfold Participates at part
      split at part
      · rwa [part]
      · exact local_routing_count_bound part ih

/-- A physical ChangeRoot drains all pending ChangeRoots at its
source, including any addressed to other ports. -/
theorem physical_changeRoot_drains_source (run : r.IsExecution (network G))
    {a e t} (sent : r.events.get? a = some (.send e .changeRoot,t)) :
    ∀ p, (p,Packet.changeRoot) ∉ (t (.inl (G.source e))).outbox := by
  intro p remains
  have part : Participates (process G (G.source e)) (r.stateAt a (.inl (G.source e)))
      (.send e .changeRoot) (t (.inl (G.source e))) :=
    (run.2 _ _ _ sent).2 (.inl (G.source e))
  have actual : localStep G (G.source e) (r.stateAt a (.inl (G.source e)))
      (.send e .changeRoot) (t (.inl (G.source e))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  obtain ⟨_,_,tail,front,finish⟩ := actual
  have bound := routing_count_at run a (G.source e)
  simp only [routingCount,front,List.countP_cons,isChangeRoot,ite_true] at bound
  rw [finish] at remains
  have positive : 0 < tail.countP isChangeRoot :=
    List.countP_pos_iff.mpr ⟨(p,.changeRoot),remains,rfl⟩
  omega

/-- Exact causal input to a physical ChangeRoot transmission. The
input is either a winning parent Report or a consumed ChangeRoot. -/
structure PhysicalChangeRootOrigin (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (a : Nat) where
  port : Port
  sendState : Config Node Port
  sent : r.events.get? a = some (.send port .changeRoot,sendState)
  stage : Nat
  stagedBefore : stage < a
  input : ConsumedRoutingInput G r stage
  atSource : G.target input.wire = G.source port
  inputBefore : input.sentAt < stage
  inputKind : input.packet = .changeRoot ∨ ∃ value, input.packet = .report value
  window : ∀ h, stage < h → h ≤ a → (port,Packet.changeRoot) ∈
    (r.stateAt h (.inl (G.source port))).outbox

theorem physical_changeRoot_has_exact_input (run : r.IsExecution (network G))
    {a e t} (sent : r.events.get? a = some (.send e .changeRoot,t)) :
    ∃ origin : PhysicalChangeRootOrigin G r a, origin.port = e := by
  obtain ⟨j,ja,u,p,m,tail,handler,head,_,_,trigger,window⟩ :=
    sent_changeRoot_has_staging_window run sent
  obtain ⟨origin,_,packet,owner⟩ := routing_input_origin run handler head trigger
  obtain ⟨a',before,u,sent',ordinal⟩ := receive_has_wire_occurrence run origin.received
  have same := wire_occurrence_send_unique origin.sent sent' origin.ordinal ordinal
  have deliveryBefore := (inbox_occurrence_label_is_delivery G
    (origin.head.symm ▸ List.mem_cons_self ..)).1
  have earlier : origin.sentAt < j := by
    rw [same]
    exact before.trans deliveryBefore
  have kind : origin.packet = .changeRoot ∨ ∃ value, origin.packet = .report value := by
    rw [packet]
    exact trigger.imp id (fun ⟨value,same,_,_,_⟩ => ⟨value,same⟩)
  exact ⟨⟨e,t,sent,j,ja,origin,owner,earlier,kind,window⟩,rfl⟩

/-- A consumed physical input cannot spawn two different physical
ChangeRoot sends. In particular the causal routing chain cannot fork. -/
theorem changeRoot_sends_with_same_input_are_equal (run : r.IsExecution (network G))
    {a b} (first : PhysicalChangeRootOrigin G r a) (second : PhysicalChangeRootOrigin G r b)
    (same : first.input.sentAt = second.input.sentAt) : a = b := by
  have stage := first.input.same_send_same_service second.input same
  have wire := (PointToPoint.Action.send.inj (congrArg Prod.fst
    (Option.some.inj (first.input.sent.symm.trans (same ▸ second.input.sent))))).1
  have source : G.source first.port = G.source second.port :=
    first.atSource.symm.trans ((congrArg G.target wire).trans second.atSource)
  rcases lt_trichotomy a b with earlier | eq | later
  · have post : r.stateAt (a+1) = first.sendState := by simp only [Path.stateAt,first.sent]
    have pending := second.window (a+1) (stage ▸ first.stagedBefore.trans (Nat.lt_succ_self a)) earlier
    rw [post,← source] at pending
    exact (physical_changeRoot_drains_source run first.sent _ pending).elim
  · exact eq
  · have post : r.stateAt (b+1) = second.sendState := by simp only [Path.stateAt,second.sent]
    have pending := first.window (b+1) (stage.symm ▸ second.stagedBefore.trans (Nat.lt_succ_self b)) later
    rw [post,source] at pending
    exact (physical_changeRoot_drains_source run second.sent _ pending).elim


end DistributedAlgorithms.GHS.Protocol


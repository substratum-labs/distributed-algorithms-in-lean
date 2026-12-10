import DistributedAlgorithms.IOA.AsyncGHSStableProbes
import DistributedAlgorithms.IOA.AsyncGHSProbeSafety
import DistributedAlgorithms.IOA.AsyncGHSParentOrientation
import DistributedAlgorithms.IOA.AsyncGHSTestSnapshot
import DistributedAlgorithms.IOA.AsyncGHSPhysicalInitiateRecurrence
import Mathlib.Data.Fintype.Sum

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A port that has become non-Basic cannot become a new test slot.
The existing active slot may persist; once it is cleared it never
points to this port again. -/
theorem nonbasic_cleared_test_slot_stays_cleared (run : r.IsExecution (network G))
    {i p a b} (ordered : a ≤ b)
    (nonbasic : (r.stateAt a (.inl i)).status p ≠ .basic)
    (cleared : (r.stateAt a (.inl i)).testing ≠ some p) :
    (r.stateAt b (.inl i)).testing ≠ some p := by
  induction ordered with
  | refl => exact cleared
  | @step k before ih =>
    intro active
    cases event : r.events.get? k with
    | none => exact ih (by simpa only [Path.stateAt,event] using active)
    | some step =>
      obtain ⟨action,t⟩ := step
      have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      have localStep := network_active_slot_step (i := i) (run.2 k action t event)
      rcases localStep p (post ▸ active) with ⟨old,_⟩ | basic
      · exact ih old
      · exact (nonbasic_persists run.2 (Nat.le_trans before (Nat.le_succ k)) nonbasic) (post.symm ▸ basic)

/-- A retry clears the old slot and makes that port non-Basic. -/
def RetiresProbe (r : Path (Config Node Port) (Action Node Port))
    (j : Nat) (i : Node) (p : Port) : Prop :=
  (r.stateAt j (.inl i)).testing = some p ∧
  (r.stateAt (j+1) (.inl i)).testing ≠ some p ∧
  (r.stateAt (j+1) (.inl i)).status p ≠ .basic

omit [DecidableEq Node] in
private theorem retry_retires_probe {i p j t tail}
    (before : (r.stateAt j (.inl i)).testing = some p)
    (post : r.stateAt (j+1) = t)
    (x : RetryUpdate G (r.stateAt j) t i p tail) :
    RetiresProbe r j i p := by
  refine ⟨before,?_,?_⟩
  · rw [post,x.slot]
    exact x.retry_ne_rejected_port
  · rw [post,x.status]
    exact reject_basic_is_nonbasic _ _

/-- A physical Test was staged either by an actual searching
installation or by retiring a previous testing port at its sender.
The explicit Reject case uses the probe-count invariant at the
handler prestate to identify the old slot. -/
theorem physical_test_has_searching_installation_or_retired_port
    (run : r.IsExecution (network G)) {a e l f t}
    (sent : r.events.get? a = some (.send e (.test l f),t))
    (counts : ∀ j < a, ProbeMessageInvariant G (r.stateAt j)) :
    ∃ j < a, (∃ u, r.events.get? j = some (.internal (G.source e) (),u)) ∧
      (∀ h, j < h → h ≤ a → (e,Packet.test l f) ∈
      (r.stateAt h (.inl (G.source e))).outbox) ∧
      ((∃ p, InstallsOn r (G.source e) j p) ∨
        ∃ p, G.source p = G.source e ∧ RetiresProbe r j (G.source e) p) := by
  obtain ⟨j,before,u,p,msg,tail,handler,head,origin,window⟩ :=
    staged_test_has_current_metadata run a (sent_packet_in_outbox run sent)
  have incoming := inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,handler]
  refine ⟨j,before,⟨u,handler⟩,fun h after before => (window h after before).1,?_⟩
  cases origin with
  | initiate =>
    exact Or.inl ⟨p,u,_,_,.searching,tail,handler,head⟩
  | reject =>
    obtain ⟨slot,_⟩ := reject_service_matches_and_preserves G run handler head (counts j before)
    obtain ⟨update⟩ := reject_update G run.2 handler head
    exact Or.inr ⟨p,incoming.1,retry_retires_probe slot post update⟩
  | @crossed _ level tag ready same pending _ =>
    have awake : (r.stateAt j (.inl (G.source e))).phase ≠ .asleep := by
      intro asleep
      have noCore := sleeping_core_invariant.stateAt run j (G.source e) asleep
      have zero := coreless_level_invariant.stateAt run j (G.source e) noCore
      have wakeLevel := wake_keeps_level_of_sleep_zero
        (ports := G.incident (G.source e)) (w := G.weight)
        (s := {r.stateAt j (.inl (G.source e)) with inbox := tail}) (fun _ => zero)
      have replyLevel := ready.trans_eq (wakeLevel.trans zero)
      have named := inbox_test_has_name run (head ▸ List.mem_cons_self ..)
      have positive : 0 < level := by
        cases tag with
        | none => exact (named rfl).elim
        | some name =>
          exact (inbox_test_has_core_seed run (head ▸ List.mem_cons_self ..)).positive_level_and_edge.1
      omega
    have changed := service_head_effect run.2 handler head
    simp only [dispatch,receiveTest,wake,ite_eq_right awake] at changed ready same pending
    rw [ite_eq_right (Nat.not_lt.mpr ready),ite_eq_right (not_not_intro same),
      ite_eq_left pending] at changed
    obtain ⟨update⟩ := retry_update_of_effect G changed
    exact Or.inr ⟨p,incoming.1,retry_retires_probe pending post update⟩

/-- One oriented port may be retired at most once. -/
theorem retiring_the_same_test_port_has_same_index
    (run : r.IsExecution (network G)) {i p a b}
    (first : RetiresProbe r a i p) (second : RetiresProbe r b i p) :
    a = b := by
  rcases lt_trichotomy a b with earlier | eq | later
  · exact (nonbasic_cleared_test_slot_stays_cleared run earlier first.2.2 first.2.1 second.1).elim
  · exact eq
  · exact (nonbasic_cleared_test_slot_stays_cleared run later second.2.2 second.2.1 first.1).elim

/-- If the probe count holds before a physical Test, that send drains
every Test staged at its source. All such entries share the active slot. -/
theorem physical_test_send_drains_source_tests (run : r.IsExecution (network G))
    {a p l f t} (sent : r.events.get? a = some (.send p (.test l f),t))
    (counts : ProbeMessageInvariant G (r.stateAt a)) :
    ∀ q k c, (q,Packet.test k c) ∉ (t (.inl (G.source p))).outbox := by
  intro q k c still
  have part : Participates (process G (G.source p)) (r.stateAt a (.inl (G.source p)))
      (.send p (.test l f)) (t (.inl (G.source p))) :=
    (run.2 _ _ _ sent).2 (.inl (G.source p))
  have actual : localStep G (G.source p) (r.stateAt a (.inl (G.source p)))
      (.send p (.test l f)) (t (.inl (G.source p))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  obtain ⟨_,_,tail,front,finish⟩ := actual
  rw [finish] at still
  have wasQueued : (q,Packet.test k c) ∈ (r.stateAt a (.inl (G.source p))).outbox :=
    front ▸ List.mem_cons_of_mem _ still
  have active := (queued_test_slot_invariant.stateAt run a) (G.source p) q k c wasQueued
  have same := Option.some.inj (active.symm.trans (sent_test_matches_slot run sent))
  subst q
  have tailPositive : 0 < (portPayloads p tail).countP testPacket :=
    List.countP_pos_iff.mpr ⟨.test k c,mem_portPayloads.mpr still,rfl⟩
  have payloads : portPayloads p ((p,.test l f) :: tail) = .test l f :: portPayloads p tail :=
    by simp [portPayloads]
  have bound := pending_test_count_of_probe_invariant counts p
  simp only [countOn,pendingOn,front,payloads,List.countP_append,List.countP_cons,testPacket,ite_true] at bound
  omega

/-- Physical Test indices before the prefix boundary. -/
def TestSends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : Fin n // ∃ p l f t, r.events.get? a.val = some (.send p (.test l f),t)}

private structure PhysicalTestCharge (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (a : Nat) where
  port : Port
  level : Nat
  core : Option Nat
  after : Config Node Port
  sent : r.events.get? a = some (.send port (.test level core),after)
  stage : Nat
  earlier : stage < a
  stageEvent : ∃ u, r.events.get? stage = some (.internal (G.source port) (),u)
  window : ∀ h, stage < h → h ≤ a → (port,Packet.test level core) ∈
    (r.stateAt h (.inl (G.source port))).outbox
  source : InitiateSends r n ⊕ Port
  origin : match source with
    | .inl input => ∃ service : InstallationOrigin G r stage, service.sentAt = input.val.val
    | .inr p => RetiresProbe r stage (G.source p) p

private theorem physical_test_has_budget_charge
    (run : r.IsExecution (network G)) (n : Nat)
    (counts : ∀ j < n, ProbeMessageInvariant G (r.stateAt j)) (a : TestSends r n) :
    Nonempty (PhysicalTestCharge G r n a.val.val) := by
  obtain ⟨p,l,f,t,send⟩ := a.property
  obtain ⟨j,ja,handler,window,starts | retries⟩ :=
    physical_test_has_searching_installation_or_retired_port run send
      (fun k before => counts k (before.trans a.val.isLt))
  · obtain ⟨q,u,m,c,mode,tail,service,head⟩ := starts
    obtain ⟨input,_⟩ := installation_has_origin_on_input_wire run service head
    have beforeReceipt := (inbox_occurrence_label_is_delivery G
      (input.head.symm ▸ List.mem_cons_self ..)).1
    obtain ⟨s,sd,v,physical,ord⟩ := receive_has_wire_occurrence run input.delivered
    have before : input.sentAt < n := by
      rw [wire_occurrence_send_unique input.sent physical input.ordinal ord]
      exact sd.trans (beforeReceipt.trans (ja.trans a.val.isLt))
    let source : InitiateSends r n :=
      ⟨⟨input.sentAt,before⟩,input.wire,input.level,input.core,input.mode,input.sentState,input.sent⟩
    exact ⟨⟨p,l,f,t,send,j,ja,handler,window,.inl source,input,rfl⟩⟩
  · obtain ⟨q,owner,retired⟩ := retries
    have atOwner : RetiresProbe r j (G.source q) q := owner.symm ▸ retired
    exact ⟨⟨p,l,f,t,send,j,ja,handler,window,.inr q,atOwner⟩⟩

private theorem test_budget_charge_is_unique (run : r.IsExecution (network G))
    {n a b} (x : PhysicalTestCharge G r n a) (y : PhysicalTestCharge G r n b)
    (counts : ∀ j < n, ProbeMessageInvariant G (r.stateAt j))
    (an : a < n) (bn : b < n) (same : x.source = y.source) : a = b := by
  have stage : x.stage = y.stage := by
    cases origin : x.source with
    | inl input =>
      have other := same.symm.trans origin
      have left := x.origin
      have right := y.origin
      rw [origin] at left
      rw [other] at right
      obtain ⟨first,atFirst⟩ := left
      obtain ⟨second,atSecond⟩ := right
      exact first.same_send_same_service run second (atFirst.trans atSecond.symm)
    | inr port =>
      have other := same.symm.trans origin
      have left := x.origin
      have right := y.origin
      rw [origin] at left
      rw [other] at right
      exact retiring_the_same_test_port_has_same_index run left right
  obtain ⟨u,xEvent⟩ := x.stageEvent
  obtain ⟨v,yEvent⟩ := y.stageEvent
  have source : G.source x.port = G.source y.port := by
    have same := Option.some.inj (xEvent.symm.trans (stage.symm ▸ yEvent))
    exact (PointToPoint.Action.internal.inj (congrArg Prod.fst same)).1
  rcases lt_trichotomy a b with earlier | eq | later
  · have pending := y.window (a+1) (stage ▸ x.earlier.trans (Nat.lt_succ_self a)) earlier
    have post : r.stateAt (a+1) = x.after := by simp only [Path.stateAt,x.sent]
    rw [post,← source] at pending
    exact (physical_test_send_drains_source_tests run x.sent (counts a an) _ _ _ pending).elim
  · exact eq
  · have pending := x.window (b+1) (stage.symm ▸ y.earlier.trans (Nat.lt_succ_self b)) later
    have post : r.stateAt (b+1) = y.after := by simp only [Path.stateAt,y.sent]
    rw [post,source] at pending
    exact (physical_test_send_drains_source_tests run y.sent (counts b bn) _ _ _ pending).elim

/-- In a probe-accounting prefix there is at most one Test charged to
each earlier searching installation and at most one retry charged to
each oriented port. Every term counts actual physical events. -/
theorem physical_tests_le_initiates_add_ports [Finite Port]
    (run : r.IsExecution (network G)) (n : Nat)
    (counts : ∀ j < n, ProbeMessageInvariant G (r.stateAt j)) :
    Nat.card (TestSends r n) ≤ Nat.card (InitiateSends r n) + Nat.card Port := by
  classical
  let proof (a : TestSends r n) := Classical.choice (physical_test_has_budget_charge run n counts a)
  let charge (a : TestSends r n) := (proof a).source
  have injective : Function.Injective charge := by
    intro a b same
    exact Subtype.ext (Fin.ext (test_budget_charge_is_unique run (proof a) (proof b)
      counts a.val.isLt b.val.isLt same))
  have : Finite (InitiateSends r n ⊕ Port) := by
    have := Fintype.ofFinite (InitiateSends r n)
    have := Fintype.ofFinite Port
    infer_instance
  have bound := Nat.card_le_card_of_injective charge injective
  rwa [Nat.card_sum] at bound



end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSTestRetryBudget
import DistributedAlgorithms.IOA.AsyncGHSReadyTestIdentity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Count both kinds of actual explicit Test response in a prefix. -/
def TestReplySends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : Fin n // ∃ (p : Port) (reply : TestReply) (t : Config Node Port),
    r.events.get? a.val = some (.send p reply.packet,t)}

private theorem physical_reply_drains_its_port (run : r.IsExecution (network G))
    {a p t reply} (sent : r.events.get? a = some (.send p (TestReply.packet reply),t))
    (counts : ProbeMessageInvariant G (r.stateAt a)) :
    ∀ another : TestReply, (p,another.packet) ∉ (t (.inl (G.source p))).outbox := by
  intro another still
  have part : Participates (process G (G.source p)) (r.stateAt a (.inl (G.source p)))
      (.send p reply.packet) (t (.inl (G.source p))) :=
    (run.2 _ _ _ sent).2 (.inl (G.source p))
  have actual : localStep G (G.source p) (r.stateAt a (.inl (G.source p)))
      (.send p reply.packet) (t (.inl (G.source p))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  obtain ⟨_,_,tail,front,finish⟩ := actual
  rw [finish] at still
  have tailPositive : 0 < (portPayloads p tail).countP testReply :=
    List.countP_pos_iff.mpr ⟨another.packet,mem_portPayloads.mpr still,by cases another <;> rfl⟩
  have payloads : portPayloads p ((p,reply.packet) :: tail) = reply.packet :: portPayloads p tail :=
    by simp [portPayloads]
  have count := counts (G.reverse p)
  simp only [probeMessages,G.reverse_reverse] at count
  have bound : countOn G (r.stateAt a) p testReply ≤ 1 := by
    by_cases live : (r.stateAt a (.inl (G.source (G.reverse p)))).testing = some (G.reverse p) <;>
      simp only [live,ite_true,ite_false] at count <;> omega
  have yes : testReply reply.packet = true := by cases reply <;> rfl
  simp only [countOn,pendingOn,front,payloads,List.countP_append,List.countP_cons,yes,ite_true] at bound
  omega

private structure PhysicalReplyCharge (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (a : Nat) where
  port : Port
  reply : TestReply
  after : Config Node Port
  sent : r.events.get? a = some (.send port reply.packet,after)
  stage : Nat
  earlier : stage < a
  probe : ReadyTestOccurrence G r stage
  opposite : probe.wire = G.reverse port
  window : ∀ h, stage < h → h ≤ a → (port,reply.packet) ∈
    (r.stateAt h (.inl (G.source port))).outbox

private theorem reply_has_charge (run : r.IsExecution (network G)) (n : Nat)
    (a : TestReplySends r n) : Nonempty (PhysicalReplyCharge G r a.val.val) := by
  obtain ⟨e,reply,t,sent⟩ := a.property
  let i := G.source e
  obtain ⟨j,ja,action,u,event,absent,window⟩ :=
    staged_packet_has_stable_window run a.val.val (sent_packet_in_outbox run sent)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have newly := post ▸ (window (j+1) (Nat.lt_succ_self j) ja).1
  have part : Participates (process G i) (r.stateAt j (.inl i)) action (u (.inl i)) :=
    (run.2 _ _ _ event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (absent (part ▸ newly)).elim
  · have move : localStep G i (r.stateAt j (.inl i)) action (u (.inl i)) := part
    rcases local_outbox_origin (cause := fun s p m =>
        ReplyOrigin reply (G.incident i) G.weight s e p m)
        (fun _ => wake_no_reply (reply := reply)) (fun _ _ _ => dispatch_reply_origin (reply := reply))
        move newly with old | ⟨p,msg,tail,rfl,head,cause⟩
    · exact (absent old).elim
    · have atTest : ∃ l f,
          (r.stateAt j (.inl i)).inbox = (e,.test l f) :: tail ∧
          l ≤ (wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}).level := by
        cases reply <;> obtain ⟨rfl,l,f,rfl,ready,_⟩ := cause <;> exact ⟨l,f,head,ready⟩
      obtain ⟨l,f,atHead,ready⟩ := atTest
      obtain ⟨probe,opposite⟩ := ready_test_has_physical_origin run event atHead ready
      exact ⟨⟨e,reply,t,sent,j,ja,probe,opposite,fun h begin finish => (window h begin finish).1⟩⟩

private theorem physical_reply_charge_is_injective (run : r.IsExecution (network G))
    {n a b} (x : PhysicalReplyCharge G r a) (y : PhysicalReplyCharge G r b)
    (an : a < n) (bn : b < n) (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (same : x.probe.sentAt = y.probe.sentAt) : a = b := by
  have stage := x.probe.same_send_same_service run y.probe same
  have wire := (PointToPoint.Action.send.inj (congrArg Prod.fst
    (Option.some.inj (x.probe.sent.symm.trans (same ▸ y.probe.sent))))).1
  rw [x.opposite,y.opposite] at wire
  have port : x.port = y.port := by
    simpa only [G.reverse_reverse] using congrArg G.reverse wire
  rcases lt_trichotomy a b with earlier | eq | later
  · have pending := y.window (a+1) (stage ▸ x.earlier.trans (Nat.lt_succ_self a)) earlier
    have post : r.stateAt (a+1) = x.after := by simp only [Path.stateAt,x.sent]
    rw [post,← port] at pending
    exact (physical_reply_drains_its_port run x.sent (counts a an) y.reply pending).elim
  · exact eq
  · have pending := x.window (b+1) (stage.symm ▸ y.earlier.trans (Nat.lt_succ_self b)) later
    have post : r.stateAt (b+1) = y.after := by simp only [Path.stateAt,y.sent]
    rw [post,port] at pending
    exact (physical_reply_drains_its_port run y.sent (counts b bn) x.reply pending).elim

/-- Exact physical Accept and Reject sends inject into physical Test
sends in a prefix with valid probe-message accounting. -/
theorem physical_test_replies_le_physical_tests
    (run : r.IsExecution (network G)) (n : Nat)
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k)) :
    Nat.card (TestReplySends r n) ≤ Nat.card (TestSends r n) := by
  classical
  let proof (a : TestReplySends r n) := Classical.choice (reply_has_charge run n a)
  have prior (a : TestReplySends r n) : (proof a).probe.sentAt < n := by
    let x := proof a
    have receivedBefore := (inbox_occurrence_label_is_delivery G
      (x.probe.head.symm ▸ List.mem_cons_self ..)).1
    obtain ⟨k,before,v,sent,ordinal⟩ := receive_has_wire_occurrence run x.probe.received
    have same := wire_occurrence_send_unique x.probe.sent sent x.probe.ordinal ordinal
    change x.probe.sentAt < n
    rw [same]
    exact before.trans (receivedBefore.trans (x.earlier.trans a.val.isLt))
  let charge (a : TestReplySends r n) : TestSends r n :=
    ⟨⟨(proof a).probe.sentAt,prior a⟩,_,_,_,_,(proof a).probe.sent⟩
  have : Finite (TestSends r n) := inferInstanceAs
    (Finite {a : Fin n // ∃ p l f t, r.events.get? a.val = some (.send p (.test l f),t)})
  apply Nat.card_le_card_of_injective charge
  intro a b equal
  exact Subtype.ext (Fin.ext (physical_reply_charge_is_injective run (proof a) (proof b)
    a.val.isLt b.val.isLt counts (congrArg (fun i : TestSends r n => i.val.val) equal)))


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSConnectLevel
import DistributedAlgorithms.IOA.AsyncGHSAcceptOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem probe_preserves_test_metadata (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).level = s.level ∧ (probe ports w s).core = s.core := by
  unfold probe
  split
  · unfold relayReport
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

omit [DecidableEq Node] in
private theorem reject_preserves_test_metadata (s : State Port) (p : Port) :
    (rejectBasic s p).level = s.level ∧ (rejectBasic s p).core = s.core := by
  unfold rejectBasic
  split <;> exact ⟨rfl,rfl⟩

omit [DecidableEq Node] in
private theorem probe_origin_installs_test_metadata {ports : List Port} {w : Port → Nat}
    {s : State Port} {p e : Port} {packet : Packet} {l : Nat} {f : Option Nat}
    (origin : ProbeOrigin ports w s p packet e l f) :
    (dispatch ports w s p packet).level = l ∧ (dispatch ports w s p packet).core = f := by
  cases origin with
  | initiate =>
    exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _,dispatch_initiate_stores_core _ _ _ _ _ _ _⟩
  | reject =>
    have probe := probe_preserves_test_metadata ports w (rejectBasic s p)
    have reject := reject_preserves_test_metadata s p
    exact ⟨probe.1.trans reject.1,probe.2.trans reject.2⟩
  | crossed ready same pending _ =>
    unfold dispatch receiveTest
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right (not_not_intro same),ite_eq_left pending]
    have probe := probe_preserves_test_metadata ports w (rejectBasic (wake ports w s) p)
    have reject := reject_preserves_test_metadata (wake ports w s) p
    exact ⟨probe.1.trans reject.1,probe.2.trans reject.2⟩

private theorem internal_requires_empty_outbox (run : r.IsExecution (network G))
    {i n t} (event : r.events.get? n = some (.internal i (),t)) :
    (r.stateAt n (.inl i)).outbox = [] := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 n _ t event).2 (.inl i)
  have move : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact move.2.2.2.2.1

/-- The exact Test insertion supports a continuous outbox window. The stored
level and core equal the packet's tag all the way to observation. -/
theorem staged_test_has_current_metadata (run : r.IsExecution (network G)) (n : Nat)
    {i e l f} (pending : (e,Packet.test l f) ∈ (r.stateAt n (.inl i)).outbox) :
    ∃ j < n, ∃ u p packet tail, r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (p,packet) :: tail ∧
      ProbeOrigin (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
        p packet e l f ∧
      ∀ k, j < k → k ≤ n → (e,Packet.test l f) ∈ (r.stateAt k (.inl i)).outbox ∧
        (r.stateAt k (.inl i)).level = l ∧ (r.stateAt k (.inl i)).core = f := by
  obtain ⟨j,before,a,u,event,absent,window⟩ := staged_packet_has_stable_window run n pending
  have after : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have fresh := after ▸ (window (j+1) (Nat.lt_succ_self j) before).1
  have part : Participates (process G i) (r.stateAt j (.inl i)) a (u (.inl i)) :=
    (run.2 j a u event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (absent (part ▸ fresh)).elim
  · have move : localStep G i (r.stateAt j (.inl i)) a (u (.inl i)) := part
    rcases local_outbox_origin (cause := fun s p packet =>
      ProbeOrigin (G.incident i) G.weight s p packet e l f)
      (fun _ => wake_no_test) (fun _ _ _ => dispatch_test_origin) move fresh with
      old | ⟨p,packet,tail,rfl,head,origin⟩
    · exact (absent old).elim
    · have tags := probe_origin_installs_test_metadata origin
      have effect := service_head_effect run.2 event head
      refine ⟨j,before,u,p,packet,tail,event,head,origin,?_⟩
      intro k start finish
      have unchanged := metadata_preserved_without_installation run (i := i)
        (m := j+1) (n := k) start (fun h early later t _ _ _ _ _ service _ =>
          List.not_mem_nil ((internal_requires_empty_outbox run service) ▸
            (window h early (later.le.trans finish)).1))
      rw [after,effect] at unchanged
      exact ⟨(window k start finish).1,unchanged.2.1.trans tags.1,unchanged.1.trans tags.2⟩

/-- An actual Test carries precisely the sender's pre-send level and core. -/
theorem sent_test_has_current_metadata (run : r.IsExecution (network G))
    {n e l f t} (sent : r.events.get? n = some (.send e (.test l f),t)) :
    (r.stateAt n (.inl (G.source e))).level = l ∧ (r.stateAt n (.inl (G.source e))).core = f := by
  obtain ⟨j,before,_,_,_,_,_,_,_,window⟩ :=
    staged_test_has_current_metadata run n (sent_packet_in_outbox run sent)
  exact (window n before le_rfl).2

/-- An exchange whose probe tag differs at observation has an intervening
Initiate installation at the requester, with its exact serviced payload. -/
theorem AcceptExchange.tag_change_requires_installation (run : r.IsExecution (network G))
    {n i p} (x : AcceptExchange G r n i p)
    (changed : (r.stateAt n (.inl i)).level ≠ x.testLevel ∨
      (r.stateAt n (.inl i)).core ≠ x.testCore) :
    ∃ k, x.testSend ≤ k ∧ k < n ∧ ∃ t q l f m tail,
      r.events.get? k = some (.internal i (),t) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate l f m) :: tail := by
  have before := x.timeTest.trans (x.timeReply.trans (x.timeSend.trans
    (x.timeDelivery.trans x.timeBuffered)))
  have tag := sent_test_has_current_metadata run x.testSendEvent
  rw [x.sourcePort] at tag
  by_contra! none
  have preserved := metadata_preserved_without_installation run before.le
    (fun k start finish t q l f m tail event head => none k start finish t q l f m tail event head)
  exact changed.elim (fun bad => bad (preserved.2.1.trans tag.1))
    (fun bad => bad (preserved.1.trans tag.2))


end DistributedAlgorithms.GHS.Protocol


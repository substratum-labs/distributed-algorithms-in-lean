import DistributedAlgorithms.IOA.AsyncGHSChannelOrder
import DistributedAlgorithms.IOA.AsyncGHSProtocolMessages
import DistributedAlgorithms.IOA.AsyncGHSSleepingQuiet
import DistributedAlgorithms.IOA.AsyncGHSTestSnapshot

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem probe_origin_marks_basic
    {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {packet : Packet} {l : Nat} {f : Option Nat}
    (origin : ProbeOrigin ports w s p packet e l f) :
    (dispatch ports w s p packet).status e = .basic := by
  cases origin with
  | initiate selected =>
    unfold dispatch receiveInitiate
    dsimp only
    rw [ite_eq_left rfl,probe_keeps_status]
    exact selected.2.1
  | reject selected =>
    exact (congrArg (· e) (probe_keeps_status _ _ _)).trans selected.2.1
  | crossed ready same active selected =>
    unfold dispatch receiveTest
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right (not_not_intro same),
      ite_eq_left active,probe_keeps_status]
    exact selected.2.1

omit [DecidableEq Node] in
private theorem new_staged_test_uses_basic {i : Node} {s t : State Port} {a : Action Node Port}
    {e l f} (move : localStep G i s a t) (pending : (e,Packet.test l f) ∈ t.outbox)
    (absent : (e,Packet.test l f) ∉ s.outbox) : t.status e = .basic := by
  rcases local_outbox_origin
    (cause := fun current p packet => ProbeOrigin (G.incident i) G.weight current p packet e l f)
    (fun _ => wake_no_test) (fun _ _ _ => dispatch_test_origin) move pending with
    old | ⟨p,packet,tail,rfl,head,origin⟩
  · exact (absent old).elim
  · obtain ⟨_,_,_,_,_,after⟩ := move
    rw [after]
    unfold handle
    rw [head]
    exact probe_origin_marks_basic origin

/-- Every Test still in its sender's outbox is on a Basic port. -/
theorem queued_test_uses_basic (run : r.IsExecution (network G)) (n : Nat) {i e l f}
    (pending : (e,Packet.test l f) ∈ (r.stateAt n (.inl i)).outbox) :
    (r.stateAt n (.inl i)).status e = .basic := by
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,initialized,initial] at pending
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using ih (by simpa only [Path.stateAt,event] using pending)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [next] at pending ⊢
      have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
        (run.2 n a t event).2 (.inl i)
      unfold Participates at part
      split at part
      · exact part.symm ▸ ih (part ▸ pending)
      · have move : localStep G i (r.stateAt n (.inl i)) a (t (.inl i)) := part
        cases a with
        | respond _ x => exact x.elim
        | invoke j x =>
          cases x
          obtain ⟨_,effect⟩ := move
          rw [effect] at pending ⊢
          have wakeKeeps (s : State Port) (quiet : SleepingQuiet s)
              (before : ∀ m : (e,Packet.test l f) ∈ s.outbox, s.status e = .basic)
              (mem : (e,Packet.test l f) ∈ (wakeInput G i s).outbox) :
              (wakeInput G i s).status e = .basic := by
            unfold wakeInput at mem ⊢
            split at mem
            · rename_i stopped
              rw [ite_eq_left stopped]
              exact before mem
            · rename_i running
              have prior := wake_no_test mem
              have awake : s.phase ≠ .asleep := by
                intro asleep
                exact List.not_mem_nil ((quiet asleep).1 ▸ prior)
              rw [ite_eq_right running, wake, ite_eq_right awake]
              exact before prior
          exact wakeKeeps _ (sleeping_quiet_at run n i) ih pending
        | stop | receive =>
          obtain ⟨_,effect⟩ := move
          rw [effect] at pending ⊢
          exact ih pending
        | send =>
          obtain ⟨_,_,_,front,effect⟩ := move
          rw [effect] at pending ⊢
          exact ih (front ▸ List.mem_cons_of_mem _ pending)
        | internal j x =>
          cases x
          have empty := move.2.2.2.2.1
          exact new_staged_test_uses_basic move pending (by simp [empty])

/-- A physical Test departs on a Basic port at the actual send prestate. -/
theorem sent_test_uses_basic (run : r.IsExecution (network G)) {n e l f t}
    (sent : r.events.get? n = some (.send e (.test l f),t)) :
    (r.stateAt n (.inl (G.source e))).status e = .basic :=
  queued_test_uses_basic run n (sent_packet_in_outbox run sent)



omit [DecidableEq Node] in
private theorem local_nontransport_inbox_test_count_le {i : Node} {s t : State Port}
    {a : Action Node Port} (move : localStep G i s a t) (p : Port)
    (notReceive : ∀ e m, a ≠ .receive e m) :
    (portPayloads p t.inbox).countP testPacket ≤ (portPayloads p s.inbox).countP testPacket := by
  cases a with
  | respond _ x => exact x.elim
  | receive e m => exact (notReceive e m rfl).elim
  | stop => obtain ⟨_,rfl⟩ := move; exact le_rfl
  | send => obtain ⟨_,_,_,_,rfl⟩ := move; exact le_rfl
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact le_rfl
    · rw [wake_inbox]
  | internal j x =>
    cases x
    obtain ⟨here,_,_,nonempty,_,rfl⟩ := move
    subst j
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons item tail =>
      obtain ⟨q,packet⟩ := item
      simp only [handle,head]
      rcases dispatch_inbox_shape (G.incident i) G.weight {s with inbox := tail} q packet with same | rotated
      · rw [same]
        by_cases equal : q = p <;> simp [portPayloads,equal,List.countP_cons]
      · rw [rotated]
        by_cases equal : q = p <;> simp [portPayloads,equal,List.countP_cons,List.countP_append,Nat.add_comm]

omit [DecidableEq Node] in
private theorem local_nontransport_outbox_test_count_le {i : Node} {s t : State Port}
    {a : Action Node Port} (move : localStep G i s a t) (p : Port) (nonbasic : t.status p ≠ .basic)
    (notSend : ∀ e m, a ≠ .send e m) :
    (portPayloads p t.outbox).countP testPacket ≤ (portPayloads p s.outbox).countP testPacket := by
  cases a with
  | respond _ x => exact x.elim
  | send e m => exact (notSend e m rfl).elim
  | stop | receive => obtain ⟨_,rfl⟩ := move; exact le_rfl
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact le_rfl
    · unfold wake
      split
      · split
        · exact le_rfl
        · rename_i q _
          by_cases equal : q = p <;> simp [emit,select,portPayloads,equal,testPacket]
      · exact le_rfl
  | internal j x =>
    cases x
    have empty := move.2.2.2.2.1
    have zero : (portPayloads p t.outbox).countP testPacket = 0 := by
      apply List.countP_eq_zero.mpr
      intro packet mem isTest
      cases packet <;> simp [testPacket] at isTest
      rename_i l f
      have includes := mem_portPayloads.mp mem
      exact nonbasic (new_staged_test_uses_basic move includes (by simp [empty]))
    rw [zero]
    exact Nat.zero_le _

/-- Once the output direction is non-Basic, a step cannot increase its
total physical pending Test count, including steps that first mark it. -/
theorem test_count_nonincreasing_to_nonbasic {s t : Config Node Port} {a : Action Node Port}
    (step : (network G).step s a t) (p : Port)
    (nonbasic : (t (.inl (G.source p))).status p ≠ .basic) :
    countOn G t p testPacket ≤ countOn G s p testPacket := by
  by_cases sends : ∃ e m, a = .send e m
  · obtain ⟨e,m,rfl⟩ := sends
    simp only [countOn,send_preserves_pending G step]
    exact le_rfl
  by_cases receives : ∃ e m, a = .receive e m
  · obtain ⟨e,m,rfl⟩ := receives
    simp only [countOn,receive_preserves_pending G step]
    exact le_rfl
  have notSend : ∀ e m, a ≠ .send e m := fun e m eq => sends ⟨e,m,eq⟩
  have notReceive : ∀ e m, a ≠ .receive e m := fun e m eq => receives ⟨e,m,eq⟩
  have received : (portPayloads (G.reverse p) (t (.inl (G.target p))).inbox).countP testPacket ≤
      (portPayloads (G.reverse p) (s (.inl (G.target p))).inbox).countP testPacket := by
    have part : Participates (process G (G.target p)) (s (.inl (G.target p))) a (t (.inl (G.target p))) :=
      step.2 (.inl (G.target p))
    unfold Participates at part
    split at part
    · rw [part]
    · exact local_nontransport_inbox_test_count_le part (G.reverse p) notReceive
  have staged : (portPayloads p (t (.inl (G.source p))).outbox).countP testPacket ≤
      (portPayloads p (s (.inl (G.source p))).outbox).countP testPacket := by
    have part : Participates (process G (G.source p)) (s (.inl (G.source p))) a (t (.inl (G.source p))) :=
      step.2 (.inl (G.source p))
    unfold Participates at part
    split at part
    · rw [part]
    · exact local_nontransport_outbox_test_count_le part p nonbasic notSend
  simp only [countOn,pendingOn,List.countP_append,wire_other_step G step notSend notReceive]
  omega

omit [DecidableEq Node] in
/-- A single valid probe-count state bounds each physical Test count.
A Rejected sender's Test contributes to the reverse-port count instead. -/
theorem pending_test_count_of_probe_invariant {s : Config Node Port}
    (count : ProbeMessageInvariant G s) (p : Port) : countOn G s p testPacket ≤ 1 := by
  by_cases rejected : (s (.inl (G.source p))).status p = .rejected
  · have reverseCount := count (G.reverse p)
    unfold probeMessages at reverseCount
    rw [G.reverse_reverse,G.target_reverse,ite_eq_left rejected] at reverseCount
    by_cases live : (s (.inl (G.source (G.reverse p)))).testing = some (G.reverse p) <;>
      simp only [live,ite_true,ite_false] at reverseCount <;> omega
  · have forwardCount := count p
    unfold probeMessages at forwardCount
    rw [ite_eq_right rejected] at forwardCount
    by_cases live : (s (.inl (G.source p))).testing = some p <;>
      simp only [live,ite_true,ite_false] at forwardCount <;> omega

/-- Even when the logical accounting ignores a Test on Rejected at the
source slot, the physical traffic contains at most one Test on that port. -/
theorem pending_test_count_at_most_one (_run : r.IsExecution (network G)) (n : Nat)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) (p : Port) :
    countOn G (r.stateAt n) p testPacket ≤ 1 :=
  pending_test_count_of_probe_invariant (counts n le_rfl) p


/-- When a Test physically departs, no earlier Test on that direction is
still waiting in the physical wire or the destination inbox. -/
theorem test_send_excludes_earlier_pending_test (run : r.IsExecution (network G))
    {n p l f t} (sent : r.events.get? n = some (.send p (.test l f),t))
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    (wirePackets (r.stateAt n) p).countP testPacket = 0 ∧
      (portPayloads (G.reverse p) (r.stateAt n (.inl (G.target p))).inbox).countP testPacket = 0 := by
  have one := pending_test_count_at_most_one run n counts p
  have fresh := sent_packet_in_outbox run sent
  have localCount : 0 < (portPayloads p (r.stateAt n (.inl (G.source p))).outbox).countP testPacket :=
    List.countP_pos_iff.mpr ⟨.test l f, mem_portPayloads.mpr fresh,rfl⟩
  simp only [countOn,pendingOn,List.countP_append] at one
  omega


/-- The most recent Test has a wire window followed by a continuous
destination inbox window, including any deferrals. -/
theorem buffered_test_has_exact_residence (run : r.IsExecution (network G))
    {n i p l f} (mem : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ j < n, ∃ d < n, j < d ∧ ∃ u t,
      r.events.get? j = some (.send (G.reverse p) (.test l f),u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.test l f),t) ∧
      (∀ k, j < k → k ≤ d → Packet.test l f ∈ wirePackets (r.stateAt k) (G.reverse p)) ∧
      (∀ k, d < k → k ≤ n → (p,Packet.test l f) ∈ (r.stateAt k (.inl i)).inbox) ∧
      ∀ k, j < k → k ≤ n → ∀ level tag v,
        r.events.get? k ≠ some (.send (G.reverse p) (.test level tag),v) := by
  obtain ⟨owner,d,deliveredEarlier,t,received,inbox⟩ := inbox_packet_has_receive_window run n mem
  obtain ⟨j,before,u,sent,wire⟩ := receive_has_wire_residence run received
  have residence (k : Nat) (start : j < k) (finish : k ≤ n) :
      Packet.test l f ∈ wirePackets (r.stateAt k) (G.reverse p) ∨
        (p,Packet.test l f) ∈ (r.stateAt k (.inl i)).inbox := by
    rcases le_or_gt k d with prior | after
    · exact Or.inl (wire k start prior)
    · exact Or.inr (inbox k after finish)
  refine ⟨j,before.trans deliveredEarlier,d,deliveredEarlier,before,u,t,sent,received,wire,inbox,?_⟩
  intro k start finish level tag v laterSend
  obtain ⟨emptyWire,emptyInbox⟩ := test_send_excludes_earlier_pending_test run laterSend
    (fun h earlier => counts h (earlier.trans finish))
  rcases residence k start finish with onWire | buffered
  · exact (List.countP_eq_zero.mp emptyWire _ onWire) rfl
  · have onPort : Packet.test l f ∈
        portPayloads (G.reverse (G.reverse p)) (r.stateAt k (.inl (G.target (G.reverse p)))).inbox := by
      rw [G.reverse_reverse,G.target_reverse,owner]
      exact mem_portPayloads.mpr buffered
    exact (List.countP_eq_zero.mp emptyInbox _ onPort) rfl

/-- The buffered Test came from the most recent physical Test send on its
wire. Its payload stays either on the wire or in the destination inbox
throughout the interval, including deferrals. -/
theorem buffered_test_has_latest_physical_send (run : r.IsExecution (network G))
    {n i p l f} (mem : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ j < n, ∃ d < n, j < d ∧ ∃ u t,
      r.events.get? j = some (.send (G.reverse p) (.test l f),u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.test l f),t) ∧
      (∀ k, j < k → k ≤ n → Packet.test l f ∈ wirePackets (r.stateAt k) (G.reverse p) ∨
        (p,Packet.test l f) ∈ (r.stateAt k (.inl i)).inbox) ∧
      ∀ k, j < k → k ≤ n → ∀ level tag v,
        r.events.get? k ≠ some (.send (G.reverse p) (.test level tag),v) := by
  obtain ⟨j,before,d,delivered,order,u,t,sent,received,wire,inbox,latest⟩ :=
    buffered_test_has_exact_residence run mem counts
  refine ⟨j,before,d,delivered,order,u,t,sent,received,?_,latest⟩
  intro k start finish
  rcases le_or_gt k d with prior | after
  · exact Or.inl (wire k start prior)
  · exact Or.inr (inbox k after finish)

/-- A buffered Test's matched occurrence occupies the live probe slot
through transport while its sender's port is unrejected. In those states
the counted reply queue contributes zero to the same probe. -/
theorem buffered_test_holds_slot_while_unrejected (run : r.IsExecution (network G))
    {n i p l f} (mem : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ j < n, ∃ u, r.events.get? j = some (.send (G.reverse p) (.test l f),u) ∧
      ∀ k, j < k → k ≤ n →
        let e := G.reverse p
        let s := r.stateAt k
        (s (.inl (G.source e))).status e ≠ .rejected →
        (s (.inl (G.source e))).testing = some e ∧ countOn G s p testReply = 0 := by
  obtain ⟨owner,_,_,_,_⟩ := inbox_packet_has_receive run n mem
  obtain ⟨j,before,_,_,_,u,_,sent,_,residence,_⟩ := buffered_test_has_latest_physical_send run mem counts
  refine ⟨j,before,u,sent,?_⟩
  intro k start finish e s unrejected
  have found : Packet.test l f ∈ pendingOn G s e := by
    unfold pendingOn
    rcases residence k start finish with wire | inbox
    · exact List.mem_append_left _ (List.mem_append_right _ wire)
    · have atPort : Packet.test l f ∈ portPayloads (G.reverse e) (s (.inl (G.target e))).inbox := by
        dsimp only [e]
        rw [G.reverse_reverse,G.target_reverse,owner]
        exact mem_portPayloads.mpr inbox
      exact List.mem_append_left _ (List.mem_append_left _ atPort)
  have positive : 0 < countOn G s e testPacket := List.countP_pos_iff.mpr ⟨_,found,rfl⟩
  have count := counts k finish e
  change probeMessages G s e = _ at count
  rw [probeMessages,ite_eq_right unrejected] at count
  have back : G.reverse e = p := G.reverse_reverse p
  rw [back] at count
  by_cases live : (s (.inl (G.source e))).testing = some e
  · rw [ite_eq_left live] at count
    exact ⟨live,by omega⟩
  · rw [ite_eq_right live] at count
    omega


end DistributedAlgorithms.GHS.Protocol


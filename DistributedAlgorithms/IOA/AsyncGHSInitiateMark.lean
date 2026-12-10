import DistributedAlgorithms.IOA.AsyncGHSInitiateOrigin
import DistributedAlgorithms.IOA.AsyncGHSRejectStatus

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

omit [DecidableEq Port] in
theorem relay_report_keeps_status (s : State Port) : (relayReport s).status = s.status := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
theorem probe_keeps_status (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).status = s.status := by
  unfold probe
  split
  · exact relay_report_keeps_status _
  · rfl

private theorem initiate_generation_branch_or_announcement
    {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {packet : Packet} {l f : Nat} {m : Mode}
    (cause : InitiateOrigin ports w s p packet e l f m) :
    (dispatch ports w s p packet).status e = .branch ∨
      ∃ k, p = e ∧ packet = .connect k ∧
        let woken := wake ports w s
        woken.level ≤ k ∧ woken.status e ≠ .basic ∧
        (dispatch ports w s p packet).status e = woken.status e := by
  cases cause with
  | forward _ branch _ =>
    left
    unfold dispatch receiveInitiate
    dsimp only
    split
    · rw [probe_keeps_status]
      exact branch
    · exact branch
  | absorb lower core =>
    left
    unfold dispatch receiveConnect
    dsimp only
    rw [ite_eq_left lower]
    split
    · simp [select]
    · split <;> simp [emit,select]
  | announce ready marked =>
    refine Or.inr ⟨_,rfl,rfl,ready,marked,?_⟩
    unfold dispatch receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready), ite_eq_right marked]
    rfl

theorem initiate_generation_marks_port {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {packet : Packet} {l f : Nat} {m : Mode}
    (cause : InitiateOrigin ports w s p packet e l f m) :
    (dispatch ports w s p packet).status e ≠ .basic := by
  obtain marked | ⟨_,_,_,_,marked,after⟩ := initiate_generation_branch_or_announcement cause
  · simp [marked]
  · rwa [after]

variable [DecidableEq Node] {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

theorem queued_initiate_uses_nonbasic_port (run : r.IsExecution (network G)) (n : Nat)
    {i e l f m} (queued : (e, .initiate l f m) ∈ (r.stateAt n (.inl i)).outbox) :
    (r.stateAt n (.inl i)).status e ≠ .basic := by
  obtain ⟨j, earlier, t, p, packet, tail, event, head, origin⟩ :=
    queued_initiate_has_origin run n queued
  have marked : (t (.inl i)).status e ≠ .basic := by
    rw [service_head_effect run.2 event head]
    exact initiate_generation_marks_port origin
  have after : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  exact nonbasic_persists run.2 earlier (after.symm ▸ marked)

/-- Physical Initiate sends can use only a direction whose source has
already left Basic. The mark persists thereafter. -/
theorem sent_initiate_uses_nonbasic_port (run : r.IsExecution (network G))
    {n e l f m t} (sent : r.events.get? n = some (.send e (.initiate l f m),t)) :
    portStatus G (r.stateAt n) e ≠ .basic :=
  queued_initiate_uses_nonbasic_port run n (sent_packet_in_outbox run sent)

theorem inbox_initiate_has_remote_nonbasic (run : r.IsExecution (network G))
    {n i p l f m} (mem : (p,Packet.initiate l f m) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ (r.stateAt n (.inl (G.target p))).status (G.reverse p) ≠ .basic := by
  obtain ⟨owner, j, earlier, t, received⟩ := inbox_packet_has_receive run n mem
  obtain ⟨k, before, u, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  have marked := nonbasic_persists run.2 (before.trans earlier).le
    (sent_initiate_uses_nonbasic_port run sent)
  refine ⟨owner, ?_⟩
  rw [← G.source_reverse p]
  exact marked

omit [DecidableEq Node] [DecidableEq Port] in
private theorem relay_keeps_parent (s : State Port) : (relayReport s).parent = s.parent := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Node] [DecidableEq Port] in
private theorem probe_keeps_parent (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).parent = s.parent := by
  unfold probe
  split
  · exact relay_keeps_parent _
  · rfl

omit [DecidableEq Node] in
private theorem wake_keeps_parent (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).parent = s.parent := by
  unfold wake
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Node] in
private theorem follow_keeps_parent (s : State Port) : (followBest s).parent = s.parent := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

omit [DecidableEq Node] in
private theorem dispatch_parent_cases (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (packet : Packet) (e : Port)
    (parent : (dispatch ports w s p packet).parent = some e) :
    s.parent = some e ∨ (p = e ∧ ∃ l f m, packet = .initiate l f m) := by
  cases packet with
  | connect l =>
    left
    change (receiveConnect ports w s p l).parent = some e at parent
    unfold receiveConnect at parent
    dsimp only at parent
    have awake : (wake ports w s).parent = some e := by
      split at parent
      · split at parent
        · exact parent
        · split at parent <;> exact parent
      · split at parent <;> exact parent
    exact (wake_keeps_parent _ _ _).symm.trans awake
  | initiate l f m =>
    right
    unfold dispatch receiveInitiate at parent
    dsimp only at parent
    split at parent
    · rw [probe_keeps_parent] at parent
      exact ⟨Option.some.inj parent,l,f,m,rfl⟩
    · exact ⟨Option.some.inj parent,l,f,m,rfl⟩
  | test l f =>
    left
    change (receiveTest ports w s p l f).parent = some e at parent
    unfold receiveTest at parent
    dsimp only at parent
    have awake : (wake ports w s).parent = some e := by
      split at parent
      · exact parent
      · split at parent
        · exact parent
        · split at parent
          · rw [probe_keeps_parent] at parent
            unfold rejectBasic at parent
            split at parent <;> exact parent
          · change (rejectBasic (wake ports w s) p).parent = some e at parent
            unfold rejectBasic at parent
            split at parent <;> exact parent
    exact (wake_keeps_parent _ _ _).symm.trans awake
  | accept =>
    left
    change (relayReport (updateBest {s with testing := none} p (some (w p)))).parent =
      some e at parent
    rw [relay_keeps_parent] at parent
    unfold updateBest at parent
    split at parent <;> exact parent
  | reject =>
    left
    change (probe ports w (rejectBasic s p)).parent = some e at parent
    rw [probe_keeps_parent] at parent
    unfold rejectBasic at parent
    split at parent <;> exact parent
  | report v =>
    left
    change (receiveReport s p v).parent = some e at parent
    unfold receiveReport at parent
    split at parent
    · rw [relay_keeps_parent] at parent
      unfold updateBest at parent
      split at parent <;> exact parent
    · split at parent
      · exact parent
      · split at parent
        · rw [follow_keeps_parent] at parent
          exact parent
        · split at parent <;> exact parent
  | changeRoot =>
    exact Or.inl ((follow_keeps_parent s).symm.trans parent)

omit [DecidableEq Node] in
private theorem local_parent_cases {i : Node} {s t : State Port} {a : Action Node Port}
    {e : Port} (step : localStep G i s a t) (parent : t.parent = some e) :
    s.parent = some e ∨ ∃ l f m tail, a = .internal i () ∧
      s.inbox = (e,.initiate l f m) :: tail := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput at parent
    split at parent
    · exact Or.inl parent
    · exact Or.inl ((wake_keeps_parent _ _ _).symm.trans parent)
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl parent
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact Or.inl parent
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,_,_,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact Or.inl (by simpa only [handle,head] using parent)
    | cons entry tail =>
      obtain ⟨p,packet⟩ := entry
      simp only [handle,head] at parent
      rcases dispatch_parent_cases _ _ {s with inbox := tail} p packet e parent with
        old | ⟨rfl,l,f,m,rfl⟩
      · exact Or.inl old
      · exact Or.inr ⟨l,f,m,tail,rfl,rfl⟩

/-- A current parent port was the input port of an actual earlier
Initiate service at this endpoint. -/
theorem parent_port_has_earlier_initiate (run : r.IsExecution (network G)) (n : Nat)
    {i p} (parent : (r.stateAt n (.inl i)).parent = some p) :
    ∃ j < n, ∃ t l f m tail, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (p,.initiate l f m) :: tail := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initial] at parent
  | succ k ih =>
    have retained (old : (r.stateAt k (.inl i)).parent = some p) :
        ∃ j < k+1, ∃ t l f m tail, r.events.get? j = some (.internal i (),t) ∧
          (r.stateAt j (.inl i)).inbox = (p,.initiate l f m) :: tail := by
      obtain ⟨j,before,witness⟩ := ih old
      exact ⟨j,before.trans (Nat.lt_succ_self k),witness⟩
    cases event : r.events.get? k with
    | none =>
      exact retained (by simpa only [Path.stateAt,event] using parent)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 k a t event).2 (.inl i)
      have current : (t (.inl i)).parent = some p := by
        simpa only [Path.stateAt,event] using parent
      unfold Participates at part
      split at part
      · exact retained (part ▸ current)
      · rcases local_parent_cases part current with previous | ⟨l,f,m,tail,rfl,head⟩
        · exact retained previous
        · exact ⟨k,Nat.lt_succ_self k,t,l,f,m,tail,event,head⟩

/-- If a process has a parent port, that port is local and its reverse
direction at the parent is already non-Basic. -/
theorem parent_port_has_remote_nonbasic (run : r.IsExecution (network G)) (n : Nat)
    {i p} (parent : (r.stateAt n (.inl i)).parent = some p) :
    G.source p = i ∧ (r.stateAt n (.inl (G.target p))).status (G.reverse p) ≠ .basic := by
  obtain ⟨j,before,_,_,_,_,_,_,head⟩ := parent_port_has_earlier_initiate run n parent
  obtain ⟨owner,marked⟩ := inbox_initiate_has_remote_nonbasic run
    (head ▸ List.mem_cons_self ..)
  exact ⟨owner,nonbasic_persists run.2 before.le marked⟩

/-- A sent Initiate whose direction is still Rejected at a later observation
came from a successor announcement on a woken Rejected port. -/
theorem initiate_on_port_later_rejected_has_announcement (run : r.IsExecution (network G))
    {n observe e l f m t} (sent : r.events.get? n = some (.send e (.initiate l f m),t))
    (before : n ≤ observe) (rejected : (r.stateAt observe (.inl (G.source e))).status e = .rejected) :
    ∃ j < n, ∃ u k tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e,.connect k) :: tail ∧
      let woken := wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail}
      woken.level ≤ k ∧ woken.status e = .rejected := by
  obtain ⟨j,prior,u,p,packet,tail,event,head,cause⟩ := sent_initiate_has_origin run sent
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have stays : (u (.inl (G.source e))).status e ≠ .branch := by
    intro marked
    have observed := branch_persists run.2 (show j+1 ≤ observe from prior.trans_le before) (post.symm ▸ marked)
    unfold HasBranch at observed
    rw [rejected] at observed
    cases observed
  have effect := service_head_effect run.2 event head
  obtain marked | ⟨k,same,rfl,guard,nonbasic,status⟩ := initiate_generation_branch_or_announcement cause
  · exact (stays ((congrArg (fun s : State Port => s.status e) effect).trans marked)).elim
  · subst p
    refine ⟨j,prior,u,k,tail,event,head,guard,?_⟩
    have actual := (congrArg (fun s : State Port => s.status e) effect).trans status
    cases mark : (wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail}).status e
    · exact (nonbasic mark).elim
    · exact (stays (actual.trans mark)).elim
    · rfl


end DistributedAlgorithms.GHS.Protocol


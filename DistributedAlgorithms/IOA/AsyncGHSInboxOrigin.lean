import DistributedAlgorithms.IOA.AsyncGHSConnectOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

@[simp] theorem wake_inbox (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).inbox = s.inbox := by
  unfold wake
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
@[simp] private theorem relay_inbox (s : State Port) : (relayReport s).inbox = s.inbox := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
@[simp] theorem probe_inbox (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).inbox = s.inbox := by
  unfold probe
  split
  · simp
  · rfl

omit [DecidableEq Port] in
@[simp] private theorem best_inbox (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).inbox = s.inbox := by
  unfold updateBest
  split <;> rfl

@[simp] private theorem follow_inbox (s : State Port) : (followBest s).inbox = s.inbox := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

@[simp] private theorem reject_inbox (s : State Port) (p : Port) :
    (rejectBasic s p).inbox = s.inbox := by
  unfold rejectBasic
  split <;> rfl

/-- Serving an inbox head leaves the tail in order. The only possible
addition is deferral of that same packet to the end. -/
theorem dispatch_inbox_shape (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (m : Packet) :
    (dispatch ports w s p m).inbox = s.inbox ∨
      (dispatch ports w s p m).inbox = s.inbox ++ [(p,m)] := by
  cases m with
  | connect level =>
    change (receiveConnect ports w s p level).inbox = s.inbox ∨
      (receiveConnect ports w s p level).inbox = s.inbox ++ [(p,.connect level)]
    unfold receiveConnect
    dsimp only
    split
    · split
      · exact Or.inl (by simp [select])
      · split <;> exact Or.inl (by simp [emit,select])
    · split
      · exact Or.inr (by simp [defer])
      · exact Or.inl (by simp [emit])
  | initiate level core mode =>
    change (receiveInitiate ports w s p level core mode).inbox = s.inbox ∨
      (receiveInitiate ports w s p level core mode).inbox = s.inbox ++ [(p,.initiate level core mode)]
    unfold receiveInitiate
    dsimp only
    split <;> exact Or.inl (by simp)
  | test level core =>
    change (receiveTest ports w s p level core).inbox = s.inbox ∨
      (receiveTest ports w s p level core).inbox = s.inbox ++ [(p,.test level core)]
    unfold receiveTest
    dsimp only
    split
    · exact Or.inr (by simp [defer])
    · split
      · exact Or.inl (by simp [emit])
      · split
        · exact Or.inl (by simp)
        · exact Or.inl (by simp [emit])
  | accept => exact Or.inl (by simp [dispatch])
  | reject => exact Or.inl (by simp [dispatch])
  | report weight =>
    change (receiveReport s p weight).inbox = s.inbox ∨
      (receiveReport s p weight).inbox = s.inbox ++ [(p,.report weight)]
    unfold receiveReport
    split
    · exact Or.inl (by simp)
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inl (by simp)
        · split <;> exact Or.inl rfl
  | changeRoot => exact Or.inl (by simp [dispatch])

theorem dispatch_inbox_prefix (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (m : Packet) : s.inbox <+: (dispatch ports w s p m).inbox := by
  rcases dispatch_inbox_shape ports w s p m with same | deferred
  · rw [same]
  · rw [deferred]
    exact List.prefix_append ..

private theorem dispatch_inbox_origin (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (m : Packet) (e : Port) (payload : Packet)
    (mem : (e, payload) ∈ (dispatch ports w s p m).inbox) :
    (e, payload) ∈ s.inbox ∨ (e, payload) = (p, m) := by
  rcases dispatch_inbox_shape ports w s p m with same | deferred
  · exact Or.inl (same ▸ mem)
  · simpa only [deferred,List.mem_append,List.mem_singleton] using mem

theorem handle_retains_inbox_origin (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (payload : Packet) (mem : (p, payload) ∈ (handle ports w s).inbox) :
    (p, payload) ∈ s.inbox := by
  cases old : s.inbox with
  | nil => simp [handle, old] at mem
  | cons head tail =>
    obtain ⟨e,m⟩ := head
    have fromDispatch : (p, payload) ∈
        (dispatch ports w {s with inbox := tail} e m).inbox := by
      simpa only [handle, old] using mem
    simpa only [old, List.mem_cons, or_comm] using
      dispatch_inbox_origin ports w {s with inbox := tail} e m p payload fromDispatch

variable {G : Links Node Port}

private theorem wakeInput_inbox (i : Node) (s : State Port) :
    (wakeInput G i s).inbox = s.inbox := by
  unfold wakeInput
  split
  · rfl
  · exact wake_inbox _ _ _

private theorem local_inbox_origin {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) {p payload} (mem : (p, payload) ∈ t.inbox) :
    (p, payload) ∈ s.inbox ∨
      ∃ e, a = .receive e payload ∧ p = G.reverse e ∧ G.target e = i := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_, rfl⟩ := step
    exact Or.inl (wakeInput_inbox i s ▸ mem)
  | stop j =>
    obtain ⟨_, rfl⟩ := step
    exact Or.inl mem
  | send e m =>
    obtain ⟨_, _, _, _, rfl⟩ := step
    exact Or.inl mem
  | internal j x =>
    cases x
    obtain ⟨_, _, _, _, _, rfl⟩ := step
    exact Or.inl (handle_retains_inbox_origin _ _ _ _ _ mem)
  | receive e m =>
    obtain ⟨here, rfl⟩ := step
    rcases List.mem_append.mp mem with prior | new
    · exact Or.inl prior
    · obtain ⟨port, packet⟩ := Prod.mk.inj (List.mem_singleton.mp new)
      exact Or.inr ⟨e, by rw [packet], port, here⟩

variable [DecidableEq Node]

/-- A buffered packet has a prior delivery and continuous inbox residence
from that delivery through observation, even if a handler defers it. -/
theorem inbox_packet_has_receive_window {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i p payload}
    (mem : (p, payload) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ ∃ k < n, ∃ t,
      r.events.get? k = some (.receive (G.reverse p) payload, t) ∧
      ∀ j, k < j → j ≤ n → (p,payload) ∈ (r.stateAt j (.inl i)).inbox := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt, init, initial] at mem
  | succ n ih =>
    have extend (old : (p, payload) ∈ (r.stateAt n (.inl i)).inbox) :
        G.source p = i ∧ ∃ k < n + 1, ∃ t,
          r.events.get? k = some (.receive (G.reverse p) payload, t) ∧
          ∀ j, k < j → j ≤ n+1 → (p,payload) ∈ (r.stateAt j (.inl i)).inbox := by
      obtain ⟨here, k, earlier, t, received,window⟩ := ih old
      refine ⟨here, k, earlier.trans (Nat.lt_succ_self _), t, received,?_⟩
      intro j start bound
      rcases bound.eq_or_lt with rfl | prior
      · exact mem
      · exact window j start (Nat.lt_succ_iff.mp prior)
    cases event : r.events.get? n with
    | none => exact extend (by simpa only [Path.stateAt, event] using mem)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
        (run.2 _ _ _ event).2 (.inl i)
      have later : (p, payload) ∈ (t (.inl i)).inbox := by
        simpa only [Path.stateAt, event] using mem
      unfold Participates at part
      split at part
      · exact extend (part ▸ later)
      · rcases local_inbox_origin part later with older | ⟨e, rfl, rfl, here⟩
        · exact extend older
        · refine ⟨(G.source_reverse e).trans here, n, Nat.lt_succ_self _, t, ?_⟩
          refine ⟨?_,?_⟩
          · simpa only [G.reverse_reverse] using event
          · intro j after bound
            have eq : j = n+1 := by omega
            subst j
            exact mem

/-- Every buffered packet has a prior network delivery at the reverse port. -/
theorem inbox_packet_has_receive {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i p payload}
    (mem : (p, payload) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ ∃ k < n, ∃ t, r.events.get? k = some (.receive (G.reverse p) payload,t) := by
  obtain ⟨owner,k,before,t,event,_⟩ := inbox_packet_has_receive_window run n mem
  exact ⟨owner,k,before,t,event⟩


/-- The sender's branch marker remains present when a Connect is queued or
rotated at the receiver. -/
theorem inbox_connect_has_remote_branch {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i p l}
    (mem : (p, .connect l) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ HasBranch (r.stateAt n) (G.target p) (G.reverse p) := by
  obtain ⟨here, k, earlier, t, received⟩ := inbox_packet_has_receive run n mem
  have remote : HasBranch (r.stateAt k) (G.target p) (G.reverse p) := by
    simpa only [G.source_reverse] using received_connect_has_remote_branch run received
  exact ⟨here, branch_persists run.2 earlier.le remote⟩

/-- Servicing a lower-level Connect adds a reciprocal branch marker. The
sender's marker is already present before this service event. -/
theorem serviced_lower_connect_marks_both {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p l t tail}
    (action : r.events.get? n = some (.internal i (), t))
    (front : (r.stateAt n (.inl i)).inbox = (p, .connect l) :: tail)
    (lower : l < (wake (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail}).level) :
    G.source p = i ∧ HasBranch (r.stateAt n) (G.target p) (G.reverse p) ∧
      HasBranch t i p ∧ HasBranch t (G.target p) (G.reverse p) := by
  have already := inbox_connect_has_remote_branch run n
    (front ▸ List.mem_cons_self (a := (p, Packet.connect l)) (l := tail))
  have actual := run.2 _ _ _ action
  have part : Participates (process G i) (r.stateAt n (.inl i))
      (.internal i ()) (t (.inl i)) := actual.2 (.inl i)
  have localMove : localStep G i (r.stateAt n (.inl i))
      (.internal i ()) (t (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control] using part
  refine ⟨already.1, already.2, ?_, network_keeps_branch actual already.2⟩
  obtain ⟨_, _, _, _, _, processed⟩ := localMove
  change (t (.inl i)).status p = .branch
  rw [processed]
  unfold handle
  rw [front]
  change (receiveConnect (G.incident i) G.weight
    {r.stateAt n (.inl i) with inbox := tail} p l).status p = .branch
  unfold receiveConnect
  dsimp only
  rw [ite_eq_left lower]
  split
  · simp [select]
  · split <;> simp [emit, select]


end DistributedAlgorithms.GHS.Protocol


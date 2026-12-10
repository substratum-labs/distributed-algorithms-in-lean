import DistributedAlgorithms.IOA.AsyncGHSConnectOnce
import DistributedAlgorithms.IOA.AsyncGHSConnectDelivery

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

private def connectAt (p : Port) : Port × Packet → Bool
  | (e, .connect _) => decide (e = p)
  | _ => false

private theorem connectAt_matches {p : Port} {entry : Port × Packet}
    (matched : connectAt p entry = true) : ∃ l, entry = (p,Packet.connect l) := by
  obtain ⟨e,m⟩ := entry
  cases m <;> simp_all [connectAt]

private theorem count_handler_le (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (m : Packet) (q : Port) :
    ((dispatch ports w s p m).inbox.countP (connectAt q)) ≤
      (((p,m) :: s.inbox).countP (connectAt q)) := by
  rcases dispatch_inbox_shape ports w s p m with same | requeued
  · rw [same,List.countP_cons]
    omega
  · simp only [requeued,List.countP_append,List.countP_cons,List.countP_nil]
    omega

variable {G : Links Node Port}

private theorem local_count_le_except_receive {i : Node} {s t : State Port} {a : Action Node Port}
    {p : Port} (step : localStep G i s a t) (notConnect : ∀ l, a ≠ .receive (G.reverse p) (.connect l)) :
    t.inbox.countP (connectAt p) ≤ s.inbox.countP (connectAt p) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact le_rfl
    · rw [wake_inbox]
  | stop =>
    obtain ⟨_,rfl⟩ := step
    exact le_rfl
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact le_rfl
  | internal j x =>
    cases x
    obtain ⟨here,_,_,nonempty,_,rfl⟩ := step
    subst j
    cases shape : s.inbox with
    | nil => exact (nonempty shape).elim
    | cons entry tail =>
      obtain ⟨q,m⟩ := entry
      simp only [handle,shape]
      exact count_handler_le _ _ {s with inbox := tail} q m p
  | receive e m =>
    obtain ⟨_,rfl⟩ := step
    have notSame : connectAt p (G.reverse e,m) = false := by
      cases hit : connectAt p (G.reverse e,m)
      · rfl
      · obtain ⟨l,eq⟩ := connectAt_matches hit
        obtain ⟨ports,rfl⟩ := Prod.mk.inj eq
        have reverse : e = G.reverse p := by rw [← ports,G.reverse_reverse]
        exact (notConnect l (by rw [reverse])).elim
    simp [List.countP_append,notSame]

variable [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}

private theorem connect_count_empty_before_receive (run : r.IsExecution (network G))
    {n i p l t} (event : r.events.get? n = some (.receive (G.reverse p) (.connect l),t)) :
    (r.stateAt n (.inl i)).inbox.countP (connectAt p) = 0 := by
  apply List.countP_eq_zero.mpr
  intro entry mem matched
  obtain ⟨k,rfl⟩ := connectAt_matches matched
  obtain ⟨_,j,before,u,earlier⟩ := inbox_packet_has_receive run n mem
  exact (Nat.ne_of_lt before) (connect_receive_index_unique run earlier event)

private theorem connect_inbox_count_at_most_one (run : r.IsExecution (network G)) (n : Nat)
    (i : Node) (p : Port) : (r.stateAt n (.inl i)).inbox.countP (connectAt p) ≤ 1 := by
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,initialized,initial]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 k a t event).2 (.inl i)
      have next : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      rw [next]
      unfold Participates at part
      split at part
      · rw [part]
        exact ih
      · by_cases specific : ∃ l, a = .receive (G.reverse p) (.connect l)
        · obtain ⟨l,rfl⟩ := specific
          have step : localStep G i (r.stateAt k (.inl i)) (.receive (G.reverse p) (.connect l))
              (t (.inl i)) := part
          obtain ⟨_,after⟩ := step
          rw [after]
          change (((r.stateAt k (.inl i)).inbox ++ [(G.reverse (G.reverse p),Packet.connect l)]).countP
            (connectAt p)) ≤ 1
          simp [List.countP_append,connect_count_empty_before_receive run event,connectAt,G.reverse_reverse]
        · exact (local_count_le_except_receive part (fun l eq => specific ⟨l,eq⟩)).trans ih

private theorem completed_connect_keeps_tail {ports : List Port} {w : Port → Nat}
    {s : State Port} {p : Port} {l : Nat} (completed : CompletedConnect ports w s p l) :
    (receiveConnect ports w s p l).inbox = s.inbox := by
  unfold receiveConnect
  dsimp only
  split
  · split
    · simpa only [select] using (wake_inbox ports w s)
    · split <;> simpa only [emit,select] using (wake_inbox ports w s)
  · rename_i early
    obtain lower | marked := completed
    · exact (early lower).elim
    · rw [ite_eq_right marked]
      simpa only [emit] using (wake_inbox ports w s)

private theorem no_connect_port_after_completion
    (run : r.IsExecution (network G)) {n i p l t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.connect l) :: tail)
    (completed : CompletedConnect (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p l) :
    (t (.inl i)).inbox.countP (connectAt p) = 0 := by
  have count := connect_inbox_count_at_most_one run n i p
  rw [head] at count
  simp only [List.countP_cons,connectAt,decide_true,ite_true] at count
  have drained : tail.countP (connectAt p) = 0 := by omega
  rw [service_head_effect run.2 event head]
  change (receiveConnect (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} p l).inbox.countP
    (connectAt p) = 0
  rw [completed_connect_keeps_tail completed]
  exact drained

/-- A matching Connect can defer repeatedly, but completion removes the only
Connect on that direction permanently. -/
theorem no_connect_after_completion (run : r.IsExecution (network G))
    {j n i p l t tail} (before : j < n) (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.connect l) :: tail)
    (completed : CompletedConnect (G.incident i) G.weight
      {r.stateAt j (.inl i) with inbox := tail} p l) :
    ∀ k, (p,Packet.connect k) ∉ (r.stateAt n (.inl i)).inbox := by
  have drained := no_connect_port_after_completion run event head completed
  obtain ⟨_, delivery, prior, u, received⟩ := inbox_packet_has_receive run j
    (head ▸ List.mem_cons_self ..)
  have noReceive (k : Nat) (later : j+1 ≤ k) :
      ∀ l u, r.events.get? k ≠ some (.receive (G.reverse p) (.connect l),u) := by
    intro level after receive'
    have equal := connect_receive_index_unique run received receive'
    omega
  have after : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have noneLater : (r.stateAt n (.inl i)).inbox.countP (connectAt p) = 0 := by
    induction (show j+1 ≤ n from before) with
    | refl => exact after.symm ▸ drained
    | @step k le ih =>
      have old := ih (show j < k from le)
      cases event' : r.events.get? k with
      | none => simpa only [Path.stateAt,event'] using old
      | some hit =>
        obtain ⟨a,v⟩ := hit
        have part : Participates (process G i) (r.stateAt k (.inl i)) a (v (.inl i)) :=
          (run.2 k a v event').2 (.inl i)
        have next : r.stateAt (k+1) = v := by simp only [Path.stateAt,event']
        rw [next]
        unfold Participates at part
        split at part
        · rw [part]
          exact old
        · have notConnect (l : Nat) : a ≠ .receive (G.reverse p) (.connect l) := by
            rintro rfl
            exact noReceive k le l v event'
          exact Nat.eq_zero_of_le_zero ((local_count_le_except_receive part notConnect).trans_eq old)
  intro level mem
  exact (List.countP_eq_zero.mp noneLater _ mem) (by simp [connectAt])

theorem completed_connect_index_unique (run : r.IsExecution (network G))
    {j k i p l l' t u tail rest}
    (first : r.events.get? j = some (.internal i (),t))
    (firstHead : (r.stateAt j (.inl i)).inbox = (p,.connect l) :: tail)
    (firstDone : CompletedConnect (G.incident i) G.weight
      {r.stateAt j (.inl i) with inbox := tail} p l)
    (second : r.events.get? k = some (.internal i (),u))
    (secondHead : (r.stateAt k (.inl i)).inbox = (p,.connect l') :: rest)
    (secondDone : CompletedConnect (G.incident i) G.weight
      {r.stateAt k (.inl i) with inbox := rest} p l') : j = k := by
  rcases lt_trichotomy j k with earlier | same | later
  · exact (no_connect_after_completion run earlier first firstHead firstDone l'
      (secondHead ▸ List.mem_cons_self ..)).elim
  · exact same
  · exact (no_connect_after_completion run later second secondHead secondDone l
      (firstHead ▸ List.mem_cons_self ..)).elim


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSConnectDelivery
import DistributedAlgorithms.IOA.AsyncGHSInitiateOrigin
import DistributedAlgorithms.IOA.AsyncGHSConnectLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Classify the exact handler that staged a physical Initiate. A relay
installs the advertised level, whereas an absorption or announcement
preserves the sender level and obeys the indicated Connect guard. -/
theorem sent_initiate_handler_cases_with_branch (run : r.IsExecution (network G))
    {n e l f m t} (sent : r.events.get? n = some (.send e (.initiate l f m),t)) :
    let i := G.source e
    let level := (r.stateAt n (.inl i)).level
    ∃ j < n, ∃ u, r.events.get? j = some (.internal i (),u) ∧
      (∀ k, j < k → k ≤ n → (e,Packet.initiate l f m) ∈ (r.stateAt k (.inl i)).outbox) ∧
      ((l = level ∧ (r.stateAt j (.inl i)).status e = .branch ∧ ∃ p tail, p ≠ e ∧ (r.stateAt j (.inl i)).inbox = (p,.initiate l f m) :: tail) ∨
        (∃ k tail, (r.stateAt j (.inl i)).inbox = (e,.connect k) :: tail ∧
          let rest : State Port := {r.stateAt j (.inl i) with inbox := tail}
          CompletedConnect (G.incident i) G.weight rest e k ∧
          let woken := wake (G.incident i) G.weight rest
          ((k < woken.level ∧ l = level) ∨ (woken.level ≤ k ∧ l = level + 1 ∧
            f = G.weight e ∧ m = .searching)))) := by
  let i := G.source e
  obtain ⟨j,before,a,u,event,old,window⟩ :=
    staged_packet_has_stable_window run n (sent_packet_in_outbox run sent)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have queued := post ▸ (window (j+1) (Nat.lt_succ_self j) before).1
  let s : State Port := r.stateAt j (.inl i)
  have part : Participates (process G i) s a (u (.inl i)) := (run.2 j a u event).2 (.inl i)
  unfold Participates at part
  split at part
  · have prior : (e,Packet.initiate l f m) ∈ s.outbox := by
      rw [←part]
      exact queued
    exact (old prior).elim
  · have move : localStep G i s a (u (.inl i)) := part
    rcases local_outbox_origin (cause := fun current p packet =>
      InitiateOrigin (G.incident i) G.weight current p packet e l f m)
      (fun _ => wake_no_initiate) (fun _ _ _ => dispatch_initiate_origin) move queued with
      earlier | ⟨p,packet,tail,rfl,head,cause⟩
    · exact (old earlier).elim
    · let rest := {s with inbox := tail}
      have finalLevel := (window n before le_rfl).2.1
      have sleeping : SleepingCore s := sleeping_core_invariant.stateAt run j i
      have zero : s.core = none → s.level = 0 := coreless_level_invariant.stateAt run j i
      have sameLevel (k : Nat) (incoming : s.inbox = (p,.connect k) :: tail) :
          (u (.inl i)).level = s.level := by
        rcases local_level_cases move sleeping zero with same | ⟨q,core,mode,other,_,different⟩
        · exact same
        · rw [incoming] at different
          have impossible := congrArg Prod.snd (List.cons.inj different).1
          cases impossible
      have wakeLevel : (wake (G.incident i) G.weight rest).level = s.level :=
        wake_keeps_level_of_sleep_zero (s := rest) (fun asleep => zero (sleeping asleep))
      refine ⟨j,before,u,event,fun k after untilSend => (window k after untilSend).1,?_⟩
      cases cause with
      | forward _ marked different =>
        have effect := service_head_effect run.2 event head
        have installed := (congrArg State.level effect).trans
          (dispatch_initiate_sets_level (G.incident i) G.weight rest _ _ _ _)
        exact Or.inl ⟨installed.symm.trans finalLevel.symm,marked,_,tail,different.symm,head⟩
      | absorb lower _ =>
        refine Or.inr ⟨_,tail,head,Or.inl lower,Or.inl ⟨lower,?_⟩⟩
        exact wakeLevel.trans ((sameLevel _ head).symm.trans finalLevel.symm)
      | announce ready marked =>
        refine Or.inr ⟨_,tail,head,Or.inr marked,Or.inr ⟨ready,?_,rfl,rfl⟩⟩
        exact congrArg (· + 1) (wakeLevel.trans ((sameLevel _ head).symm.trans finalLevel.symm))

theorem sent_initiate_handler_cases (run : r.IsExecution (network G))
    {n e l f m t} (sent : r.events.get? n = some (.send e (.initiate l f m),t)) :
    let i := G.source e
    let level := (r.stateAt n (.inl i)).level
    ∃ j < n, ∃ u, r.events.get? j = some (.internal i (),u) ∧
      (∀ k, j < k → k ≤ n → (e,Packet.initiate l f m) ∈ (r.stateAt k (.inl i)).outbox) ∧
      ((l = level ∧ ∃ p tail, p ≠ e ∧ (r.stateAt j (.inl i)).inbox = (p,.initiate l f m) :: tail) ∨
        (∃ k tail, (r.stateAt j (.inl i)).inbox = (e,.connect k) :: tail ∧
          let rest : State Port := {r.stateAt j (.inl i) with inbox := tail}
          CompletedConnect (G.incident i) G.weight rest e k ∧
          let woken := wake (G.incident i) G.weight rest
          ((k < woken.level ∧ l = level) ∨ (woken.level ≤ k ∧ l = level + 1 ∧
            f = G.weight e ∧ m = .searching)))) := by
  obtain ⟨j,before,u,event,pending,⟨level,_,source⟩ | connect⟩ :=
    sent_initiate_handler_cases_with_branch run sent
  · exact ⟨j,before,u,event,pending,Or.inl ⟨level,source⟩⟩
  · exact ⟨j,before,u,event,pending,Or.inr connect⟩


/-- Every physically sent Initiate carries either the sender's current
level or its successor. Only the local core announcement uses the successor. -/
theorem sent_initiate_has_sender_level_or_successor (run : r.IsExecution (network G))
    {n e l f m t} (sent : r.events.get? n = some (.send e (.initiate l f m),t)) :
    let level := (r.stateAt n (.inl (G.source e))).level
    l = level ∨ l = level + 1 := by
  have cases := sent_initiate_handler_cases run sent
  dsimp only at cases ⊢
  obtain ⟨_,_,_,_,_,cause⟩ := cases
  rcases cause with ⟨exactLevel,_⟩ | ⟨_,_,_,_,kind⟩
  · exact Or.inl exactLevel
  · exact kind.imp And.right (fun announcement => announcement.2.1)

/-- Any actual level decrease would have to install an Initiate from a
strictly lower-level physical sender observed at its earlier send. -/
theorem level_decrease_has_lower_sender (run : r.IsExecution (network G))
    {n i a t} (event : r.events.get? n = some (a,t))
    (decrease : (t (.inl i)).level < (r.stateAt n (.inl i)).level) :
    ∃ p f m tail, a = .internal i () ∧
      (r.stateAt n (.inl i)).inbox = (p,.initiate (t (.inl i)).level f m) :: tail ∧
      ∃ j < n, ∃ u, r.events.get? j = some (.send (G.reverse p) (.initiate (t (.inl i)).level f m),u) ∧
        (r.stateAt j (.inl (G.target p))).level < (r.stateAt n (.inl i)).level := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
    (run.2 _ _ _ event).2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part] at decrease
    exact (Nat.lt_irrefl _ decrease).elim
  · obtain same | ⟨p,f,m,tail,internal,head⟩ :=
      local_level_cases part (sleeping_core_invariant.stateAt run n i)
        (coreless_level_invariant.stateAt run n i)
    · rw [same] at decrease
      exact (Nat.lt_irrefl _ decrease).elim
    · refine ⟨p,f,m,tail,internal,head,?_⟩
      obtain ⟨_, receivedAt, earlier, z, received⟩ :=
        inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)
      obtain ⟨sendAt, prior, u, sent, _⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
      have level := sent_initiate_has_sender_level_or_successor run sent
      dsimp only at level
      rw [G.source_reverse] at level
      refine ⟨sendAt,prior.trans earlier,u,sent,?_⟩
      rcases level with same | successor <;> omega


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSSleepingQuiet

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem wakeInput_eq_of_awake (G : Links Node Port) {i : Node} {s : State Port}
    (awake : s.phase ≠ .asleep) : wakeInput G i s = s := by
  unfold wakeInput
  split
  · rfl
  · simp [wake,awake]

private theorem outbox_same_or_pop (run : r.IsExecution (network G))
    {i : Node} {j : Nat} {a : Action Node Port} {t : Config Node Port} {p m tail}
    (event : r.events.get? j = some (a,t))
    (head : (r.stateAt j (.inl i)).outbox = (p,m) :: tail) :
    (t (.inl i)).outbox = (p,m) :: tail ∨
      a = .send p m ∧ (t (.inl i)).outbox = tail := by
  have awake : (r.stateAt j (.inl i)).phase ≠ .asleep := by
    intro asleep
    have empty := (sleeping_quiet_at run j i asleep).1
    simp [head] at empty
  have part : Participates (process G i) (r.stateAt j (.inl i)) a (t (.inl i)) :=
    (run.2 j a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact Or.inl (part.symm ▸ head)
  · cases a with
    | invoke l x =>
      cases x
      obtain ⟨_,effect⟩ := part
      have unchanged := wakeInput_eq_of_awake G (i := i) awake
      exact Or.inl ((effect.trans unchanged).symm ▸ head)
    | respond _ x => exact x.elim
    | stop | receive =>
      obtain ⟨_,effect⟩ := part
      exact Or.inl (effect.symm ▸ head)
    | internal l x =>
      cases x
      have empty := part.2.2.2.2.1
      simp [head] at empty
    | send q msg =>
      obtain ⟨_,_,rest,before,effect⟩ := part
      have pair := List.cons.inj (head.symm.trans before)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair.1
      exact Or.inr ⟨rfl,by rw [effect, ←pair.2]⟩

/-- In initialized runs a nonempty outbox stays exactly unchanged
up to the first physical send of the head. -/
theorem exact_outbox_until_send (run : r.IsExecution (network G))
    {i : Node} {first last : Nat} {p m tail} (ordered : first ≤ last)
    (head : (r.stateAt first (.inl i)).outbox = (p,m) :: tail)
    (quiet : ∀ j, first ≤ j → j < last → ¬ ∃ t, r.events.get? j = some (.send p m,t)) :
    (r.stateAt last (.inl i)).outbox = (p,m) :: tail := by
  induction ordered with
  | refl => exact head
  | @step j before ih =>
    have prior := ih (fun k after earlier => quiet k after (Nat.lt_succ_of_lt earlier))
    cases event : r.events.get? j with
    | none => simpa only [Path.stateAt,event] using prior
    | some hit =>
      obtain ⟨a,t⟩ := hit
      simp only [Path.stateAt,event]
      exact (outbox_same_or_pop run event prior).resolve_right
        (fun ⟨same,_⟩ => quiet j before (Nat.lt_succ_self j) ⟨t,same ▸ event⟩)

section Fair

variable [Countable Node] [Countable Port]

private def physicalSendTask (G : Links Node Port) (p : Port) : (tasks G).Task :=
  ⟨.inl (G.source p),.inr ⟨p,rfl⟩⟩

private theorem physical_send_enabled
    {s : Config Node Port} {p : Port} {packet : Packet} {tail}
    (running : (s (.inl (G.source p))).stopped = false)
    (head : (s (.inl (G.source p))).outbox = (p,packet) :: tail) :
    (tasks G).Enabled (physicalSendTask G p) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G))
    (PointToPoint.localTasks (endpoints G) (processTasks G))
    s (.inl (G.source p)) (.inr ⟨p,rfl⟩)).2
  exact ⟨.send p packet,{s (.inl (G.source p)) with outbox := tail},
    ⟨⟨p,rfl⟩,rfl,rfl⟩,rfl,running,tail,head,rfl⟩

/-- The first matching physical send transmits the staged head.
A sender need only remain live before that occurrence. The receive
matches both the payload and its FIFO ordinal. -/
theorem fair_outbox_head_sent_and_received (fair : r.IsFairExecution (tasks G))
    {n : Nat} {p : Port} {packet : Packet} {tail}
    (head : (r.stateAt n (.inl (G.source p))).outbox = (p,packet) :: tail)
    (running : ∀ j, n ≤ j →
      (∀ h, n ≤ h → h < j → ¬ ∃ t, r.events.get? h = some (.send p packet,t)) →
      (r.stateAt j (.inl (G.source p))).stopped = false) :
    ∃ j ≥ n, ∃ t, r.events.get? j = some (.send p packet,t) ∧
      (∀ h, n ≤ h → h < j → ¬ ∃ u, r.events.get? h = some (.send p packet,u)) ∧
      ∃ k > j, ∃ u, r.events.get? k = some (.receive p packet,u) ∧
        (PointToPoint.linkReceived r p k).length = (PointToPoint.linkSent r p j).length := by
  classical
  have sent : ∃ j ≥ n, ∃ t, r.events.get? j = some (.send p packet,t) := by
    by_contra! absent
    rcases fair.2 (physicalSendTask G p) with acts | off
    · obtain ⟨j,later,a,t,hit,member⟩ := acts n
      change (processTasks G (G.source p)).member (.inr ⟨p,rfl⟩) a at member
      cases a with
      | send q m =>
        change ∃ port : {q : Port // G.source q = G.source p},
          (Sum.inr ⟨p,rfl⟩ : Unit ⊕ {q : Port // G.source q = G.source p}) = Sum.inr port ∧
          q = port.val at member
        obtain ⟨port,_,rfl⟩ := member
        have still := exact_outbox_until_send fair.1 later head
          (fun h fromStart _ ⟨u,event⟩ => absent h fromStart u event)
        have part : Participates (process G (G.source p)) (r.stateAt j (.inl (G.source p)))
            (.send port.val m) (t (.inl (G.source p))) := (fair.1.2 j _ t hit).2 (.inl (G.source p))
        have move : localStep G (G.source p) (r.stateAt j (.inl (G.source p)))
            (.send port.val m) (t (.inl (G.source p))) := by
          simpa [Participates,process,PointToPoint.role,PointToPoint.control,port.property] using part
        obtain ⟨_,_,_,current,_⟩ := move
        have same := (List.cons.inj (still.symm.trans current)).1
        have label : (.send port.val m : Action Node Port) = .send p packet := by
          rw [←(Prod.mk.inj same).1,←(Prod.mk.inj same).2]
        exact absent j later t (label ▸ hit)
      | invoke | respond | stop | internal | receive => simp [processTasks] at member
    · obtain ⟨j,later,disabled⟩ := off n
      have still := exact_outbox_until_send fair.1 later head
        (fun h fromStart _ ⟨u,event⟩ => absent h fromStart u event)
      exact disabled (physical_send_enabled
        (running j later (fun h fromStart _ ⟨u,event⟩ => absent h fromStart u event)) still)
  let j := Nat.find sent
  obtain ⟨later,t,hit⟩ : n ≤ j ∧ ∃ t, r.events.get? j = some (.send p packet,t) := Nat.find_spec sent
  have least (h : Nat) (after : n ≤ h) (before : h < j)
      (send : ∃ u, r.events.get? h = some (.send p packet,u)) : False :=
    Nat.find_min sent before ⟨after,send⟩
  obtain ⟨k,after,u,delivered,ordinal⟩ :=
    PointToPoint.network_send_eventually_received (endpoints G) (processTasks G) r p fair hit
  exact ⟨j,later,t,hit,least,k,after,u,delivered,ordinal⟩


end Fair

end DistributedAlgorithms.GHS.Protocol


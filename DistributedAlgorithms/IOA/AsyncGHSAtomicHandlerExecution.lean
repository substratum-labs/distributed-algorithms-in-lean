import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerView

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

structure AtomicHandlerState (Node Port : Type) where
  localState : Node → State Port
  wire : Port → List Packet

def atomicHandlerView (G : Links Node Port) (s : Config Node Port) :
    AtomicHandlerState Node Port :=
  ⟨atomicHandlerLocal s, atomicHandlerWire G s⟩

private def atomicOutput (G : Links Node Port) (s : AtomicHandlerState Node Port)
    (i : Node) (u : State Port) : AtomicHandlerState Node Port :=
  ⟨Function.update s.localState i {u with outbox := []},
    fun p => s.wire p ++ if G.source p = i then portPayloads p u.outbox else []⟩

omit [DecidableEq Node] [DecidableEq Port] in
private theorem atomicState_eq {s t : AtomicHandlerState Node Port}
    (locals : ∀ i, s.localState i = t.localState i)
    (wires : ∀ p, s.wire p = t.wire p) : s = t := by
  cases s
  cases t
  exact congrArg₂ AtomicHandlerState.mk (funext locals) (funext wires)

private def atomicStop (s : AtomicHandlerState Node Port) (i : Node) : AtomicHandlerState Node Port :=
  ⟨Function.update s.localState i {(s.localState i) with stopped := true}, s.wire⟩

private def atomicReceive (G : Links Node Port) (s : AtomicHandlerState Node Port)
    (p : Port) (packet : Packet) (tail : List Packet) : AtomicHandlerState Node Port :=
  let i := G.target p
  ⟨Function.update s.localState i {(s.localState i) with
    inbox := (s.localState i).inbox ++ [(G.reverse p,packet)]},
    Function.update s.wire p tail⟩

omit [DecidableEq Node] [DecidableEq Port] in
private def atomicRole : Action Node Port → Role
  | .invoke .. | .stop .. => .input
  | .internal .. | .receive .. => .internal
  | .send .. | .respond .. => .absent

private def atomicStep (G : Links Node Port) (s : AtomicHandlerState Node Port) :
    Action Node Port → AtomicHandlerState Node Port → Prop
  | .invoke i (), t => t = atomicOutput G s i (wakeInput G i (s.localState i))
  | .stop i, t => t = atomicStop s i
  | .internal i (), t =>
    (s.localState i).stopped = false ∧ (s.localState i).phase ≠ .halted ∧
      (s.localState i).inbox ≠ [] ∧
      t = atomicOutput G s i (handle (G.incident i) G.weight (s.localState i))
  | .receive p packet, t =>
    ∃ tail, s.wire p = packet :: tail ∧ t = atomicReceive G s p packet tail
  | .send .., _ | .respond .., _ => False

/-- Atomic handlers retain delivered inboxes, enqueue all of a handler's
outputs at once, and have no separate physical send transition. -/
def atomicHandlerNetwork (G : Links Node Port) :
    Automaton (AtomicHandlerState Node Port) (Action Node Port) where
  role := atomicRole
  initial s := s = ⟨fun _ => initial, fun _ => []⟩
  step := atomicStep G
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t step
    cases a <;> simp_all [atomicStep,atomicRole]
  input_enabled := by
    intro s a role
    cases a with
    | invoke i u => cases u; exact ⟨_,rfl⟩
    | stop i => exact ⟨_,rfl⟩
    | respond | internal | send | receive => cases role

omit [DecidableEq Node] in
private theorem local_view_of_wake (i : Node) (s : State Port) :
    wakeInput G i s =
      {wakeInput G i {s with outbox := []} with
        outbox := s.outbox ++ (wakeInput G i {s with outbox := []}).outbox} := by
  by_cases stopped : s.stopped = true
  · simp [wakeInput,stopped]; cases s; simp_all
  · by_cases sleeping : s.phase = .asleep
    · cases selected : least G.weight (G.incident i) with
      | none => simp [wakeInput,wake,stopped,sleeping,selected]
      | some p => simp [wakeInput,wake,stopped,sleeping,selected,emit,select]
    · simp [wakeInput,wake,stopped,sleeping]; cases s; simp_all

private theorem wire_unchanged_at_process_input
    {s t : Config Node Port} {i : Node} {a : Action Node Port}
    (step : (network G).step s a t) (atInput : a = .invoke i () ∨ a = .stop i) (p : Port) :
    wirePackets t p = wirePackets s p := by
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
      (s (.inr p)) a (t (.inr p)) := step.2 (.inr p)
  rcases atInput with rfl | rfl <;>
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port] using part

private theorem wake_matches_atomic_step {s t : Config Node Port} {i : Node}
    (step : (network G).step s (.invoke i ()) t) :
    atomicStep G (atomicHandlerView G s) (.invoke i ()) (atomicHandlerView G t) := by
  have part : Participates (process G i) (s (.inl i)) (.invoke i ()) (t (.inl i)) :=
    step.2 (.inl i)
  have wake : localStep G i (s (.inl i)) (.invoke i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
  let result := wakeInput G i (atomicHandlerLocal s i)
  have after : (t (.inl i) : State Port) =
      {result with outbox := (s (.inl i)).outbox ++ result.outbox} :=
    wake.2.trans (local_view_of_wake i _)
  have other (j : Node) (different : j ≠ i) : (t (.inl j) : State Port) = s (.inl j) := by
    have part : Participates (process G j) (s (.inl j)) (.invoke i ()) (t (.inl j)) :=
      step.2 (.inl j)
    simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
      Ne.symm different] at part
    exact part
  change atomicHandlerView G t = atomicOutput G (atomicHandlerView G s) i result
  apply atomicState_eq
  · intro j
    by_cases same : j = i
    · subst j
      simp only [atomicHandlerView,atomicOutput,Function.update_self,atomicHandlerLocal,after]
    · simp only [atomicHandlerView,atomicOutput,Function.update_of_ne same,atomicHandlerLocal,other j same]
  · intro p
    simp only [atomicHandlerView,atomicOutput,atomicHandlerWire,wire_unchanged_at_process_input step (Or.inl rfl)]
    by_cases source : G.source p = i
    · rw [ite_eq_left source,source,after]
      simp [portPayloads,List.filterMap_append,List.append_assoc]
    · rw [ite_eq_right source,other _ source,List.append_nil]

private theorem stop_matches_atomic_step {s t : Config Node Port} {i : Node}
    (step : (network G).step s (.stop i) t) :
    atomicStep G (atomicHandlerView G s) (.stop i) (atomicHandlerView G t) := by
  have part : Participates (process G i) (s (.inl i)) (.stop i) (t (.inl i)) := step.2 (.inl i)
  have stopped : localStep G i (s (.inl i)) (.stop i) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
  have other (j : Node) (different : j ≠ i) : (t (.inl j) : State Port) = s (.inl j) := by
    have part : Participates (process G j) (s (.inl j)) (.stop i) (t (.inl j)) := step.2 (.inl j)
    simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
      Ne.symm different] at part
    exact part
  change atomicHandlerView G t = atomicStop (atomicHandlerView G s) i
  apply atomicState_eq
  · intro j
    by_cases same : j = i
    · subst j
      simp only [atomicHandlerView,atomicStop,Function.update_self,atomicHandlerLocal,stopped.2]
    · simp only [atomicHandlerView,atomicStop,Function.update_of_ne same,atomicHandlerLocal,other j same]
  · intro p
    simp only [atomicHandlerView,atomicStop,atomicHandlerWire,wire_unchanged_at_process_input step (Or.inr rfl)]
    by_cases source : G.source p = i
    · rw [source,stopped.2]
    · rw [other _ source]

theorem physical_step_in_atomic_handler_view {s t : Config Node Port} {a : Action Node Port}
    (step : (network G).step s a t) :
    Participates (atomicHandlerNetwork G) (atomicHandlerView G s) a (atomicHandlerView G t) := by
  cases a with
  | respond _ impossible => exact impossible.elim
  | invoke i u =>
    cases u
    exact wake_matches_atomic_step step
  | stop i => exact stop_matches_atomic_step step
  | send p packet =>
    change atomicHandlerView G t = atomicHandlerView G s
    obtain ⟨localEq,wireEq⟩ := physical_send_stutters_in_atomic_handler_view step
    exact congrArg₂ AtomicHandlerState.mk (funext localEq) (funext wireEq)
  | internal i u =>
    cases u
    obtain ⟨handler,other,wires⟩ := internal_matches_atomic_handler_view step
    have part : Participates (process G i) (s (.inl i)) (.internal i ()) (t (.inl i)) := step.2 (.inl i)
    have before : localStep G i (s (.inl i)) (.internal i ()) (t (.inl i)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
    change atomicStep G (atomicHandlerView G s) (.internal i ()) (atomicHandlerView G t)
    refine ⟨before.2.1,before.2.2.1,before.2.2.2.1,?_⟩
    apply atomicState_eq
    · intro j
      by_cases same : j = i
      · subst j
        simpa only [atomicHandlerView,atomicOutput,Function.update_self] using handler
      · simpa only [atomicHandlerView,atomicOutput,Function.update_of_ne same] using other j same
    · exact wires
  | receive p packet =>
    obtain ⟨locals,wires⟩ := physical_receive_matches_atomic_handler_view step
    change atomicStep G (atomicHandlerView G s) (.receive p packet) (atomicHandlerView G t)
    refine ⟨atomicHandlerWire G t p,?_,?_⟩
    · have head := wires p
      rw [ite_eq_left rfl] at head
      exact head
    · apply atomicState_eq
      · intro i
        by_cases same : i = G.target p
        · subst i
          have here := locals (G.target p)
          rw [ite_eq_left rfl] at here
          simpa only [atomicHandlerView,atomicReceive,Function.update_self] using here
        · simpa only [atomicHandlerView,atomicReceive,Function.update_of_ne same,
            ite_eq_right (Ne.symm same)] using locals i
      · intro q
        by_cases same : q = p
        · subst q
          simp only [atomicHandlerView,atomicReceive,Function.update_self]
        · simpa only [atomicHandlerView,atomicReceive,Function.update_of_ne same,
            ite_eq_right (Ne.symm same)] using (wires q).symm

/-- Every concrete execution projects to the independently defined atomic
handler automaton. A global boundary corresponds to the count of retained
events, so erased sends preserve the state at the corresponding boundary. -/
theorem atomic_handler_execution {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) :
    (r.project (atomicHandlerNetwork G) (atomicHandlerView G)).IsExecution (atomicHandlerNetwork G) ∧
      ∀ n, (r.project (atomicHandlerNetwork G) (atomicHandlerView G)).stateAt
        (r.localCount (atomicHandlerNetwork G) n) = atomicHandlerView G (r.stateAt n) := by
  have start : (atomicHandlerNetwork G).initial (atomicHandlerView G r.start) := by
    change atomicHandlerView G r.start = ⟨fun _ => initial, fun _ => []⟩
    apply atomicState_eq
    · intro i
      have init : (r.start (.inl i) : State Port) = initial := run.1 (.inl i)
      simp [atomicHandlerView,atomicHandlerLocal,init,initial]
    · intro p
      have empty : wirePackets r.start p = [] := run.1 (.inr p)
      have init : (r.start (.inl (G.source p)) : State Port) = initial := run.1 (.inl (G.source p))
      simp [atomicHandlerView,atomicHandlerWire,empty,init,initial,portPayloads]
  exact ⟨⟨start,Path.project_legal run.2 physical_step_in_atomic_handler_view⟩,
    Path.project_stateAt run.2 physical_step_in_atomic_handler_view⟩

omit [DecidableEq Node] [DecidableEq Port] in
private def atomicTaskOf : Action Node Port → Option (Node ⊕ Port)
  | .internal i _ => some (.inl i)
  | .receive p _ => some (.inr p)
  | _ => none

/-- Weak fairness for atomic handlers and FIFO deliveries. Physical
send actions have been erased from this task partition. -/
def atomicHandlerTasks [Countable Node] [Countable Port] (G : Links Node Port) :
    TaskPartition (atomicHandlerNetwork G) where
  Task := Node ⊕ Port
  member c a := atomicTaskOf a = some c
  nonempty
    | .inl i => ⟨.internal i (),rfl⟩
    | .inr p => ⟨.receive p .accept,rfl⟩
  covers a := by
    cases a <;> simp [atomicTaskOf,LocallyControlled,atomicHandlerNetwork,atomicRole]
  disjoint h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)

theorem atomic_handler_enabled_iff [Countable Node] [Countable Port]
    (s : AtomicHandlerState Node Port) (i : Node) :
    (atomicHandlerTasks G).Enabled (.inl i) s ↔
      (s.localState i).stopped = false ∧ (s.localState i).phase ≠ .halted ∧
      (s.localState i).inbox ≠ [] := by
  constructor
  · rintro ⟨a,t,member,step⟩
    cases a with
    | internal j u =>
      cases u
      have same : j = i := Sum.inl.inj (Option.some.inj member)
      subst j
      exact ⟨step.1,step.2.1,step.2.2.1⟩
    | invoke | stop | send | receive | respond => cases member
  · rintro ⟨live,active,work⟩
    exact ⟨.internal i (),_,rfl,live,active,work,rfl⟩

theorem atomic_delivery_enabled_iff [Countable Node] [Countable Port]
    (s : AtomicHandlerState Node Port) (p : Port) :
    (atomicHandlerTasks G).Enabled (.inr p) s ↔ s.wire p ≠ [] := by
  constructor
  · rintro ⟨a,t,member,step⟩
    cases a with
    | receive q packet =>
      have same : q = p := Sum.inr.inj (Option.some.inj member)
      subst q
      obtain ⟨tail,head,_⟩ := step
      rw [head]
      exact List.cons_ne_nil _ _
    | invoke | stop | send | internal | respond => cases member
  · intro work
    cases head : s.wire p with
    | nil => exact (work head).elim
    | cons packet tail => exact ⟨.receive p packet,_,rfl,tail,head,rfl⟩

theorem atomic_handle_member [Countable Node] [Countable Port] (i : Node) :
    (atomicHandlerTasks G).member (.inl i) (.internal i ()) := rfl

theorem atomic_receive_member [Countable Node] [Countable Port] (p : Port) (packet : Packet) :
    (atomicHandlerTasks G).member (.inr p) (.receive p packet) := rfl


end DistributedAlgorithms.GHS.Protocol


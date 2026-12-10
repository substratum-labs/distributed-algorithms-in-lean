import DistributedAlgorithms.IOA.AsyncGHSTimeBound
import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerView

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph
open scoped NNReal

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

section TimedWire

variable [Countable Node] [Countable Port]
variable {time : Nat → ℝ≥0} {bound : (tasks W.toLinks).Task → Option Duration}

/-- The per-directed-port FIFO wire delivery task in `tasks W.toLinks`. -/
def wireDeliveryTask (G : Links Node Port) (p : Port) : (tasks G).Task :=
  ⟨.inr p,()⟩

private theorem wire_delivery_task_member_iff (p : Port) (a : Action Node Port) :
    (tasks W.toLinks).member (wireDeliveryTask W.toLinks p) a ↔ ∃ m, a = .receive p m := by
  constructor
  · intro member
    change ∃ packet, PointToPoint.port p a = some (.receive,packet) at member
    obtain ⟨packet,decoded⟩ := member
    cases a <;> simp [PointToPoint.port] at decoded
    rename_i q m
    by_cases eq : q = p
    · subst eq
      exact ⟨m,rfl⟩
    · simp [eq] at decoded
  · rintro ⟨m,rfl⟩
    change ∃ packet, PointToPoint.port p (.receive p m) = some (.receive,packet)
    exact ⟨m,by simp [PointToPoint.port]⟩

private theorem wire_delivery_task_enabled
    {s : Config Node Port} {p : Port} (nonempty : wirePackets s p ≠ []) :
    (tasks W.toLinks).Enabled (wireDeliveryTask W.toLinks p) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints W.toLinks))
    (PointToPoint.localTasks (endpoints W.toLinks) (processTasks W.toLinks))
    s (.inr p) ()).2
  exact (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port p) (.receive p)
    (fun m => by simp [PointToPoint.port]) _).2 nonempty

omit [Countable Node] [Countable Port] in
private theorem wire_step_cases (run : r.IsExecution (network W.toLinks))
    {p : Port} {j : Nat} {a : Action Node Port} {t : Config Node Port}
    (event : r.events.get? j = some (a,t)) :
    (wirePackets t p = wirePackets (r.stateAt j) p) ∨
    (∃ m, a = .send p m ∧ wirePackets t p = wirePackets (r.stateAt j) p ++ [m]) ∨
    (∃ m tail, a = .receive p m ∧ wirePackets (r.stateAt j) p = m :: tail ∧ wirePackets t p = tail) := by
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
      (r.stateAt j (.inr p)) a (t (.inr p)) := (run.2 j a t event).2 (.inr p)
  cases a with
  | send q m =>
    by_cases same : q = p
    · subst same
      have step : wirePackets t q = wirePackets (r.stateAt j) q ++ [m] := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel] using part
      exact Or.inr (Or.inl ⟨m,rfl,step⟩)
    · have keep : wirePackets t p = wirePackets (r.stateAt j) p := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
      exact Or.inl keep
  | receive q m =>
    by_cases same : q = p
    · subst same
      have step : wirePackets (r.stateAt j) q = m :: wirePackets t q := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel] using part
      exact Or.inr (Or.inr ⟨m,wirePackets t q,rfl,step,rfl⟩)
    · have keep : wirePackets t p = wirePackets (r.stateAt j) p := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
      exact Or.inl keep
  | respond _ x => exact x.elim
  | invoke _ _ | stop _ | internal _ _ =>
    have keep : wirePackets t p = wirePackets (r.stateAt j) p := by
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port] using part
    exact Or.inl keep

omit [Countable Node] [Countable Port] in
private theorem wire_prefix_until_receive (run : r.IsExecution (network W.toLinks))
    {p : Port} {first last : Nat} (ordered : first ≤ last)
    (quiet : ∀ j, first ≤ j → j < last → ¬ ∃ m t, r.events.get? j = some (.receive p m,t)) :
    ∃ extra, wirePackets (r.stateAt last) p = wirePackets (r.stateAt first) p ++ extra := by
  induction ordered with
  | refl => exact ⟨[],by simp⟩
  | @step j before ih =>
    obtain ⟨extra,hEq⟩ := ih (fun k fk kj => quiet k fk (Nat.lt_succ_of_lt kj))
    cases ev : r.events.get? j with
    | none =>
      refine ⟨extra,?_⟩
      simpa only [Path.stateAt,ev] using hEq
    | some pair =>
      obtain ⟨a,t⟩ := pair
      simp only [Path.stateAt,ev]
      rcases wire_step_cases (p := p) run ev with keep | ⟨m,_,app⟩ | ⟨m,_,rfl,_,_⟩
      · exact ⟨extra,keep.trans hEq⟩
      · exact ⟨extra ++ [m],by rw [app,hEq,List.append_assoc]⟩
      · exact (quiet j before (Nat.lt_succ_self j) ⟨m,t,ev⟩).elim

/-- Under an admissible clock with wire delivery cap `d` on
`wireDeliveryTask W.toLinks p`, the head packet `packet` of wire `p`
at state `n` is delivered at some `j ≥ n` with `time (j+1) ≤ time n + d.val`,
leaving `tail ++ extra` on the wire. -/
theorem ghs_wire_head_delivery_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {n : Nat} {p : Port} {packet : Packet} {tail} {d : Duration}
    (cap : bound (wireDeliveryTask W.toLinks p) = some d)
    (head : wirePackets (r.stateAt n) p = packet :: tail) :
    ∃ j ≥ n, ∃ t extra, r.events.get? j = some (.receive p packet,t) ∧
      time (j+1) ≤ time n + d.val ∧
      wirePackets (r.stateAt (j+1)) p = tail ++ extra := by
  obtain ⟨j,nj,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (wire_delivery_task_enabled (s := r.stateAt n) (by simp [head]))
  have noEarlier : ∀ h, n ≤ h → h < j → ¬ ∃ m u, r.events.get? h = some (.receive p m,u) := by
    rintro h nh hj ⟨m,u,ev⟩
    exact first h nh hj ⟨.receive p m,u,ev,Or.inl ((wire_delivery_task_member_iff p _).2 ⟨m,rfl⟩)⟩
  obtain ⟨extra,hPref⟩ := wire_prefix_until_receive run nj noEarlier
  rw [head] at hPref
  have belongs : (tasks W.toLinks).member (wireDeliveryTask W.toLinks p) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra notRecv
      have nonEmptyPost : wirePackets t p ≠ [] := by
        rcases wire_step_cases (p := p) run hit with keep | ⟨m,_,app⟩ | ⟨m,_,rfl,_,_⟩
        · rw [keep,hPref]; simp
        · rw [app,hPref]; simp
        · exact (notRecv ((wire_delivery_task_member_iff p _).2 ⟨m,rfl⟩)).elim
      exact disabled (wire_delivery_task_enabled nonEmptyPost)
  obtain ⟨m,rfl⟩ := (wire_delivery_task_member_iff p a).1 belongs
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
      (r.stateAt j (.inr p)) (.receive p m) (t (.inr p)) := (run.2 j (.receive p m) t hit).2 (.inr p)
  have step : wirePackets (r.stateAt j) p = m :: wirePackets t p := by
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
      SerialFIFO.channel] using part
  rw [hPref] at step
  have parts := List.cons.inj step
  have eqM : m = packet := parts.1.symm
  subst eqM
  have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
  exact ⟨j,nj,t,extra,hit,due,by simpa [hPost] using parts.2.symm⟩

/-- By induction on `pref.length`, if `pref ++ packet :: tail` is the wire
FIFO on `p` at state `n`, then `packet` is delivered by some `j ≥ n` with
`time (j+1) ≤ time n + (pref.length + 1) • d.val`. -/
theorem ghs_wire_prefix_delivery_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {p : Port} {d : Duration}
    (cap : bound (wireDeliveryTask W.toLinks p) = some d) :
    ∀ pref : List Packet, ∀ n packet tail,
      wirePackets (r.stateAt n) p = pref ++ packet :: tail →
      ∃ j ≥ n, ∃ t, r.events.get? j = some (.receive p packet,t) ∧
        time (j+1) ≤ time n + (pref.length + 1) • d.val := by
  intro pref
  induction pref with
  | nil =>
      intro n packet tail head
      simp only [List.nil_append] at head
      obtain ⟨j,nj,t,_,ev,due,_⟩ := ghs_wire_head_delivery_deadline run clock cap head
      exact ⟨j,nj,t,ev,by simpa using due⟩
  | cons hd tl ih =>
      intro n packet tail head
      simp only [List.cons_append] at head
      obtain ⟨j1,nj1,_,extra1,_,due1,post1⟩ := ghs_wire_head_delivery_deadline run clock cap head
      have postEq : wirePackets (r.stateAt (j1+1)) p = tl ++ packet :: (tail ++ extra1) := by
        rw [post1]
        simp [List.append_assoc]
      obtain ⟨j2,j12,t2,ev2,due2⟩ := ih (j1+1) packet (tail ++ extra1) postEq
      refine ⟨j2,(nj1.trans (Nat.le_succ j1)).trans j12,t2,ev2,?_⟩
      calc
        time (j2+1) ≤ time (j1+1) + (tl.length + 1) • d.val := due2
        _ ≤ (time n + d.val) + (tl.length + 1) • d.val := add_le_add due1 le_rfl
        _ = time n + ((hd :: tl).length + 1) • d.val := by
          simp only [List.length_cons]
          rw [add_assoc,add_comm d.val,← succ_nsmul]

/-- End-to-end single-hop send-and-deliver deadline: if `(p, packet)` is at
the head of `W.source p`'s outbox at state `n`, then under send cap `ell`
and wire delivery cap `d` it is physically sent at `j1 ≥ n` within `ell`
and delivered on wire `p` at `j2 > j1` within
`time n + ell.val + ((wirePackets (r.stateAt j1) p).length + 1) • d.val`. -/
theorem ghs_head_send_and_deliver_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {n : Nat} {p : Port} {packet : Packet} {tail} {ell d : Duration}
    (sendCap : bound (sendTask W.toLinks p) = some ell)
    (wireCap : bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ k ≥ n, (r.stateAt k (.inl (W.source p))).stopped = false)
    (head : (r.stateAt n (.inl (W.source p))).outbox = (p,packet) :: tail) :
    ∃ j1 ≥ n, ∃ t1, r.events.get? j1 = some (.send p packet,t1) ∧
      time (j1+1) ≤ time n + ell.val ∧
      ∃ j2 > j1, ∃ t2, r.events.get? j2 = some (.receive p packet,t2) ∧
        time (j2+1) ≤ time n + ell.val + ((wirePackets (r.stateAt j1) p).length + 1) • d.val := by
  obtain ⟨j1,nj1,t1,ev1,due1,_⟩ := ghs_outbox_head_send_deadline run clock sendCap live head
  have wirePost : wirePackets (r.stateAt (j1+1)) p = wirePackets (r.stateAt j1) p ++ packet :: [] := by
    have hPost : r.stateAt (j1+1) = t1 := by simp only [Path.stateAt,ev1]
    rw [hPost]
    have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
        (r.stateAt j1 (.inr p)) (.send p packet) (t1 (.inr p)) :=
      (run.2 j1 (.send p packet) t1 ev1).2 (.inr p)
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
      SerialFIFO.channel] using part
  obtain ⟨j2,j12,t2,ev2,due2⟩ :=
    ghs_wire_prefix_delivery_deadline run clock wireCap (wirePackets (r.stateAt j1) p) (j1+1) packet [] wirePost
  refine ⟨j1,nj1,t1,ev1,due1,j2,Nat.lt_of_succ_le j12,t2,ev2,?_⟩
  calc
    time (j2+1) ≤ time (j1+1) + ((wirePackets (r.stateAt j1) p).length + 1) • d.val := due2
    _ ≤ (time n + ell.val) + ((wirePackets (r.stateAt j1) p).length + 1) • d.val :=
      add_le_add due1 le_rfl

end TimedWire


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncBroadcastAckPortBound
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root value input).Task → Option Duration}

def deliveryTask (G : Wiring Node Edge) (root : Node) (value : Nat) (input : Node → Nat)
    (e : Edge) : (tasks G root value input).Task := ⟨.inr e,()⟩

private theorem on_delivery (e : Edge) (a : Act Node Edge) :
    (tasks G root value input).member (deliveryTask G root value input e) a ↔
      ∃ m, a = .receive e m := by
  change (∃ m : Packet, PointToPoint.port e a = some (.receive,m)) ↔ _
  cases a <;> simp [PointToPoint.port]

private theorem enabled_delivery (e : Edge) (s : Config Node Edge) :
    (tasks G root value input).Enabled (deliveryTask G root value input e) s ↔ queue s e ≠ [] :=
  (family_task_enabled_iff (PointToPoint.compatible (endpoints G root value input))
    (PointToPoint.localTasks (endpoints G root value input)
      (fun i => processTasks G root value (input i) i)) s (.inr e) ()).trans
    (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port e)
      (fun m => (.receive e m : Act Node Edge)) (fun m => by simp [PointToPoint.port]) _)

/-- A FIFO head and its original tail are still present at the first
deadline closure, since no other action removes a link message. -/
theorem first_delivery_by (run : r.IsExecution (network G root value input))
    (clock : r.Admissible (tasks G root value input) bound time) (e : Edge)
    {start : Nat} {m : Packet} {tail : List Packet} {d : Duration}
    (deadline : bound (deliveryTask G root value input e) = some d)
    (queued : queue (r.stateAt start) e = m :: tail) :
    ∃ k ≥ start, ∃ t extra, r.events.get? k = some (.receive e m,t) ∧
      time (k+1) ≤ time start+d.val ∧ queue t e = tail ++ extra := by
  have enabled : (tasks G root value input).Enabled (deliveryTask G root value input e) (r.stateAt start) :=
    (enabled_delivery e (r.stateAt start)).mpr (by simp [queued])
  obtain ⟨k,later,⟨a,t,hit,closes⟩,due,first⟩ := clock.firstClose deadline enabled
  have stillQueued (j : Nat) (after : start ≤ j) (prior : j ≤ k) :
      ∃ extra, queue (r.stateAt j) e = (m :: tail) ++ extra := by
    induction after with
    | refl => exact ⟨[],by simpa using queued⟩
    | @step n after ih =>
      obtain ⟨extra,old⟩ := ih (Nat.le_of_succ_le prior)
      cases earlier : r.events.get? n with
      | none => exact ⟨extra,by simpa [Path.stateAt,earlier] using old⟩
      | some event =>
        obtain ⟨label,s⟩ := event
        have move := run.2 _ _ _ earlier
        rw [Path.poststate earlier]
        by_cases relevant : packetEdge label = some e
        · cases label <;> simp only [packetEdge,Option.some.injEq,reduceCtorEq] at relevant
          case send wire packet =>
            subst wire
            exact ⟨extra++[packet],by rw [queue_sent move,old,List.append_assoc]⟩
          case receive wire packet =>
            subst wire
            have belongs : (tasks G root value input).member (deliveryTask G root value input e)
                (.receive e packet) := (on_delivery e _).mpr ⟨packet,rfl⟩
            exact (first n after (by omega) ⟨_,s,earlier,Or.inl belongs⟩).elim
        · exact ⟨extra,by rw [queue_unchanged move relevant,old]⟩
  obtain ⟨extra,before⟩ := stillQueued k later le_rfl
  have serves : (tasks G root value input).member (deliveryTask G root value input e) a := by
    rcases closes with service | disabled
    · exact service
    · by_contra missing
      have move := run.2 _ _ _ hit
      have remains : queue t e ≠ [] := by
        by_cases relevant : packetEdge a = some e
        · cases a <;> simp only [packetEdge,Option.some.injEq,reduceCtorEq] at relevant
          case send wire packet =>
            subst wire
            rw [queue_sent move]
            simp
          case receive wire packet =>
            subst wire
            exact (missing ((on_delivery e _).mpr ⟨packet,rfl⟩)).elim
        · rw [queue_unchanged move relevant,before]
          simp
      exact disabled ((enabled_delivery e t).mpr remains)
  obtain ⟨packet,rfl⟩ := (on_delivery e _).mp serves
  have balance := queue_received (run.2 _ _ _ hit)
  rw [before] at balance
  have eq := List.cons.inj balance
  exact ⟨k,later,t,extra,eq.1.symm ▸ hit,due,eq.2.symm⟩

private theorem queued_delivery_by_aux (run : r.IsExecution (network G root value input))
    (clock : r.Admissible (tasks G root value input) bound time) (e : Edge) {d : Duration}
    (deadline : bound (deliveryTask G root value input e) = some d) (ahead : List Packet) {m : Packet}
    {a : Nat} {tail : List Packet} (queued : queue (r.stateAt a) e = ahead ++ m :: tail) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e m,t) ∧
      time (k+1) ≤ time a + (↑(ahead.length+1) : ℝ≥0)*d.val := by
  induction ahead generalizing a tail with
  | nil =>
    obtain ⟨k,after,t,_,hit,due,_⟩ := first_delivery_by run clock e deadline (by simpa using queued)
    exact ⟨k,after,t,hit,by simpa using due⟩
  | cons first rest ih =>
    have head : queue (r.stateAt a) e = first :: (rest ++ m :: tail) := queued
    obtain ⟨j,after,s,extra,hit,due,remaining⟩ := first_delivery_by run clock e deadline head
    have still : queue (r.stateAt (j+1)) e = rest ++ m :: (tail ++ extra) := by
      rw [Path.poststate hit,remaining,List.append_assoc]
      rfl
    obtain ⟨k,later,t,received,onTime⟩ := ih still
    have deadlineTotal : time (k+1) ≤ time a + (↑(rest.length+1) : ℝ≥0)*d.val+d.val := by
      have extended := add_le_add_left due ((↑(rest.length+1) : ℝ≥0)*d.val)
      exact onTime.trans (by simpa [add_assoc,add_left_comm,add_comm] using extended)
    refine ⟨k,by omega,t,received,?_⟩
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using deadlineTotal

/-- Even with a backlog, a packet already queued on a broadcast link
is delivered within three head-service deadlines. -/
theorem queued_packet_by (run : r.IsExecution (network G root value input))
    (clock : r.Admissible (tasks G root value input) bound time) (e : Edge) {d : Duration}
    (deadline : bound (deliveryTask G root value input e) = some d)
    {a : Nat} {m : Packet} (queued : m ∈ queue (r.stateAt a) e) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e m,t) ∧ time (k+1) ≤ time a+3*d.val := by
  obtain ⟨before,after,position⟩ := List.append_of_mem queued
  obtain ⟨k,later,t,hit,due⟩ := queued_delivery_by_aux run clock e deadline before position
  have length := queue_length_le_three run a e
  rw [position,List.length_append,List.length_cons] at length
  have units : before.length + 1 ≤ 3 := by omega
  have byThree : (↑(before.length+1) : ℝ≥0)*d.val ≤ 3*d.val := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast units
  exact ⟨k,later,t,hit,due.trans (add_le_add_right byThree (time a))⟩

end DistributedAlgorithms.AsyncBroadcastAck

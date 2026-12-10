import DistributedAlgorithms.IOA.AsyncBellmanFordQuiescence
namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root w).Task → Option Duration}

def deliveryTask (G : Wiring Node Edge) (root : Node) (w : Weights G)
    (e : Edge) : (tasks G root w).Task := ⟨.inr e,()⟩

private theorem on_delivery (e : Edge) (a : Act Node Edge) :
    (tasks G root w).member (deliveryTask G root w e) a ↔
      ∃ m, a = .receive e m := by
  change (∃ m : ℝ≥0, PointToPoint.port e a = some (.receive,m)) ↔ _
  cases a <;> simp [PointToPoint.port]

private theorem enabled_delivery (e : Edge) (s : Config Node Edge) :
    (tasks G root w).Enabled (deliveryTask G root w e) s ↔ inTransit s e ≠ [] :=
  (family_task_enabled_iff (PointToPoint.compatible (endpoints G root w))
    (PointToPoint.localTasks (endpoints G root w)
      (processTasks G root w)) s (.inr e) ()).trans
    (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port e)
      (fun m => (.receive e m : Act Node Edge)) (fun m => by simp [PointToPoint.port]) _)

/-- A FIFO head and its original tail are still present at the first
deadline closure, since no other action removes a link message. -/
theorem first_delivery_by (run : r.IsExecution (network G root w))
    (clock : r.Admissible (tasks G root w) bound time) (e : Edge)
    {start : Nat} {m : ℝ≥0} {tail : List ℝ≥0} {d : Duration}
    (deadline : bound (deliveryTask G root w e) = some d)
    (queued : inTransit (r.stateAt start) e = m :: tail) :
    ∃ k ≥ start, ∃ t extra, r.events.get? k = some (.receive e m,t) ∧
      time (k+1) ≤ time start+d.val ∧ inTransit t e = tail ++ extra := by
  have enabled : (tasks G root w).Enabled (deliveryTask G root w e) (r.stateAt start) :=
    (enabled_delivery e (r.stateAt start)).mpr (by simp [queued])
  obtain ⟨k,later,⟨a,t,hit,closes⟩,due,first⟩ := clock.firstClose deadline enabled
  have stillQueued (j : Nat) (after : start ≤ j) (prior : j ≤ k) :
      ∃ extra, inTransit (r.stateAt j) e = (m :: tail) ++ extra := by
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
        by_cases relevant : trafficPort label = some e
        · cases label <;> simp only [trafficPort,Option.some.injEq,reduceCtorEq] at relevant
          case send wire packet =>
            subst wire
            exact ⟨extra++[packet],by rw [sent_appends move,old,List.append_assoc]⟩
          case receive wire packet =>
            subst wire
            have belongs : (tasks G root w).member (deliveryTask G root w e)
                (.receive e packet) := (on_delivery e _).mpr ⟨packet,rfl⟩
            exact (first n after (by omega) ⟨_,s,earlier,Or.inl belongs⟩).elim
        · exact ⟨extra,by rw [channel_unchanged move relevant,old]⟩
  obtain ⟨extra,before⟩ := stillQueued k later le_rfl
  have serves : (tasks G root w).member (deliveryTask G root w e) a := by
    rcases closes with service | disabled
    · exact service
    · by_contra missing
      have move := run.2 _ _ _ hit
      have remains : inTransit t e ≠ [] := by
        by_cases relevant : trafficPort a = some e
        · cases a <;> simp only [trafficPort,Option.some.injEq,reduceCtorEq] at relevant
          case send wire packet =>
            subst wire
            rw [sent_appends move]
            simp
          case receive wire packet =>
            subst wire
            exact (missing ((on_delivery e _).mpr ⟨packet,rfl⟩)).elim
        · rw [channel_unchanged move relevant,before]
          simp
      exact disabled ((enabled_delivery e t).mpr remains)
  obtain ⟨packet,rfl⟩ := (on_delivery e _).mp serves
  have balance := received_removes (run.2 _ _ _ hit)
  rw [before] at balance
  have eq := List.cons.inj balance
  exact ⟨k,later,t,extra,eq.1.symm ▸ hit,due,eq.2.symm⟩

private theorem queued_delivery_by_aux (run : r.IsExecution (network G root w))
    (clock : r.Admissible (tasks G root w) bound time) (e : Edge) {d : Duration}
    (deadline : bound (deliveryTask G root w e) = some d) (ahead : List ℝ≥0) {m : ℝ≥0}
    {a : Nat} {tail : List ℝ≥0} (queued : inTransit (r.stateAt a) e = ahead ++ m :: tail) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e m,t) ∧
      time (k+1) ≤ time a + (↑(ahead.length+1) : ℝ≥0)*d.val := by
  induction ahead generalizing a tail with
  | nil =>
    obtain ⟨k,after,t,_,hit,due,_⟩ := first_delivery_by run clock e deadline (by simpa using queued)
    exact ⟨k,after,t,hit,by simpa using due⟩
  | cons first rest ih =>
    have head : inTransit (r.stateAt a) e = first :: (rest ++ m :: tail) := queued
    obtain ⟨j,after,s,extra,hit,due,remaining⟩ := first_delivery_by run clock e deadline head
    have still : inTransit (r.stateAt (j+1)) e = rest ++ m :: (tail ++ extra) := by
      rw [Path.poststate hit,remaining,List.append_assoc]
      rfl
    obtain ⟨k,later,t,received,onTime⟩ := ih still
    have deadlineTotal : time (k+1) ≤ time a + (↑(rest.length+1) : ℝ≥0)*d.val+d.val := by
      have extended := add_le_add_left due ((↑(rest.length+1) : ℝ≥0)*d.val)
      exact onTime.trans (by simpa [add_assoc,add_left_comm,add_comm] using extended)
    refine ⟨k,by omega,t,received,?_⟩
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using deadlineTotal

/-- A waiting advertisement on a channel of bounded length is delivered
within one head deadline per occupied position. -/
theorem queued_delivery_by (run : r.IsExecution (network G root w))
    (clock : r.Admissible (tasks G root w) bound time) (e : Edge) {d : Duration}
    (deadline : bound (deliveryTask G root w e) = some d)
    {a : Nat} {m : ℝ≥0} (queued : m ∈ inTransit (r.stateAt a) e)
    (capacity : Nat) (bounded : (inTransit (r.stateAt a) e).length ≤ capacity) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e m,t) ∧
      time (k+1) ≤ time a+(↑capacity : ℝ≥0)*d.val := by
  obtain ⟨before,after,position⟩ := List.append_of_mem queued
  obtain ⟨k,later,t,hit,due⟩ := queued_delivery_by_aux run clock e deadline before position
  rw [position,List.length_append,List.length_cons] at bounded
  have units : before.length + 1 ≤ capacity := by omega
  have scaled : (↑(before.length+1) : ℝ≥0)*d.val ≤ (↑capacity : ℝ≥0)*d.val := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast units
  exact ⟨k,later,t,hit,due.trans (add_le_add_right scaled (time a))⟩

end DistributedAlgorithms.AsyncBellmanFord

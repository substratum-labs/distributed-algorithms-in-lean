import DistributedAlgorithms.IOA.AsyncLayeredBFSDelivery
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

private theorem clock_send_member_iff (e : Edge) (a : Act Node Edge) :
    (tasks G root).member (sendTask (G := G) (root := root) e) a ↔ ∃ m, a = .send e m := by
  change taskOf G (G.source e) a = some (.inl ⟨e,rfl⟩) ↔ _
  cases a with
  | invoke _ x => exact x.elim
  | send d m =>
    by_cases owns : G.source d = G.source e
    · simp [taskOf,owns]
    · have different : d ≠ e := fun same => owns (congrArg G.source same)
      simp [taskOf,owns,different]
  | respond i x => by_cases here : i = G.source e <;> simp [taskOf,here]
  | internal i cmd => by_cases here : i = G.source e <;> simp [taskOf,here]
  | stop | receive => simp [taskOf]

theorem first_send_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {ell : Duration}
    (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    {start : Nat} {m : Frame} {tail : List Frame}
    (queued : (node (r.stateAt start) (G.source e)).pending e = m::tail) :
    ∃ j ≥ start, ∃ t extra, r.events.get? j = some (.send e m,t) ∧ time (j+1) ≤ time start+ell.val ∧
      (node t (G.source e)).pending e = tail++extra := by
  obtain ⟨j,later,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (send_enabled (by simp [queued]) (actual_running run live start (G.source e)))
  obtain ⟨extra,holds⟩ := pending_until_send run later (by
    rintro k after earlier ⟨message,s,sends⟩
    exact first k after earlier ⟨_,s,sends,Or.inl ((clock_send_member_iff e _).mpr ⟨message,rfl⟩)⟩)
  have belongs : (tasks G root).member (sendTask (G := G) (root := root) e) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra noSend
      have same : (node (r.stateAt start) (G.source e)).pending e <+: (node t (G.source e)).pending e :=
        (show (node (r.stateAt start) (G.source e)).pending e <+:
          (node (r.stateAt j) (G.source e)).pending e from ⟨extra,holds⟩).trans
          (pending_prefix (run.2 _ _ _ hit) e (fun m eq => noSend ((clock_send_member_iff e _).mpr ⟨m,eq⟩)))
      obtain ⟨tail',before⟩ := same
      have still : (node t (G.source e)).pending e ≠ [] := by
        rw [← before,queued]
        simp
      have active := actual_running run live (j+1) (G.source e)
      rw [Path.poststate hit] at active
      exact disabled (send_enabled still active)
  obtain ⟨packet,rfl⟩ := (clock_send_member_iff e _).mp belongs
  obtain ⟨_,_,rest,head,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at head post
  rw [queued,head] at holds
  have parts := List.cons.inj holds
  exact ⟨j,later,t,extra,parts.1.symm ▸ hit,due,by rw [post]; simpa using parts.2.symm⟩

/-- A frame already in the local FIFO is sent within one task
deadline per preceding entry, including the frame itself. -/
theorem pending_sent_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {ell : Duration}
    (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    (ahead : List Frame) {start : Nat} {m : Frame} {tail : List Frame}
    (queued : (node (r.stateAt start) (G.source e)).pending e = ahead++m::tail) :
    ∃ j ≥ start, ∃ t, r.events.get? j = some (.send e m,t) ∧
      time (j+1) ≤ time start+(↑(ahead.length+1) : ℝ≥0)*ell.val := by
  induction ahead generalizing start tail with
  | nil =>
    obtain ⟨j,later,t,_,hit,due,_⟩ := first_send_by run live clock e cap queued
    exact ⟨j,later,t,hit,by simpa using due⟩
  | cons first rest ih =>
    have head : (node (r.stateAt start) (G.source e)).pending e = first::(rest++m::tail) := queued
    obtain ⟨j,later,t,extra,hit,due,remaining⟩ := first_send_by run live clock e cap head
    have still : (node (r.stateAt (j+1)) (G.source e)).pending e = rest++m::(tail++extra) := by
      rw [Path.poststate hit,remaining,List.append_assoc]
      rfl
    obtain ⟨k,after,u,send,deadline⟩ := ih still
    have sum : time (k+1) ≤ time start+(↑(rest.length+1) : ℝ≥0)*ell.val+ell.val := by
      have next := add_le_add_left due ((↑(rest.length+1) : ℝ≥0)*ell.val)
      exact deadline.trans (by simpa [add_assoc,add_comm,add_left_comm] using next)
    exact ⟨k,by omega,u,send,by
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using sum⟩

/-- The simplified per-frame delivery hypothesis bounds the time between
an actual send and the matching physical delivery. It models the lecture's
congestion-free transmission assumption explicitly. -/
def WireDeliveryCap (r : Path (Config Node Edge) (Act Node Edge))
    (time : Nat → ℝ≥0) (d : ℝ≥0) : Prop :=
  ∀ e i m s, r.events.get? i = some (.send e m,s) →
    ∃ j > i, ∃ t, r.events.get? j = some (.receive e m,t) ∧
      (PointToPoint.linkReceived r e j).length = (PointToPoint.linkSent r e i).length ∧
      time (j+1) ≤ time (i+1)+d

/-- A queued frame is transmitted by its local send-task budget, plus a
fixed wire delay under the simplified delivery hypothesis. -/
theorem pending_delivered_by_of_wire_cap (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {ell : Duration} {d : ℝ≥0}
    (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    (wire : WireDeliveryCap r time d) (ahead : List Frame)
    {start : Nat} {m : Frame} {tail : List Frame}
    (queued : (node (r.stateAt start) (G.source e)).pending e = ahead++m::tail) :
    ∃ j ≥ start, ∃ t, r.events.get? j = some (.receive e m,t) ∧
      time (j+1) ≤ time start+(↑(ahead.length+1) : ℝ≥0)*ell.val+d := by
  obtain ⟨i,after,s,sent,deadline⟩ := pending_sent_by run live clock e cap ahead queued
  obtain ⟨j,later,t,received,_,due⟩ := wire e i m s sent
  exact ⟨j,after.trans later.le,t,received,due.trans (add_le_add deadline le_rfl)⟩

end DistributedAlgorithms.LayeredBFS

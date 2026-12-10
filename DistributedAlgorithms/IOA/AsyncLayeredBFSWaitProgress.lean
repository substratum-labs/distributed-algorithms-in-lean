import DistributedAlgorithms.IOA.AsyncLayeredBFSDelivery

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem active_step_until_close {i : Node} {h : Nat} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) (active : s.mode = .active h)
    (other : a ≠ .internal i .complete) :
    t.mode = .active h ∧ ∀ kind e, waiting kind s e = false → waiting kind t e = false := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,ready,_⟩ := move
      rw [active] at ready
      cases ready
    | complete =>
      obtain ⟨rfl,_⟩ := move
      exact (other rfl).elim
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    split
    · exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
    · cases m <;> simp only [handleFrame]
      case phase j =>
        simp [phaseReceived,active]
      case search j =>
        unfold searchReceived
        split <;> exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
      case answer j found =>
        simp only [answerReceived]
        split
        · refine ⟨active,?_⟩
          intro kind d prior
          cases kind
          · by_cases here : d = G.reverse e
            · simp [waiting,here]
            · simpa [waiting,Function.update_of_ne here] using prior
          · exact prior
        · exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
      case done j found =>
        simp only [doneReceived]
        split
        · refine ⟨active,?_⟩
          intro kind d prior
          cases kind
          · exact prior
          · by_cases here : d = G.reverse e
            · simp [waiting,here]
            · simpa [waiting,Function.update_of_ne here] using prior
        · exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
      case finished =>
        simp [active]

/-- Without a completion in its current phase, the node stays active and
any wait that was cleared stays clear. -/
theorem active_stays_until_completion (run : r.IsExecution (network G root))
    {a b h : Nat} {i : Node} (span : a ≤ b)
    (active : (node (r.stateAt a) i).mode = .active h)
    (noClose : ∀ k, a ≤ k → k < b → ¬ CompletedAt r i h k) :
    (node (r.stateAt b) i).mode = .active h ∧
      ∀ kind e, waiting kind (node (r.stateAt a) i) e = false → waiting kind (node (r.stateAt b) i) e = false := by
  induction span with
  | refl => exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
  | @step k span ih =>
    obtain ⟨prior,cleared⟩ := ih (fun j lo hi => noClose j lo (hi.trans (Nat.lt_succ_self _)))
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using And.intro prior cleared
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        have change := active_step_until_close (actor_step move) prior
          (fun eq => noClose k span (Nat.lt_succ_self k) ⟨prior,t,eq ▸ hit⟩)
        exact ⟨change.1,fun kind e old => change.2 kind e (cleared kind e old)⟩
      · rw [other_endpoint move here]
        exact ⟨prior,cleared⟩

/-- Delivering the matching reply clears the local wait, even if it was
already cleared. Its Boolean payload is immaterial for readiness. -/
theorem delivered_reply_clears_wait (run : r.IsExecution (network G root)) (live : NoStops r)
    (kind : ReplyKind) {k h : Nat} {e : Edge} {found : Bool} {t : Config Node Edge}
    (hit : r.events.get? k = some (.receive (G.reverse e) (reply kind h found),t))
    (active : (node (r.stateAt k) (G.source e)).mode = .active h) :
    waiting kind (node (r.stateAt (k+1)) (G.source e)) e = false := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor,G.target_reverse] at post
  rw [Path.poststate hit,post]
  have running := actual_running run live k (G.source e)
  cases kind
  · by_cases waited : (node (r.stateAt k) (G.source e)).waitAnswer e = true
    · simp [receiveFrame,running,reply,handleFrame,answerReceived,G.reverse_reverse,waiting,active,waited]
    · simp [receiveFrame,running,reply,handleFrame,answerReceived,G.reverse_reverse,waiting,active,
        Bool.eq_false_of_not_eq_true waited]
  · by_cases waited : (node (r.stateAt k) (G.source e)).waitDone e = true
    · simp [receiveFrame,running,reply,handleFrame,doneReceived,G.reverse_reverse,waiting,active,waited]
    · simp [receiveFrame,running,reply,handleFrame,doneReceived,G.reverse_reverse,waiting,active,
        Bool.eq_false_of_not_eq_true waited]

private theorem active_nonroot_parent (run : r.IsExecution (network G root))
    {k h : Nat} {i : Node} (nonroot : i ≠ root)
    (active : (node (r.stateAt k) i).mode = .active h) :
    ∃ d, (node (r.stateAt k) i).parent = some d := by
  obtain ⟨j,earlier,_,_,_,_,trigger⟩ := active_has_activation run active
  rcases trigger with ⟨_,rootEq⟩ | ⟨d,_,parent,_⟩
  · exact (nonroot rootEq).elim
  · exact ⟨d,parent_persists run earlier.le parent⟩

variable [Countable Node] [Countable Edge]

private def completeTask (G : Wiring Node Edge) (root : Node) (i : Node) : (tasks G root).Task :=
  ⟨.inl i,.inr (.inl .complete)⟩

theorem complete_enabled (run : r.IsExecution (network G root)) (live : NoStops r)
    {k h : Nat} {i : Node} (active : (node (r.stateAt k) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt k) i)) :
    (tasks G root).Enabled (completeTask G root i) (r.stateAt k) := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
    (PointToPoint.localTasks (endpoints G root) (processTasks G root)) (r.stateAt k) (.inl i) _).2
  let s := node (r.stateAt k) i
  have closes : ∃ t, closeLayer G root i h s t := by
    unfold closeLayer
    by_cases rootEq : i = root
    · simp [rootEq]
    · obtain ⟨e,parent⟩ := active_nonroot_parent run rootEq active
      exact ⟨appendOn {s with mode := .idle} (G.reverse e) (.done h s.found),
        ite_eq_right rootEq ▸ ⟨e,parent,rfl⟩⟩
  obtain ⟨t,close⟩ := closes
  refine ⟨.internal i .complete,t,?_,rfl,actual_running run live k i,ready,h,active,close⟩
  change taskOf G i (.internal i .complete : Act Node Edge) = some (.inr (.inl .complete))
  simp [taskOf]

/-- Under weak fairness, an active phase whose waits eventually clear will
have an actual completion. The liveness premise is a proof obligation on the
particular started phase, not an assumption of global quiescence. -/
theorem active_completion_of_clear_waits
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {i : Node} (active : (node (r.stateAt a) i).mode = .active h)
    (clear : (∀ k ≥ a, ¬ CompletedAt r i h k) →
      ∃ b ≥ a, localDone G i (node (r.stateAt b) i)) :
    ∃ k ≥ a, CompletedAt r i h k := by
  by_contra! absent
  obtain ⟨b,after,ready⟩ := clear absent
  have staysAtB := (active_stays_until_completion fair.1 after active
    (fun k lo _ => absent k lo)).1
  rcases fair.2 (completeTask G root i) with acts | off
  · obtain ⟨k,lo,label,t,hit,member⟩ := acts b
    change taskOf G i label = some (.inr (.inl .complete)) at member
    have eq : label = .internal i .complete := by
      cases label with
      | invoke _ x => exact x.elim
      | internal j cmd => by_cases here : j = i <;> simp_all [taskOf]
      | send e m => by_cases here : G.source e = i <;> simp_all [taskOf]
      | respond j x => by_cases here : j = i <;> simp_all [taskOf]
      | stop | receive => simp [taskOf] at member
    have stays := active_stays_until_completion fair.1 lo staysAtB (fun j pos _ => absent j (after.trans pos))
    exact absent k (after.trans lo) ⟨stays.1,t,eq ▸ hit⟩
  · obtain ⟨k,lo,disabled⟩ := off b
    have stays := active_stays_until_completion fair.1 lo staysAtB (fun j pos _ => absent j (after.trans pos))
    have readyAtK : localDone G i (node (r.stateAt k) i) := fun e owns =>
      ⟨stays.2 .search e (ready e owns).1,stays.2 .child e (ready e owns).2⟩
    exact disabled (complete_enabled fair.1 live stays.1 readyAtK)

end DistributedAlgorithms.LayeredBFS

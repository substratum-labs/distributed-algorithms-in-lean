import DistributedAlgorithms.IOA.AsyncLayeredBFSFinishBroadcast

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem local_notification_stays {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) (done : s.mode = .done) (marked : s.notified = true) :
    t.notified = true := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact marked
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact marked
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact marked
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,ready,_⟩ := move
      rw [done] at ready
      cases ready
    | complete =>
      obtain ⟨_,_,_,_,active,_⟩ := move
      rw [done] at active
      cases active
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    split
    · exact marked
    · cases m <;> simp only [handleFrame]
      case phase h => simp [phaseReceived,done,marked]
      case search h => unfold searchReceived; split <;> exact marked
      case answer h f => simp [answerReceived,done,marked]
      case done h f => simp [doneReceived,done,marked]
      case finished => simp [done,marked]

theorem notification_stays (run : r.IsExecution (network G root))
    {a b : Nat} (after : a ≤ b) {i : Node} (marked : (node (r.stateAt a) i).notified = true) :
    (node (r.stateAt b) i).notified = true := by
  induction after with
  | refl => exact marked
  | @step k _ ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        exact local_notification_stays (actor_step move) (notified_implies_done run k _ ih) ih
      · rwa [other_endpoint move here]

private theorem local_reported_iff {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) :
    t.reported = true ↔ s.reported = true ∨ ∃ p, a = .respond i p := by
  cases a with
  | invoke _ x => exact x.elim
  | respond j p =>
    obtain ⟨rfl,_,_,_,_,rfl⟩ := move
    simp
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    simp
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    simp
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,_,rfl⟩ := move
      unfold startLayer
      split <;> simp
    | complete =>
      obtain ⟨_,_,_,_,_,close⟩ := move
      unfold closeLayer at close
      split at close
      · split at close <;> subst t <;> simp [finishNotify]
      · obtain ⟨_,_,rfl⟩ := close
        simp [appendOn]
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    split
    · simp
    · cases m <;> simp only [handleFrame]
      case phase h =>
        unfold phaseReceived
        split
        · unfold startLayer
          split <;> simp
        · simp
      case search h => unfold searchReceived; split <;> simp [appendOn]
      case answer h f => simp only [answerReceived]; split <;> simp
      case done h f => simp only [doneReceived]; split <;> simp
      case finished => split <;> simp [finishNotify]

private theorem reported_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) (i : Node) :
    (node t i).reported = true ↔ (node s i).reported = true ∨ ∃ p, a = .respond i p := by
  by_cases here : actor G a = i
  · have localMove := actor_step move
    rw [here] at localMove
    exact local_reported_iff localMove
  · have absent : ¬ ∃ p, a = .respond i p := by
      rintro ⟨p,rfl⟩
      exact here rfl
    simp [other_endpoint move here,absent]

theorem node_reported_iff_occurrence (run : r.IsExecution (network G root)) (i : Node) (k : Nat) :
    (node (r.stateAt k) i).reported = true ↔
      ∃ j < k, ∃ p t, r.events.get? j = some (.respond i p,t) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      rw [same,ih]
      constructor
      · rintro ⟨j,earlier,p,t,occurs⟩
        exact ⟨j,earlier.trans (Nat.lt_succ_self _),p,t,occurs⟩
      · rintro ⟨j,earlier,p,t,occurs⟩
        have before : j < k := by
          by_contra! atOrAfter
          rw [show j = k by omega,hit] at occurs
          contradiction
        exact ⟨j,before,p,t,occurs⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,reported_step (run.2 _ _ _ hit) i,ih]
      constructor
      · rintro (⟨j,earlier,p,u,occurs⟩ | ⟨p,rfl⟩)
        · exact ⟨j,earlier.trans (Nat.lt_succ_self _),p,u,occurs⟩
        · exact ⟨k,Nat.lt_succ_self _,p,t,hit⟩
      · rintro ⟨j,earlier,p,u,occurs⟩
        by_cases same : j = k
        · subst j
          exact Or.inr ⟨p,congrArg Prod.fst (Option.some.inj (hit.symm.trans occurs))⟩
        · exact Or.inl ⟨j,by omega,p,u,occurs⟩

theorem node_reports_once (run : r.IsExecution (network G root)) {i : Node}
    {a b : Nat} {p q : Option Edge} {s t : Config Node Edge}
    (first : r.events.get? a = some (.respond i p,s)) (second : r.events.get? b = some (.respond i q,t)) :
    a = b := by
  have impossible {j k : Nat} {p q : Option Edge} {s t : Config Node Edge}
      (earlier : j < k) (low : r.events.get? j = some (.respond i p,s))
      (high : r.events.get? k = some (.respond i q,t)) : False := by
    have reported := (node_reported_iff_occurrence run i k).mpr ⟨j,earlier,p,s,low⟩
    obtain ⟨_,_,_,fresh,_,_⟩ := actor_step (run.2 _ _ _ high)
    change (node (r.stateAt k) i).reported = false at fresh
    rw [reported] at fresh
    contradiction
  rcases lt_trichotomy a b with earlier | same | later
  · exact (impossible earlier first second).elim
  · exact same
  · exact (impossible later second first).elim

variable [Countable Node] [Countable Edge]

private def outputTask (G : Wiring Node Edge) (root : Node) (i : Node) : (tasks G root).Task :=
  ⟨.inl i,.inr (.inr ())⟩

theorem notified_output_enabled (run : r.IsExecution (network G root)) (live : NoStops r)
    {k : Nat} {i : Node} (marked : (node (r.stateAt k) i).notified = true)
    (fresh : (node (r.stateAt k) i).reported = false) :
    (tasks G root).Enabled (outputTask G root i) (r.stateAt k) := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
    (PointToPoint.localTasks (endpoints G root) (processTasks G root)) (r.stateAt k) (.inl i) _).2
  refine ⟨.respond i (node (r.stateAt k) i).parent, {node (r.stateAt k) i with reported := true},
    ?_,rfl,actual_running run live k i,marked,fresh,rfl,rfl⟩
  change taskOf G i (.respond i (node (r.stateAt k) i).parent : Act Node Edge) = some (.inr (.inr ()))
  simp [taskOf]

theorem notified_node_eventually_reports (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {k : Nat} {i : Node} (marked : (node (r.stateAt k) i).notified = true) :
    ∃ j p t, r.events.get? j = some (.respond i p,t) := by
  by_contra! missing
  rcases fair.2 (outputTask G root i) with acts | off
  · obtain ⟨j,_,event,t,hit,member⟩ := acts k
    change taskOf G i event = some (.inr (.inr ())) at member
    cases event with
    | invoke _ x => exact x.elim
    | respond v p =>
      have same : v = i := by by_cases eq : v = i <;> simp_all [taskOf]
      exact missing j p t (same ▸ hit)
    | internal v cmd => by_cases here : v = i <;> simp [taskOf,here] at member
    | send e m => by_cases here : G.source e = i <;> simp [taskOf,here] at member
    | stop | receive => simp [taskOf] at member
  · obtain ⟨b,after,disabled⟩ := off k
    have fresh : (node (r.stateAt b) i).reported = false := by
      apply Bool.eq_false_of_not_eq_true
      intro marked
      obtain ⟨j,_,p,t,hit⟩ := (node_reported_iff_occurrence fair.1 i b).mp marked
      exact missing j p t hit
    exact disabled (notified_output_enabled fair.1 live (notification_stays fair.1 after marked) fresh)

theorem reachable_node_reports_once (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {b h : Nat} (finish : RootFinishesAt r root b h) {i : Node} {d : Nat} (walk : HopWalk G root i d) :
    ∃ j p t, r.events.get? j = some (.respond i p,t) ∧ p = (node (r.stateAt j) i).parent ∧
      ∀ k q u, r.events.get? k = some (.respond i q,u) → k = j := by
  obtain ⟨k,_,entry⟩ := root_finish_reaches_every_reachable_node fair live finish walk
  have notified : (node (r.stateAt (k+1)) i).notified = true := by rw [entry]; rfl
  obtain ⟨j,p,t,hit⟩ := notified_node_eventually_reports fair live notified
  obtain ⟨_,_,_,_,parent,_⟩ := actor_step (fair.1.2 _ _ _ hit)
  exact ⟨j,p,t,hit,parent,fun _ _ _ other => node_reports_once fair.1 other hit⟩

omit [Countable Node] [Countable Edge] in
/-- No output is possible at an unreachable node. A nonroot output
has an installed parent and a rooted walk witnessing its recorded depth. -/
theorem response_witnesses_reachability (run : r.IsExecution (network G root))
    {j : Nat} {i : Node} {p : Option Edge} {t : Config Node Edge}
    (hit : r.events.get? j = some (.respond i p,t)) :
    ∃ d, HopWalk G root i d := by
  by_cases atRoot : i = root
  · subst i
    exact ⟨0,.zero⟩
  · obtain ⟨_,_,notified,_,_,_⟩ := actor_step (run.2 _ _ _ hit)
    have done := notified_implies_done run j i notified
    obtain ⟨e,parent⟩ := nonroot_done_has_parent run atRoot done
    obtain ⟨_,g,_,depth⟩ := actual_parent_depth run j parent
    exact ⟨g+1,recorded_depth_has_walk run j i (g+1) depth⟩

variable [Fintype Edge] [Finite Node]

/-- End-to-end termination and reporting on a finite graph: the root
actually finishes with the exact minimum-hop distances, and every reachable
endpoint emits its stored parent exactly once, after that root finish. -/
theorem fair_layered_bfs_correct
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b h, RootFinishesAt r root b h ∧
      (∀ i d, (node (r.stateAt b) i).depth = some d ↔ i ∈ frontier G root d) ∧
      (∀ j i p t, r.events.get? j = some (.respond i p,t) → ∃ d, HopWalk G root i d) ∧
      ∀ i d, HopWalk G root i d →
        ∃ j > b, ∃ p t, r.events.get? j = some (.respond i p,t) ∧
          p = (node (r.stateAt j) i).parent ∧
          ∀ k q u, r.events.get? k = some (.respond i q,u) → k = j := by
  obtain ⟨b,h,finished,exactState⟩ := fair_run_reaches_exact_root_finish fair live
  refine ⟨b,h,finished,exactState,(fun _ _ _ _ => response_witnesses_reachability fair.1),?_⟩
  intro i d walk
  obtain ⟨j,p,t,hit,parent,unique⟩ := reachable_node_reports_once fair live finished walk
  have after : b < j := by
    by_contra! earlier
    obtain ⟨_,_,notified,_,_,_⟩ := actor_step (fair.1.2 _ _ _ hit)
    have terminal := terminal_node_implies_root_terminal fair.1 (notified_implies_done fair.1 j i notified)
    have before := done_persists fair.1 earlier terminal
    rw [finished.1] at before
    cases before
  exact ⟨j,after,p,t,hit,parent,unique⟩

end DistributedAlgorithms.LayeredBFS

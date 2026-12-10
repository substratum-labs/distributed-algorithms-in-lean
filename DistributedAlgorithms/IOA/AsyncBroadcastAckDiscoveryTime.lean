import DistributedAlgorithms.IOA.AsyncBroadcastAckChannelTime
import DistributedAlgorithms.IOA.AsyncBroadcastAckProgress
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root value input).Task → Option Duration}

def searchTask (G : Wiring Node Edge) (root : Node) (value : Nat) (input : Node → Nat)
    (e : Edge) : (tasks G root value input).Task := ⟨.inl (G.source e),.inl (⟨e,rfl⟩,0)⟩

private theorem on_search (e : Edge) (a : Act Node Edge) :
    (tasks G root value input).member (searchTask G root value input e) a ↔
      ∃ m, a = .send e (.search m) := by
  cases a with
  | send d packet =>
    change (∃ p : {edge : Edge // G.source edge = G.source e},
      Sum.inl (⟨e,rfl⟩, (0 : Fin 3)) = Sum.inl (p,sendKind packet) ∧ d = p.val) ↔ _
    constructor
    · rintro ⟨p,h,eq⟩
      have parts := Prod.mk.inj (Sum.inl.inj h)
      have port := parts.1
      subst p
      subst d
      cases packet with
      | search m => exact ⟨m,rfl⟩
      | answer ans => cases ans <;> simp [sendKind] at parts
    · rintro ⟨m,both⟩
      cases both
      exact ⟨⟨e,rfl⟩,rfl,rfl⟩
  | _ => simp [searchTask,tasks,PointToPoint.tasks,familyTaskPartition,PointToPoint.localTasks,processTasks]

theorem service_if_persistent (clock : r.Admissible (tasks G root value input) bound time)
    {job : (tasks G root value input).Task} {a : Nat} {cap : Duration}
    (deadline : bound job = some cap)
    (ready : Config Node Edge → Prop) (initial : ready (r.stateAt a))
    (enabled : ∀ j, ready (r.stateAt j) → (tasks G root value input).Enabled job (r.stateAt j))
    (stable : ∀ j act t, r.events.get? j = some (act,t) →
      ¬ (tasks G root value input).member job act → ready (r.stateAt j) → ready t) :
    ∃ j ≥ a, r.TaskOccurs (tasks G root value input) job j ∧ time (j+1) ≤ time a+cap.val := by
  classical
  obtain ⟨j,after,⟨act,t,hit,closure⟩,due,first⟩ := clock.firstClose deadline (enabled a initial)
  refine ⟨j,after,⟨act,t,hit,?_⟩,due⟩
  rcases closure with serves | off
  · exact serves
  · by_contra absent
    have stays (k : Nat) (later : a ≤ k) (within : k ≤ j) : ready (r.stateAt k) := by
      induction later with
      | refl => exact initial
      | @step n later prior =>
        have before := prior (Nat.le_of_succ_le within)
        cases seen : r.events.get? n with
        | none => simpa [Path.stateAt,seen] using before
        | some event =>
          obtain ⟨label,s⟩ := event
          have misses : ¬ (tasks G root value input).member job label :=
            fun mem => first n later (by omega) ⟨label,s,seen,Or.inl mem⟩
          rw [Path.poststate seen]
          exact stable n label s seen misses before
    have post := stable j act t hit absent (stays j after le_rfl)
    have still := enabled (j+1) (Path.poststate hit ▸ post)
    exact off (Path.poststate hit ▸ still)

private theorem search_ready_step (run : r.IsExecution (network G root value input)) (e : Edge)
    {j : Nat} {act : Act Node Edge} {t : Config Node Edge}
    (hit : r.events.get? j = some (act,t))
    (old : joined (r.stateAt j) (G.source e))
    (port : e ∈ outgoing G (G.source e) (node (r.stateAt j) (G.source e)))
    (unsent : (node (r.stateAt j) (G.source e)).sent e = false)
    (other : ¬ (tasks G root value input).member (searchTask G root value input e) act) :
    joined t (G.source e) ∧ e ∈ outgoing G (G.source e) (node t (G.source e)) ∧
      (node t (G.source e)).sent e = false := by
  have stable := joined_node_stable run (Nat.le_succ j) old
  rw [Path.poststate hit] at stable
  refine ⟨?_,?_,?_⟩
  · unfold joined at *
    rwa [stable.2]
  · unfold outgoing at *
    rwa [stable.1]
  · cases sent : (node t (G.source e)).sent e with
    | false => rfl
    | true =>
      have flag : (node (r.stateAt (j+1)) (G.source e)).sent e = true := by rwa [Path.poststate hit]
      obtain ⟨k,earlier,m,s,record⟩ := (sent_search_iff run e (j+1)).mp flag
      by_cases same : k = j
      · subst k
        rw [hit] at record
        have label := congrArg Prod.fst (Option.some.inj record)
        exact (other ((on_search e act).mpr ⟨m,label⟩)).elim
      · have already := (sent_search_iff run e j).mpr ⟨k,by omega,m,s,record⟩
        rw [already] at unsent
        contradiction

theorem search_sent_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) (e : Edge) {a : Nat} {ell : Duration}
    (deadline : bound (searchTask G root value input e) = some ell)
    (source : joined (r.stateAt a) (G.source e))
    (port : e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e))) :
    ∃ j m t, r.events.get? j = some (.send e (.search m),t) ∧ time (j+1) ≤ time a+ell.val := by
  cases sent : (node (r.stateAt a) (G.source e)).sent e with
  | true =>
    obtain ⟨j,prior,m,t,hit⟩ := (sent_search_iff run e a).mp sent
    exact ⟨j,m,t,hit,(clock.mono prior).trans le_self_add⟩
  | false =>
    let ready (s : Config Node Edge) :=
      joined s (G.source e) ∧ e ∈ outgoing G (G.source e) (node s (G.source e)) ∧
        (node s (G.source e)).sent e = false
    have enabled (j : Nat) (ok : ready (r.stateAt j)) :
        (tasks G root value input).Enabled (searchTask G root value input e) (r.stateAt j) := by
      let i := G.source e
      let memory := node (r.stateAt j) i
      obtain ⟨m,known⟩ := Option.isSome_iff_exists.mp ok.1
      apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root value input))
        (PointToPoint.localTasks (endpoints G root value input)
          (fun j => processTasks G root value (input j) j)) (r.stateAt j)
        (.inl i) (.inl (⟨e,rfl⟩,(0 : Fin 3)))).mpr
      exact ⟨.send e (.search m), {memory with sent := (Function.update memory.sent e true)},
        ⟨⟨e,rfl⟩,rfl,rfl⟩,ok.2.1,running run live j i,known,ok.2.2,rfl⟩
    have stable (k act t) (hit : r.events.get? k = some (act,t))
        (other : ¬ (tasks G root value input).member (searchTask G root value input e) act)
        (ok : ready (r.stateAt k)) : ready t :=
      search_ready_step run e hit ok.1 ok.2.1 ok.2.2 other
    obtain ⟨j,_,⟨act,t,hit,mem⟩,due⟩ :=
      service_if_persistent clock deadline ready ⟨source,port,sent⟩ enabled stable
    obtain ⟨m,rfl⟩ := (on_search e act).mp mem
    exact ⟨j,m,t,hit,due⟩

theorem search_discovers_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) (e : Edge) {a : Nat} {ell d : Duration}
    (sendBound : bound (searchTask G root value input e) = some ell)
    (receiveBound : bound (deliveryTask G root value input e) = some d)
    (source : joined (r.stateAt a) (G.source e)) :
    ∃ j, joined (r.stateAt j) (G.target e) ∧ time j ≤ time a + (ell.val+3*d.val) := by
  by_cases member : e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e))
  · obtain ⟨j,m,t,hit,due⟩ := search_sent_by run live clock e sendBound source member
    have queued : Packet.search m ∈ queue (r.stateAt (j+1)) e := by
      rw [Path.poststate hit,queue_sent (run.2 _ _ _ hit)]
      simp
    obtain ⟨k,_,s,received,earliest⟩ := queued_packet_by run clock e receiveBound queued
    have target := (first_search run live e ⟨k,Nat.lt_succ_self _,m,s,received⟩).1
    exact ⟨k+1,target,earliest.trans (by simpa [add_assoc] using add_le_add_left due (3*d.val))⟩
  · have excluded : (node (r.stateAt a) (G.source e)).parent.map G.reverse = some e := by
      by_contra off
      exact member (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,off⟩)
    have reached : joined (r.stateAt a) (G.target e) := by
      cases parent : (node (r.stateAt a) (G.source e)).parent with
      | none => simp [parent] at excluded
      | some p =>
        rw [parent] at excluded
        have eq : G.reverse p = e := Option.some.inj excluded
        rw [← eq,G.target_reverse]
        exact (((rooted_joined run a).2.2 _ source).2 p parent).2
    exact ⟨a,reached,le_self_add⟩

end DistributedAlgorithms.AsyncBroadcastAck

import DistributedAlgorithms.IOA.AsyncBroadcastAckDiscoveryTime
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root value input).Task → Option Duration}

def portTask (G : Wiring Node Edge) (root : Node) (value : Nat) (input : Node → Nat)
    (e : Edge) (kind : Fin 3) : (tasks G root value input).Task :=
  ⟨.inl (G.source e),.inl (⟨e,rfl⟩,kind)⟩

def outputTask (G : Wiring Node Edge) (root : Node) (value : Nat) (input : Node → Nat) :
    (tasks G root value input).Task := ⟨.inl root,.inr ()⟩

private theorem port_member (e : Edge) (kind : Fin 3) (a : Act Node Edge) :
    (tasks G root value input).member (portTask G root value input e kind) a ↔
      ∃ packet, a = .send e packet ∧ sendKind packet = kind := by
  cases a with
  | send wire packet =>
    change (∃ p : {d : Edge // G.source d = G.source e},
      Sum.inl (⟨e,rfl⟩,kind) = Sum.inl (p,sendKind packet) ∧ wire = p.val) ↔ _
    constructor
    · rintro ⟨p,en,other⟩
      have pk := Prod.mk.inj (Sum.inl.inj en)
      have same := pk.1
      subst p
      subst wire
      exact ⟨packet,rfl,pk.2.symm⟩
    · rintro ⟨m,en,flag⟩
      cases en
      exact ⟨⟨e,rfl⟩,by rw [flag],rfl⟩
  | _ => simp [portTask,tasks,PointToPoint.tasks,familyTaskPartition,PointToPoint.localTasks,processTasks]

private theorem output_member (a : Act Node Edge) :
    (tasks G root value input).member (outputTask G root value input) a ↔
      ∃ result, a = .respond root result := by
  cases a <;> simp [outputTask,tasks,PointToPoint.tasks,familyTaskPartition,PointToPoint.localTasks,processTasks]

private theorem locally_enabled (s : Config Node Edge) (component : PointToPoint.Component Node Edge)
    (job : (PointToPoint.localTasks (endpoints G root value input)
      (fun i => processTasks G root value (input i) i) component).Task) :
    (tasks G root value input).Enabled ⟨component,job⟩ s ↔
      (PointToPoint.localTasks (endpoints G root value input)
        (fun i => processTasks G root value (input i) i) component).Enabled job (s component) :=
  family_task_enabled_iff (PointToPoint.compatible (endpoints G root value input))
    (PointToPoint.localTasks (endpoints G root value input)
      (fun i => processTasks G root value (input i) i)) s component job

/-- The pending refusal persists until its
own send task takes the action. -/
theorem negative_sent_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) (wire : Edge) {a : Nat} {ell : Duration}
    (deadline : bound (portTask G root value input wire 1) = some ell)
    (pending : (node (r.stateAt a) (G.source wire)).refusals wire = true) :
    ∃ j t, r.events.get? j = some (.send wire (.answer .nonChild),t) ∧ time (j+1) ≤ time a+ell.val := by
  let i := G.source wire
  let ready (s : Config Node Edge) := (node s i).refusals wire = true
  have enabled (k : Nat) (holds : ready (r.stateAt k)) :
      (tasks G root value input).Enabled (portTask G root value input wire 1) (r.stateAt k) := by
    apply (locally_enabled (r.stateAt k) (.inl i) (.inl (⟨wire,rfl⟩,1))).mpr
    exact ⟨.send wire (.answer .nonChild),
      {node (r.stateAt k) i with refusals := (Function.update (node (r.stateAt k) i).refusals wire false)},
      ⟨⟨wire,rfl⟩,rfl,rfl⟩,rfl,running run live k i,holds,rfl⟩
  have stays (k act t) (hit : r.events.get? k = some (act,t))
      (other : ¬ (tasks G root value input).member (portTask G root value input wire 1) act)
      (holds : ready (r.stateAt k)) : ready t :=
    pending_refusal_step (run.2 _ _ _ hit) wire holds
      (fun eq => other ((port_member wire 1 act).mpr ⟨_,eq,rfl⟩))
  obtain ⟨j,_,⟨a,t,hit,member⟩,due⟩ :=
    service_if_persistent clock deadline ready pending enabled stays
  obtain ⟨m,rfl,classified⟩ := (port_member wire 1 _).mp member
  cases m with
  | search _ => simp [sendKind] at classified
  | answer reply =>
    cases reply with
    | childComplete _ => simp [sendKind] at classified
    | nonChild => exact ⟨j,t,hit,due⟩

omit [Countable Node] [Countable Edge] in
private theorem positive_completion_label (run : r.IsExecution (network G root value input))
    {j a : Nat} {act : Act Node Edge} {t : Config Node Edge}
    (hit : r.events.get? j = some (act,t)) {i : Node} (nonroot : i ≠ root)
    {parent : Edge} (recorded : (node (r.stateAt a) i).parent = some parent) (before : j ≤ a)
    (completes : Completion G i act) :
    ∃ result, act = .send (G.reverse parent) (.answer (.childComplete result)) := by
  have facts := owner_step (run.2 _ _ _ hit)
  cases act with
  | respond sender result =>
    have same : sender = i := completes
    subst sender
    exact (nonroot facts.2.1).elim
  | send wire m =>
    cases m with
    | search _ => exact completes.elim
    | answer reply =>
      cases reply with
      | nonChild => exact completes.elim
      | childComplete result =>
        have own : G.source wire = i := completes
        have sendsOn : (node (r.stateAt j) (G.source wire)).parent.map G.reverse = some wire :=
          facts.2.2.2.2.1
        rw [own] at sendsOn
        refine ⟨result,?_⟩
        cases hp : (node (r.stateAt j) i).parent with
        | none => simp [hp] at sendsOn
        | some old =>
          have atA := parent_persists run before hp
          have same : old = parent := Option.some.inj (atA.symm.trans recorded)
          subst old
          rw [hp] at sendsOn
          rw [← Option.some.inj sendsOn]
  | receive | stop | internal | invoke => exact completes.elim

/-- A ready child sends the result on the reverse of its immutable
parent link within its local deadline. The send may have happened earlier. -/
theorem positive_sent_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {i : Node} (nonroot : i ≠ root)
    {a : Nat} {parent : Edge} {ell : Duration} (wireSource : G.source (G.reverse parent) = i)
    (deadline : bound (portTask G root value input (G.reverse parent) 2) = some ell)
    (recorded : (node (r.stateAt a) i).parent = some parent)
    (allReplies : ready G i (node (r.stateAt a) i)) :
    ∃ j result t, r.events.get? j = some (.send (G.reverse parent) (.answer (.childComplete result)),t) ∧
      time (j+1) ≤ time a+ell.val := by
  let wire := G.reverse parent
  cases done : (node (r.stateAt a) i).completed with
  | true =>
    obtain ⟨j,early,act,t,hit,completes⟩ := completion_occurrence run a i done
    obtain ⟨result,rfl⟩ := positive_completion_label run hit nonroot recorded early.le completes
    exact ⟨j,result,t,hit,(clock.mono early).trans le_self_add⟩
  | false =>
    let allow (s : Config Node Edge) :=
      (node s i).parent = some parent ∧ ready G i (node s i) ∧ (node s i).completed = false
    have enabled (k : Nat) (conditions : allow (r.stateAt k)) :
        (tasks G root value input).Enabled (portTask G root value input wire 2) (r.stateAt k) := by
      let localNode := node (r.stateAt k) i
      let result := aggregate G (input i) i localNode
      have source : G.source wire = i := wireSource
      subst i
      apply (locally_enabled (r.stateAt k) (.inl (G.source wire)) (.inl (⟨wire,rfl⟩,2))).mpr
      exact ⟨.send wire (.answer (.childComplete result)),{localNode with completed := true},
        ⟨⟨wire,rfl⟩,rfl,rfl⟩,rfl,nonroot,running run live k _,conditions.2.2,
        by rw [conditions.1]; rfl,conditions.2.1,rfl,rfl⟩
    have stays (k act t) (hit : r.events.get? k = some (act,t))
        (other : ¬ (tasks G root value input).member (portTask G root value input wire 2) act)
        (before : allow (r.stateAt k)) : allow t := by
      have noComplete (occurs : Completion G i act) : False := by
        obtain ⟨result,label⟩ := positive_completion_label run hit nonroot before.1 le_rfl occurs
        exact other ((port_member wire 2 act).mpr ⟨_,label,rfl⟩)
      have stable := (ready_result_persists run (Nat.le_succ k) before.2.1).1
      rw [Path.poststate hit] at stable
      have kept := completion_unchanged (run.2 _ _ _ hit) i noComplete
      have parentStill := parent_persists run (Nat.le_succ k) before.1
      rw [Path.poststate hit] at parentStill
      exact ⟨parentStill,stable,kept.trans before.2.2⟩
    obtain ⟨j,_,⟨act,t,hit,belongs⟩,due⟩ :=
      service_if_persistent clock deadline allow ⟨recorded,allReplies,done⟩ enabled stays
    obtain ⟨m,rfl,classified⟩ := (port_member wire 2 _).mp belongs
    cases m with
    | search _ => simp [sendKind] at classified
    | answer response =>
      cases response with
      | nonChild => simp [sendKind] at classified
      | childComplete result => exact ⟨j,result,t,hit,due⟩

omit [Countable Node] [Countable Edge] in
private theorem root_completion_label (run : r.IsExecution (network G root value input))
    {k : Nat} {act : Act Node Edge} {t : Config Node Edge}
    (hit : r.events.get? k = some (act,t)) (finished : Completion G root act) :
    ∃ result, act = .respond root result := by
  have facts := owner_step (run.2 _ _ _ hit)
  cases act with
  | respond sender result =>
    have atRoot : sender = root := finished
    subst sender
    exact ⟨result,rfl⟩
  | send e p =>
    cases p with
    | search _ => exact finished.elim
    | answer reply =>
      cases reply with
      | nonChild => exact finished.elim
      | childComplete result =>
        have nonroot : G.source e ≠ root := facts.2.1
        exact (nonroot finished).elim
  | receive | stop | internal | invoke => exact finished.elim

theorem root_report_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {a : Nat} {ell : Duration}
    (deadline : bound (outputTask G root value input) = some ell)
    (allReplies : ready G root (node (r.stateAt a) root)) :
    ∃ j result t, r.events.get? j = some (.respond root result,t) ∧ time (j+1) ≤ time a+ell.val := by
  cases done : (node (r.stateAt a) root).completed with
  | true =>
    obtain ⟨j,early,act,t,hit,finished⟩ := completion_occurrence run a root done
    obtain ⟨result,rfl⟩ := root_completion_label run hit finished
    exact ⟨j,result,t,hit,(clock.mono early).trans le_self_add⟩
  | false =>
    let allow (s : Config Node Edge) := ready G root (node s root) ∧ (node s root).completed = false
    have enabled (k : Nat) (conditions : allow (r.stateAt k)) :
        (tasks G root value input).Enabled (outputTask G root value input) (r.stateAt k) := by
      let localNode := node (r.stateAt k) root
      let result := aggregate G (input root) root localNode
      apply (locally_enabled (r.stateAt k) (.inl root) (.inr ())).mpr
      exact ⟨.respond root result,{localNode with completed := true},⟨rfl,rfl⟩,rfl,rfl,
        running run live k _,conditions.2,conditions.1,rfl,rfl⟩
    have stays (k act t) (hit : r.events.get? k = some (act,t))
        (other : ¬ (tasks G root value input).member (outputTask G root value input) act)
        (before : allow (r.stateAt k)) : allow t := by
      have noComplete (occurs : Completion G root act) : False :=
        other ((output_member act).mpr (root_completion_label run hit occurs))
      have stable := (ready_result_persists run (Nat.le_succ k) before.1).1
      rw [Path.poststate hit] at stable
      have kept := completion_unchanged (run.2 _ _ _ hit) root noComplete
      exact ⟨stable,kept.trans before.2⟩
    obtain ⟨j,_,⟨act,t,hit,belongs⟩,due⟩ :=
      service_if_persistent clock deadline allow ⟨allReplies,done⟩ enabled stays
    obtain ⟨result,rfl⟩ := (output_member act).mp belongs
    exact ⟨j,result,t,hit,due⟩

/-- An actual sent answer reaches a stored reply slot within three
delivery deadlines, independent of queue traffic after it. -/
theorem reply_stored_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {j : Nat} {wire : Edge}
    {answer : Reply} {t : Config Node Edge} {d : Duration}
    (deadline : bound (deliveryTask G root value input wire) = some d)
    (sent : r.events.get? j = some (.send wire (.answer answer),t)) :
    ∃ k, ((node (r.stateAt k) (G.target wire)).replies (G.reverse wire)).isSome ∧
      time k ≤ time (j+1)+3*d.val := by
  have queued : Packet.answer answer ∈ queue (r.stateAt (j+1)) wire := by
    rw [Path.poststate sent,queue_sent (run.2 _ _ _ sent)]
    simp
  obtain ⟨k,_,s,hit,onTime⟩ := queued_packet_by run clock wire deadline queued
  obtain ⟨m,known⟩ := answer_records_reply run live hit
  exact ⟨k+1,Option.isSome_iff_exists.mpr ⟨m,by rwa [Path.poststate hit]⟩,onTime⟩

end DistributedAlgorithms.AsyncBroadcastAck

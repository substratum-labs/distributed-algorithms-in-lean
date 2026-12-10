import DistributedAlgorithms.IOA.AsyncSpanningTreeReport
import DistributedAlgorithms.IOA.AsyncSpanningTreeCount

namespace DistributedAlgorithms.AsyncSpanningTree

open IOA
open scoped NNReal ENNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

abbrev queue (s : Config Node Edge) (e : Edge) : List Unit := s (.inr e)

private def wire : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

theorem queue_other {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G root).step s a t) (other : wire a ≠ some e) :
    queue t e = queue s e := by
  have step : Participates (PointToPoint.fifo e : Automaton (List Unit) (Act Node Edge))
      (queue s e) a (queue t e) := move.2 (.inr e)
  cases a <;>
    simp_all [wire,Participates,PointToPoint.fifo,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

theorem queue_send {s t : Config Node Edge} {e : Edge}
    (move : (network G root).step s (.send e ()) t) : queue t e = queue s e++[()] := by
  have step : Participates (PointToPoint.fifo e : Automaton (List Unit) (Act Node Edge))
      (queue s e) (.send e ()) (queue t e) := move.2 (.inr e)
  have sent : ∃ m : Unit, queue t e = queue s e++[m] := by
    simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using step
  obtain ⟨⟨⟩,sent⟩ := sent
  exact sent

private theorem receive_discovers (run : r.IsExecution (network G root)) (live : NoStops r)
    {j : Nat} {e : Edge} {t : Config Node Edge} (hit : r.events.get? j = some (.receive e (),t)) :
    discovered root (G.target e) (node t (G.target e)) := by
  let i := G.target e
  by_cases atRoot : i = root
  · exact Or.inl atRoot
  · apply Or.inr
    cases before : (node (r.stateAt j) i).parent with
    | none =>
      have found := first_search_parent G root (owner_step (run.2 _ _ _ hit))
        (never_stopped run live j i) atRoot before
      exact Option.isSome_iff_exists.mpr ⟨e,found⟩
    | some pe =>
      exact Option.isSome_iff_exists.mpr ⟨pe,step_parent_persists (run.2 _ _ _ hit) before⟩

/-- Before its target discovers the root, an outgoing link contains
exactly the unique search if that search has been sent. -/
theorem queue_before_discovery (run : r.IsExecution (network G root)) (live : NoStops r)
    (e : Edge) (j : Nat) (unseen : ¬ discovered root (G.target e) (node (r.stateAt j) (G.target e))) :
    queue (r.stateAt j) e = if (node (r.stateAt j) (G.source e)).sent e then [()] else [] := by
  induction j with
  | zero =>
    have q : queue (r.stateAt 0) e = [] := run.1 (.inr e)
    have s : node (r.stateAt 0) (G.source e) = initial := run.1 (.inl (G.source e))
    rw [q,s]
    rfl
  | succ j ih =>
    have oldUnseen : ¬ discovered root (G.target e) (node (r.stateAt j) (G.target e)) :=
      fun prior => unseen (discovered_persists run (Nat.le_succ j) prior)
    have prev := ih oldUnseen
    cases hit : r.events.get? j with
    | none => simpa [Path.stateAt,hit] using prev
    | some x =>
      obtain ⟨a,t⟩ := x
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases off : wire a ≠ some e
      · rw [queue_other move off,prev,sent_effect move]
        cases a <;> simp_all [wire]
      · cases a <;> simp only [wire,Option.some.injEq,not_not,reduceCtorEq] at off
        case send d m =>
          subst d
          cases m
          have flag : (node (r.stateAt j) (G.source e)).sent e = false := (owner_step move).2.2.2.1
          rw [queue_send move,prev,sent_effect move]
          simp [flag]
        case receive d m =>
          subst d
          cases m
          rw [Path.poststate hit] at unseen
          exact (unseen (receive_discovers run live hit)).elim

variable [Countable Node] [Countable Edge]

def sendTask (G : Wiring Node Edge) (root : Node) (e : Edge) : (tasks G root).Task :=
  ⟨.inl (G.source e),.inl ⟨e,rfl⟩⟩

def deliveryTask (G : Wiring Node Edge) (root : Node) (e : Edge) : (tasks G root).Task :=
  ⟨.inr e,()⟩

def reportTask (G : Wiring Node Edge) (root i : Node) (e : Edge) : (tasks G root).Task :=
  ⟨.inl i,.inr e⟩

private theorem send_label (e : Edge) (a : Act Node Edge) :
    (tasks G root).member (sendTask G root e) a ↔ a = .send e () := by
  cases a with
  | send d packet =>
    cases packet
    change (∃ port : {d : Edge // G.source d = G.source e},
      Sum.inl ⟨e,rfl⟩ = Sum.inl port ∧ d = port.val) ↔ _
    constructor
    · rintro ⟨port,same,hd⟩
      have eq := Sum.inl.inj same
      subst port
      subst d
      rfl
    · intro eq
      cases eq
      exact ⟨⟨e,rfl⟩,rfl,rfl⟩
  | respond => simp [sendTask,tasks,PointToPoint.tasks,familyTaskPartition,PointToPoint.localTasks,processTasks]
  | _ => simp [sendTask,tasks,PointToPoint.tasks,familyTaskPartition,PointToPoint.localTasks,processTasks]

private theorem delivery_label (e : Edge) (a : Act Node Edge) :
    (tasks G root).member (deliveryTask G root e) a ↔ a = .receive e () := by
  change (∃ m : Unit, PointToPoint.port e a = some (.receive,m)) ↔ _
  cases a <;> simp [PointToPoint.port]

private theorem report_label (i : Node) (e : Edge) (a : Act Node Edge) :
    (tasks G root).member (reportTask G root i e) a ↔ a = .respond i e := by
  cases a <;> simp [reportTask,tasks,PointToPoint.tasks,familyTaskPartition,PointToPoint.localTasks,processTasks]
  case respond j d => simp [and_comm,eq_comm]

private theorem enabled_locally {s : Config Node Edge} (component : PointToPoint.Component Node Edge)
    (job : (PointToPoint.localTasks (endpoints G root) (processTasks G root) component).Task) :
    (tasks G root).Enabled ⟨component,job⟩ s ↔
      (PointToPoint.localTasks (endpoints G root) (processTasks G root) component).Enabled job (s component) :=
  family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
    (PointToPoint.localTasks (endpoints G root) (processTasks G root)) s component job

private theorem send_enabled {s : Config Node Edge} (e : Edge)
    (running : (node s (G.source e)).stopped = false)
    (active : discovered root (G.source e) (node s (G.source e)))
    (unsent : (node s (G.source e)).sent e = false)
    (outgoing : ∀ pe ∈ (node s (G.source e)).parent, e ≠ G.reverse pe) :
    (tasks G root).Enabled (sendTask G root e) s := by
  apply (enabled_locally (.inl (G.source e)) (.inl ⟨e,rfl⟩)).mpr
  exact ⟨.send e (),{node s (G.source e) with sent := (Function.update (node s (G.source e)).sent e true)},
    ⟨⟨e,rfl⟩,rfl,rfl⟩,rfl,running,active,unsent,outgoing,rfl⟩

private theorem delivery_enabled {s : Config Node Edge} (e : Edge) (pending : queue s e ≠ []) :
    (tasks G root).Enabled (deliveryTask G root e) s := by
  apply (enabled_locally (.inr e) ()).mpr
  exact (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port e)
    (fun m => (.receive e m : Act Node Edge)) (by intro m; simp [PointToPoint.port]) _).mpr pending

private theorem report_enabled {s : Config Node Edge} (i : Node) (e : Edge)
    (nonroot : i ≠ root) (running : (node s i).stopped = false)
    (unsaid : (node s i).reported = false) (parent : (node s i).parent = some e) :
    (tasks G root).Enabled (reportTask G root i e) s := by
  apply (enabled_locally (.inl i) (.inr e)).mpr
  exact ⟨.respond i e,{node s i with reported := true},⟨rfl,rfl⟩,rfl,nonroot,running,unsaid,parent,rfl⟩

variable {bound : (tasks G root).Task → Option Duration} {time : Nat → ℝ≥0}

/-- An enabled task with persistent readiness cannot close its deadline by
becoming disabled. It must produce an actual service event. -/
private theorem service_by (clock : r.Admissible (tasks G root) bound time)
    {job : (tasks G root).Task} {a : Nat} {cap : Duration} (deadline : bound job = some cap)
    (ready : Config Node Edge → Prop) (initial : ready (r.stateAt a))
    (enabled : ∀ j, ready (r.stateAt j) → (tasks G root).Enabled job (r.stateAt j))
    (stable : ∀ j act t, r.events.get? j = some (act,t) →
      ¬ (tasks G root).member job act → ready (r.stateAt j) → ready t) :
    ∃ j ≥ a, r.TaskOccurs (tasks G root) job j ∧ time (j+1) ≤ time a+cap.val := by
  classical
  obtain ⟨j,after,⟨act,t,hit,closes⟩,due,first⟩ := clock.firstClose deadline (enabled a initial)
  refine ⟨j,after,⟨act,t,hit,?_⟩,due⟩
  rcases closes with served | disabled
  · exact served
  · by_contra absent
    have stays (k) (before : a ≤ k) (within : k ≤ j) : ready (r.stateAt k) := by
      induction before with
      | refl => exact initial
      | @step n afterN ih =>
        have prior := ih (Nat.le_of_succ_le within)
        cases seen : r.events.get? n with
        | none => simpa [Path.stateAt,seen] using prior
        | some event =>
          obtain ⟨label,s⟩ := event
          have misses (mem : (tasks G root).member job label) : False :=
            first n afterN (by omega) ⟨label,s,seen,Or.inl mem⟩
          rw [Path.poststate seen]
          exact stable n label s seen misses prior
    have post := stable j act t hit absent (stays j after le_rfl)
    have still := enabled (j+1) (Path.poststate hit ▸ post)
    exact disabled (Path.poststate hit ▸ still)

theorem deliver_by (run : r.IsExecution (network G root))
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {a : Nat} {d : Duration}
    (deadline : bound (deliveryTask G root e) = some d) (queued : queue (r.stateAt a) e ≠ []) :
    ∃ j ≥ a, ∃ t, r.events.get? j = some (.receive e (),t) ∧ time (j+1) ≤ time a+d.val := by
  have stable (j act t) (hit : r.events.get? j = some (act,t))
      (other : ¬ (tasks G root).member (deliveryTask G root e) act)
      (old : queue (r.stateAt j) e ≠ []) : queue t e ≠ [] := by
    have move := run.2 _ _ _ hit
    by_cases relevant : wire act = some e
    · cases act <;> simp only [wire,Option.some.injEq,reduceCtorEq] at relevant
      case send d packet =>
        subst d
        cases packet
        rw [queue_send move]
        simp
      case receive d packet =>
        subst d
        cases packet
        exact (other ((delivery_label e _).mpr rfl)).elim
    · rw [queue_other move relevant]
      exact old
  obtain ⟨j,past,⟨act,t,hit,mem⟩,due⟩ := service_by clock deadline
    (fun s => queue s e ≠ []) queued (fun _ => delivery_enabled e) stable
  exact ⟨j,past,t,(delivery_label e _).mp mem ▸ hit,due⟩

private def searchReady (G : Wiring Node Edge) (root : Node) (e : Edge) (s : Config Node Edge) : Prop :=
  discovered root (G.source e) (node s (G.source e)) ∧
    (node s (G.source e)).sent e = false ∧
    ∀ pe ∈ (node s (G.source e)).parent, e ≠ G.reverse pe

theorem send_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {a : Nat} {ell : Duration}
    (deadline : bound (sendTask G root e) = some ell) (ready : searchReady G root e (r.stateAt a)) :
    ∃ j ≥ a, ∃ t, r.events.get? j = some (.send e (),t) ∧ time (j+1) ≤ time a+ell.val := by
  have enable (j) (ok : searchReady G root e (r.stateAt j)) :
      (tasks G root).Enabled (sendTask G root e) (r.stateAt j) :=
    send_enabled e (never_stopped run live j _) ok.1 ok.2.1 ok.2.2
  have stable (j act t) (hit : r.events.get? j = some (act,t))
      (other : ¬ (tasks G root).member (sendTask G root e) act)
      (old : searchReady G root e (r.stateAt j)) : searchReady G root e t := by
    have move := run.2 _ _ _ hit
    have state := Path.poststate hit
    refine ⟨state ▸ discovered_persists run (Nat.le_succ j) old.1,?_,?_⟩
    · rw [sent_effect move]
      cases act <;> simp only
      case send d m =>
        cases m
        have different : d ≠ e := fun same => other ((send_label e _).mpr (by rw [same]))
        simpa [different] using old.2.1
      all_goals exact old.2.1
    · intro pe mem
      rcases old.1 with base | known
      · have free := (parent_paths run (j+1)).1
        rw [state,← base] at free
        rw [free] at mem
        exact (Option.not_mem_none pe mem).elim
      · obtain ⟨prior,hp⟩ := Option.isSome_iff_exists.mp known
        have kept := step_parent_persists move hp
        have eq : pe = prior := Option.some.inj ((Option.mem_def.mp mem).symm.trans kept)
        exact old.2.2 pe (Option.mem_def.mpr (by rw [eq]; exact hp))
  obtain ⟨j,past,⟨act,t,hit,mem⟩,due⟩ := service_by clock deadline _ ready enable stable
  exact ⟨j,past,t,(send_label e _).mp mem ▸ hit,due⟩

/-- Discovery can advance by one graph hop within a send and a head
delivery deadline, regardless of which other search reaches that node first. -/
theorem discover_next_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {a : Nat} {ell d : Duration}
    (sendBound : bound (sendTask G root e) = some ell)
    (deliveryBound : bound (deliveryTask G root e) = some d)
    (source : discovered root (G.source e) (node (r.stateAt a) (G.source e))) :
    ∃ j, discovered root (G.target e) (node (r.stateAt j) (G.target e)) ∧
      time j ≤ time a+(ell.val+d.val) := by
  by_cases reached : discovered root (G.target e) (node (r.stateAt a) (G.target e))
  · exact ⟨a,reached,le_self_add⟩
  have deliver (b : Nat) (queued : queue (r.stateAt b) e ≠ []) (sentBy : time b ≤ time a+ell.val) :
      ∃ j, discovered root (G.target e) (node (r.stateAt j) (G.target e)) ∧
        time j ≤ time a+(ell.val+d.val) := by
    obtain ⟨j,_,t,hit,due⟩ := deliver_by run clock e deliveryBound queued
    refine ⟨j+1,?_,?_⟩
    · rw [Path.poststate hit]
      exact receive_discovers run live hit
    · simpa [add_assoc] using due.trans (add_le_add_left sentBy d.val)
  cases sent : (node (r.stateAt a) (G.source e)).sent e with
  | true =>
    apply deliver a _ le_self_add
    rw [queue_before_discovery run live e a reached]
    simp [sent]
  | false =>
    have ready : searchReady G root e (r.stateAt a) := by
      refine ⟨source,sent,?_⟩
      intro pe mem reverse
      have earlier := parent_is_discovered run (Option.mem_def.mp mem)
      have target : G.target e = G.source pe := by rw [reverse,G.target_reverse]
      exact reached (target.symm ▸ earlier)
    obtain ⟨j,_,t,hit,onTime⟩ := send_by run live clock e sendBound ready
    apply deliver (j+1) _ onTime
    rw [Path.poststate hit,queue_send (run.2 _ _ _ hit)]
    simp

omit [Countable Node] [Countable Edge] in
private theorem reported_before (run : r.IsExecution (network G root)) (i : Node)
    {a : Nat} (already : (node (r.stateAt a) i).reported = true) :
    ∃ j < a, ∃ e t, r.events.get? j = some (.respond i e,t) := by
  induction a with
  | zero =>
    have start : node (r.stateAt 0) i = initial := run.1 (.inl i)
    rw [start] at already
    contradiction
  | succ a ih =>
    cases hit : r.events.get? a with
    | none =>
      obtain ⟨j,earlier,e,t,seen⟩ := ih (by simpa [Path.stateAt,hit] using already)
      exact ⟨j,by omega,e,t,seen⟩
    | some event =>
      obtain ⟨act,t⟩ := event
      rw [Path.poststate hit,report_effect (run.2 _ _ _ hit)] at already
      cases act with
      | respond v e =>
        by_cases here : v = i
        · subst v
          exact ⟨a,by omega,e,t,hit⟩
        · obtain ⟨j,earlier,e,t,seen⟩ := ih (by simpa [here] using already)
          exact ⟨j,by omega,e,t,seen⟩
      | _ =>
        obtain ⟨j,earlier,e,t,seen⟩ := ih already
        exact ⟨j,by omega,e,t,seen⟩

theorem parent_report_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (i : Node) (nonroot : i ≠ root)
    {a : Nat} {ell : Duration} (reportBound : ∀ e, bound (reportTask G root i e) = some ell)
    (active : discovered root i (node (r.stateAt a) i)) :
    ∃ j e t, r.events.get? j = some (.respond i e,t) ∧ time (j+1) ≤ time a+ell.val := by
  obtain ⟨e,parent⟩ := Option.isSome_iff_exists.mp (active.resolve_left nonroot)
  cases reported : (node (r.stateAt a) i).reported with
  | true =>
    obtain ⟨j,earlier,d,t,hit⟩ := reported_before run i reported
    exact ⟨j,d,t,hit,(clock.mono (Nat.succ_le_of_lt earlier)).trans le_self_add⟩
  | false =>
    let ready (s : Config Node Edge) := (node s i).reported = false ∧ (node s i).parent = some e
    have enabled (j : Nat) (old : ready (r.stateAt j)) :
        (tasks G root).Enabled (reportTask G root i e) (r.stateAt j) :=
      report_enabled i e nonroot (never_stopped run live j i) old.1 old.2
    have stable (j act t) (hit : r.events.get? j = some (act,t))
        (other : ¬ (tasks G root).member (reportTask G root i e) act)
        (old : ready (r.stateAt j)) : ready t := by
      have move := run.2 _ _ _ hit
      refine ⟨?_,step_parent_persists move old.2⟩
      rw [report_effect move]
      cases act <;> simp only
      case respond v d =>
        by_cases here : v = i
        · subst v
          have before : (node (r.stateAt j) i).parent = some d := (owner_step move).2.2.2.2.1
          have same := Option.some.inj (before.symm.trans old.2)
          subst d
          exact (other ((report_label i e _).mpr rfl)).elim
        · simpa [here] using old.1
      all_goals exact old.1
    obtain ⟨j,_,⟨act,t,hit,belongs⟩,due⟩ := service_by clock (reportBound e) ready
      ⟨reported,parent⟩ enabled stable
    exact ⟨j,e,t,(report_label i e _).mp belongs ▸ hit,due⟩

/-- A directed walk from a distinguished source, with its exact hop count. -/
inductive Hops (G : Wiring Node Edge) (source : Node) : Nat → Node → Prop
  | zero : Hops G source 0 source
  | append {k : Nat} {e : Edge} : Hops G source k (G.source e) → Hops G source (k+1) (G.target e)

theorem discovered_by_hops (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {ell d : Duration}
    (sends : ∀ e, bound (sendTask G root e) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root e) = some d)
    {h : Nat} {i : Node} (walk : Hops G root h i) :
    ∃ j, discovered root i (node (r.stateAt j) i) ∧ time j ≤ (h : ℝ≥0)*(ell.val+d.val) := by
  induction walk with
  | zero => exact ⟨0,Or.inl rfl,by simp [clock.origin]⟩
  | @append k e _ ih =>
    obtain ⟨a,active,onTime⟩ := ih
    obtain ⟨j,here,due⟩ := discover_next_by run live clock e (sends e) (deliveries e) active
    refine ⟨j,here,due.trans ?_⟩
    have h := add_le_add_left onTime (ell.val+d.val)
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using h

/-- A nonroot's unique parent report has the deadline of any route to it.
In particular, shortest routes give the diameter bound even when the
chosen parent route is longer. -/
theorem report_within_hop_bound (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {ell d : Duration}
    (sends : ∀ e, bound (sendTask G root e) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root e) = some d)
    {i : Node} (nonroot : i ≠ root)
    (reports : ∀ e, bound (reportTask G root i e) = some ell)
    {h : Nat} (walk : Hops G root h i) :
    ∃ j e t, r.events.get? j = some (.respond i e,t) ∧
      time (j+1) ≤ (h : ℝ≥0)*(ell.val+d.val)+ell.val := by
  obtain ⟨a,active,limit⟩ := discovered_by_hops run live clock sends deliveries walk
  obtain ⟨j,e,t,hit,due⟩ := parent_report_by run live clock i nonroot reports active
  exact ⟨j,e,t,hit,due.trans (add_le_add_left limit ell.val)⟩

theorem report_timeUntil_le (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (domain : Nonempty (r.Clock fair bound)) {ell d : Duration}
    (sends : ∀ e, bound (sendTask G root e) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root e) = some d)
    {i : Node} (nonroot : i ≠ root)
    (reports : ∀ e, bound (reportTask G root i e) = some ell)
    {h : Nat} (walk : Hops G root h i) :
    ∃ (occurrence : r.EventOccurrence) (e : Edge) (t : Config Node Edge),
      r.events.get? occurrence.val = some (.respond i e,t) ∧
      r.timeUntil fair bound domain occurrence ≤ (((h : ℝ≥0)*(ell.val+d.val)+ell.val) : ℝ≥0∞) := by
  obtain ⟨first⟩ := domain
  obtain ⟨j,e,t,hit,_⟩ := report_within_hop_bound fair.1 live first.property sends deliveries nonroot reports walk
  let occurrence : r.EventOccurrence := ⟨j,by rw [hit]; rfl⟩
  refine ⟨occurrence,e,t,hit,?_⟩
  apply iSup_le
  intro clock
  obtain ⟨k,other,q,said,due⟩ := report_within_hop_bound fair.1 live clock.property sends deliveries
    nonroot reports walk
  have same := report_once fair.1 said hit
  apply ENNReal.coe_le_coe.mpr
  change clock.val (j+1) ≤ _
  rwa [same] at due

/-- A common upper bound on root-to-node shortest walks bounds all
actual reports in the worst admissible clock of a fair execution. -/
theorem reports_within_diameter (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (domain : Nonempty (r.Clock fair bound)) {ell d : Duration}
    (sends : ∀ e, bound (sendTask G root e) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root e) = some d)
    (reports : ∀ i e, bound (reportTask G root i e) = some ell)
    (D : Nat) (within : ∀ i, ∃ h ≤ D, Hops G root h i) :
    ∀ i, i ≠ root → ∃ (occurrence : r.EventOccurrence) (e : Edge) (t : Config Node Edge),
      r.events.get? occurrence.val = some (.respond i e,t) ∧
      r.timeUntil fair bound domain occurrence ≤ (((D : ℝ≥0)*(ell.val+d.val)+ell.val) : ℝ≥0∞) := by
  intro i nonroot
  obtain ⟨h,fits,walk⟩ := within i
  obtain ⟨j,e,t,hit,byHop⟩ :=
    report_timeUntil_le fair live domain sends deliveries nonroot (reports i) walk
  have cast : (h : ℝ≥0) ≤ ↑D := by exact_mod_cast fits
  have boundHop : (h : ℝ≥0)*(ell.val+d.val)+ell.val ≤ (D : ℝ≥0)*(ell.val+d.val)+ell.val := by
    gcongr
  exact ⟨j,e,t,hit,byHop.trans (ENNReal.coe_le_coe.mpr boundHop)⟩

end DistributedAlgorithms.AsyncSpanningTree

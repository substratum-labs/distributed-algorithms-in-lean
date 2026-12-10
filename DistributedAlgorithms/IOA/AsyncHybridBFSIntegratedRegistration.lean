import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedTree
import DistributedAlgorithms.IOA.AsyncHybridBFSParentUpdates

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def registrationLocal (s : LocalState Edge) : Registration.Local Edge :=
  ⟨s.search.work.parent,s.children,s.registrationPending⟩

def registrationPayload : Frame → Option Bool
  | .work (.register flag) => some flag
  | _ => none

def registrationState (s : Config Node Edge) : Registration.Config Node Edge
  | .inl i => registrationLocal (node s i)
  | .inr e => (transit s e).filterMap registrationPayload

def registrationAction (G : Wiring Node Edge) (t : Config Node Edge) :
    Act Node Edge → Option (Registration.Act Node Edge)
  | .send e (.work (.register flag)) => some (.send e flag)
  | .receive e (.work (.register flag)) => some (.receive e flag)
  | .receive e (.work (.search _)) => some (.invoke (G.target e) (node t (G.target e)).search.work.parent)
  | _ => none

omit [DecidableEq Edge] in
private theorem activation_keeps_registration (i : Node) (s : LocalState Edge) :
    registrationLocal (activate G b old i s) = registrationLocal s := by
  unfold activate
  split
  · rfl
  · simp only [registrationLocal,DelayedSeed.activate,DelayedSeed.project]
    split <;> rfl

private theorem engagement_keeps_registration (i : Node) (e : Edge) (s : LocalState Edge) :
    registrationLocal (engageOrAck G root i e s) = registrationLocal s := by
  unfold engageOrAck
  split <;> rfl

private theorem projected_search_updates_registration (i : Node) (e : Edge) (m : HybridBFS.Frame)
    (s : LocalState Edge) (here : G.target e = i) :
    registrationLocal (perform G b old parents i e (.search m) s) =
      Registration.changeParent G i (perform G b old parents i e (.search m) s).search.work.parent
        (registrationLocal s) := by
  classical
  let next := (DelayedSeed.acceptSearch G i b e m s.search).work.parent
  let updated := Registration.changeParent G i next (registrationLocal s)
  have chosenParent : updated.parent = next := by
    by_cases same : next = s.search.work.parent
    · change (Registration.changeParent G i next (registrationLocal s)).parent = next
      unfold Registration.changeParent
      have notDifferent : ¬ ((∀ d, next = some d → G.target d = i) ∧ next ≠ (registrationLocal s).parent) :=
        fun flag => flag.2 same
      rw [ite_eq_right notDifferent]
      exact same.symm
    · have valid : ∀ d, next = some d → G.target d = i := by
        intro d choice
        have selected : next = some e := by
          dsimp only [next,DelayedSeed.acceptSearch,HybridBFS.receive]
          split
          · rfl
          · exact (same (by simp_all [next,DelayedSeed.acceptSearch,HybridBFS.receive])).elim
        have equal := Option.some.inj (choice.symm.trans selected)
        exact equal.symm ▸ here
      exact Registration.selected_parent i next (registrationLocal s) valid
  have childBits : updated.children = s.children := by
    unfold updated Registration.changeParent
    split <;> rfl
  change (⟨next,s.children,updated.pending⟩ : Registration.Local Edge) = updated
  rw [← chosenParent,← childBits]

private theorem register_receive_projects (i : Node) (e : Edge) (flag : Bool) (s : LocalState Edge)
    (active : s.stopped = false) :
    registrationLocal (receiveWork G root b old parents i e (.register flag) s) =
      Registration.receiveFlag G e flag (registrationLocal s) := by
  simp only [receiveWork,active,Bool.false_eq_true,ite_false,engagement_keeps_registration]
  rfl

private theorem registration_work_step {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (running : s.stopped = false) :
    match a with
    | .send e (.work (.register flag)) =>
      Registration.localStep G i (registrationLocal s) (.send e flag) (registrationLocal t)
    | .receive e (.work (.register flag)) =>
      Registration.localStep G i (registrationLocal s) (.receive e flag) (registrationLocal t)
    | .receive e (.work (.search _)) =>
      Registration.localStep G i (registrationLocal s) (.invoke (G.target e) t.search.work.parent) (registrationLocal t)
    | _ => registrationLocal t = registrationLocal s := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    rfl
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    rfl
  | internal j cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact activation_keeps_registration i s
    | release =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := move
      rfl
  | send e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      rfl
    | work job =>
      cases job with
      | wake tag | search msg =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        rfl
      | register flag =>
        obtain ⟨here,_,_,tail,head,rfl⟩ := move
        exact ⟨here,tail,head,rfl⟩
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      rfl
    | work job =>
      obtain ⟨here,rfl⟩ := move
      cases job with
      | wake tag =>
        simp only [receiveWork,running,Bool.false_eq_true,ite_false,engagement_keeps_registration]
        simp only [perform]
        split
        · exact activation_keeps_registration i s
        · rfl
      | register flag => exact ⟨here,register_receive_projects i e flag s running⟩
      | search payload =>
        refine ⟨here,?_⟩
        have left := projected_search_updates_registration (G := G) (b := b) (old := old) (parents := parents) i e payload s here
        have parent (u : LocalState Edge) :
            (engageOrAck G root i e u).search.work.parent = u.search.work.parent := by
          unfold engageOrAck
          split <;> rfl
        simp only [receiveWork,running,Bool.false_eq_true,ite_false,engagement_keeps_registration,parent]
        exact left

private theorem endpoint_registration_role (i : Node) {a : Act Node Edge} {s : Config Node Edge}
    {label : Registration.Act Node Edge} (kept : registrationAction G s a = some label) :
    (process G root b old parents i).role a = (Registration.process G parents registered i).role label := by
  cases a with
  | invoke _ x => exact x.elim
  | respond | internal | stop => contradiction
  | send e frame =>
    cases frame with
    | acknowledgment => contradiction
    | work job =>
      cases job with
      | register flag => cases Option.some.inj kept; rfl
      | wake | search => contradiction
  | receive e frame =>
    cases frame with
    | acknowledgment => contradiction
    | work job =>
      cases job with
      | register flag => cases Option.some.inj kept; rfl
      | wake => contradiction
      | search payload =>
        cases Option.some.inj kept
        simp [process,Registration.process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

private theorem endpoint_registration_projection {s t : Config Node Edge} {a : Act Node Edge}
    (i : Node) (part : Participates (process G root b old parents i) (node s i) a (node t i))
    (active : (node s i).stopped = false) :
    match registrationAction G t a with
    | none => registrationLocal (node t i) = registrationLocal (node s i)
    | some label => Participates (Registration.process G parents registered i)
        (registrationLocal (node s i)) label (registrationLocal (node t i)) := by
  by_cases idle : (process G root b old parents i).role a = .absent
  · have unchanged : node t i = node s i := by simpa [Participates,idle] using part
    cases kept : registrationAction G t a with
    | none => rw [unchanged]
    | some label =>
      have role := endpoint_registration_role (G := G) (root := root) (b := b)
        (old := old) (parents := parents) (registered := registered) i kept
      simp [Participates,← role,idle,unchanged]
  · have move : localStep G root b old parents i (node s i) a (node t i) := by
      rw [Participates,ite_eq_right idle] at part
      exact part
    have projected := registration_work_step move active
    cases kept : registrationAction G t a with
    | none =>
      cases a with
      | invoke _ x => exact x.elim
      | stop | internal | respond => exact projected
      | send e frame | receive e frame =>
        cases frame with
        | acknowledgment => exact projected
        | work job => cases job <;> first | contradiction | exact projected
    | some label =>
      have role := endpoint_registration_role (G := G) (root := root) (b := b)
        (old := old) (parents := parents) (registered := registered) i kept
      change Participates (Registration.process G parents registered i)
        (registrationLocal (node s i)) label (registrationLocal (node t i))
      unfold Participates
      rw [← role,ite_eq_right idle]
      change Registration.localStep G i (registrationLocal (node s i)) label (registrationLocal (node t i))
      cases a with
      | invoke _ x => exact x.elim
      | stop | internal | respond => contradiction
      | send e frame =>
        cases frame with
        | acknowledgment => contradiction
        | work job =>
          cases job with
          | wake | search => contradiction
          | register flag => cases Option.some.inj kept; exact projected
      | receive e frame =>
        cases frame with
        | acknowledgment => contradiction
        | work job =>
          cases job with
          | wake => contradiction
          | register flag => cases Option.some.inj kept; exact projected
          | search payload =>
            cases Option.some.inj kept
            have here := move.1
            change Registration.localStep G i (registrationLocal (node s i))
              (.invoke (G.target e) (node t i).search.work.parent)
              (registrationLocal (node t i)) at projected
            rw [here] at projected ⊢
            exact projected

omit [DecidableEq Node] in
private theorem channel_registration_projection (e : Edge) {s t : Config Node Edge}
    {a : Act Node Edge} (part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) a (transit t e)) :
    match registrationAction G t a with
    | none => (transit t e).filterMap registrationPayload = (transit s e).filterMap registrationPayload
    | some label => Participates (PointToPoint.fifo e : Automaton (List Bool) (Registration.Act Node Edge))
        ((transit s e).filterMap registrationPayload) label ((transit t e).filterMap registrationPayload) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop | respond | internal =>
    have same : transit t e = transit s e := by simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    exact congrArg (List.filterMap registrationPayload) same
  | send d frame =>
    by_cases port : d = e
    · subst d
      have update : transit t e = transit s e ++ [frame] := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame with
      | acknowledgment => simp [registrationAction,registrationPayload,update,List.filterMap_append,List.filterMap_cons]
      | work job =>
        cases job with
        | wake | search => simp [registrationAction,registrationPayload,update,List.filterMap_append,List.filterMap_cons]
        | register flag =>
          change Participates (PointToPoint.fifo e : Automaton (List Bool) (Registration.Act Node Edge))
            ((transit s e).filterMap registrationPayload) (.send e flag) ((transit t e).filterMap registrationPayload)
          have physical : (transit t e).filterMap registrationPayload =
              (transit s e).filterMap registrationPayload ++ [flag] := by
            simp [update,List.filterMap_append,registrationPayload]
          cases flag <;> simp [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel,
            physical]
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame with
      | acknowledgment => exact congrArg (List.filterMap registrationPayload) same
      | work job =>
        cases job <;>
          simp [registrationAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]
  | receive d frame =>
    by_cases port : d = e
    · subst d
      have update : transit s e = frame :: transit t e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame with
      | acknowledgment => simp [registrationAction,registrationPayload,update,List.filterMap_cons]
      | work job =>
        cases job with
        | wake => simp [registrationAction,registrationPayload,update,List.filterMap_cons]
        | search payload =>
          simp [registrationAction,Participates,PointToPoint.port,LabeledFIFO.channel,
            update,List.filterMap_cons,registrationPayload]
        | register flag =>
          cases flag <;> simp [registrationAction,Participates,PointToPoint.port,LabeledFIFO.channel,
            SerialFIFO.single,SerialFIFO.channel,update,registrationPayload]
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame with
      | acknowledgment => exact congrArg (List.filterMap registrationPayload) same
      | work job =>
        cases job <;>
          simp [registrationAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]

private theorem registration_action_present (a : Registration.Act Node Edge) :
    (Registration.network G parents registered).role a ≠ .absent := by
  intro absent
  have absentAt := (familyRole_absent_iff _ _).mp absent
  cases a with
  | respond _ x | internal _ x => exact x.elim
  | invoke i _ | stop i =>
    have wrong := absentAt (.inl i)
    simp [PointToPoint.family_role,PointToPoint.role,PointToPoint.control,PointToPoint.listener] at wrong
  | send e _ =>
    have wrong := absentAt (.inl (G.source e))
    simp [PointToPoint.family_role,PointToPoint.role,PointToPoint.control] at wrong
  | receive e _ =>
    have wrong := absentAt (.inl (G.target e))
    simp [PointToPoint.family_role,PointToPoint.role,PointToPoint.control,PointToPoint.listener] at wrong

/-- One physical integrated event either projects to a registration
event or leaves the registration state unchanged. On a search reception
the local registration choice comes from that very receiver poststate. -/
theorem registration_projection_step {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root b old parents).step s a t) (running : ∀ i, (node s i).stopped = false)
    (registered : Edge → Bool) :
    match registrationAction G t a with
    | none => registrationState t = registrationState s
    | some label => (Registration.network G parents registered).step
        (registrationState s) label (registrationState t) := by
  cases kept : registrationAction G t a with
  | none =>
    funext component
    cases component with
    | inl i =>
      change registrationLocal (node t i) = registrationLocal (node s i)
      simpa only [kept] using endpoint_registration_projection (registered := registered) i (step.2 (.inl i)) (running i)
    | inr e =>
      change (transit t e).filterMap registrationPayload = (transit s e).filterMap registrationPayload
      simpa only [kept] using channel_registration_projection (G := G) e (step.2 (.inr e))
  | some label =>
    refine ⟨registration_action_present label,?_⟩
    intro component
    cases component with
    | inl i =>
      change Participates (Registration.process G parents registered i)
        (registrationLocal (node s i)) label (registrationLocal (node t i))
      simpa only [kept] using endpoint_registration_projection (registered := registered) i (step.2 (.inl i)) (running i)
    | inr e =>
      change Participates (PointToPoint.fifo e : Automaton (List Bool) (Registration.Act Node Edge))
        ((transit s e).filterMap registrationPayload) label ((transit t e).filterMap registrationPayload)
      simpa only [kept] using channel_registration_projection (G := G) e (step.2 (.inr e))

/-- The reverse-port registration invariant holds in the same
execution as search and acknowledgment traffic. -/
theorem actual_registration_prediction {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    ∀ e, Registration.predictedChild G (registrationState (r.stateAt n)) e =
      decide ((node (r.stateAt n) (G.target e)).search.work.parent = some e) := by
  induction n with
  | zero =>
    intro e
    have initial (i : Node) : node (r.stateAt 0) i = makeInitial G old parents i :=
      run.1 (.inl i)
    have empty (d : Edge) : transit (r.stateAt 0) d = [] := run.1 (.inr d)
    change ((transit (r.stateAt 0) (G.reverse e)).filterMap registrationPayload ++
      (node (r.stateAt 0) (G.target e)).registrationPending (G.reverse e)).foldl
      (fun _ flag => flag) ((node (r.stateAt 0) (G.source e)).children e) =
        decide ((node (r.stateAt 0) (G.target e)).search.work.parent = some e)
    simp [initial,empty,makeInitial]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have projection := registration_projection_step (run.2 _ _ _ hit) (actual_running run live n)
        (fun e => decide (parents (G.target e) = some e))
      rw [Path.poststate hit]
      cases kept : registrationAction G t a with
      | none =>
        simp only [kept] at projection
        intro e
        have atSource : (Registration.node (registrationState t) (G.target e)).parent =
            (Registration.node (registrationState (r.stateAt n)) (G.target e)).parent :=
          congrArg (fun s : Registration.Config Node Edge => (Registration.node s (G.target e)).parent) projection
        rw [projection]
        exact (ih e).trans (congrArg (fun parent => decide (parent = some e)) atSource.symm)
      | some regAct =>
        simp only [kept] at projection
        exact Registration.registration_step projection ih

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem erased_registration_empty {frames : List Frame} (workEmpty : frames.countP isWork = 0) :
    frames.filterMap registrationPayload = [] := by
  induction frames with
  | nil => rfl
  | cons first tail ih =>
    cases first with
    | work job => simp [isWork] at workEmpty
    | acknowledgment =>
      have empty := ih (by simpa [isWork] using workEmpty)
      simpa [registrationPayload] using empty

/-- A completion event of the integrated controller certifies reciprocal
physical child flags. No detached registration replay or scheduler is
required in the report safety argument. -/
theorem integrated_report_registrations_reciprocal
    {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ ∀ e, (node (r.stateAt n) (G.source e)).children e = true ↔
      (node (r.stateAt n) (G.target e)).search.work.parent = some e := by
  obtain ⟨owner,_,quiet⟩ := actual_report_no_work run live report
  refine ⟨owner,?_⟩
  intro e
  obtain ⟨_,_,localEmpty,wireEmpty⟩ := quiet (G.reverse e)
  rw [G.source_reverse] at localEmpty
  have correct := actual_registration_prediction run live n e
  change ((transit (r.stateAt n) (G.reverse e)).filterMap registrationPayload ++
    (node (r.stateAt n) (G.target e)).registrationPending (G.reverse e)).foldl
    (fun _ flag => flag) ((node (r.stateAt n) (G.source e)).children e) =
      decide ((node (r.stateAt n) (G.target e)).search.work.parent = some e) at correct
  simp only [localEmpty,erased_registration_empty wireEmpty,List.nil_append,List.foldl_nil] at correct
  rw [correct]
  simp



end DistributedAlgorithms.HybridBFS.Integrated


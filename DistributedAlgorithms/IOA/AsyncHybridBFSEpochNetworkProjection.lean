import DistributedAlgorithms.IOA.AsyncHybridBFSEpochClosure

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def blockFrame : Payload → Option Integrated.Frame
  | .work job => some (.work job)
  | .ack _ => some .acknowledgment
  | .finish => none

def blockAction : Act Node Edge → Option (Integrated.Act Node Edge)
  | .send e p => (blockFrame p.payload).map (.send e)
  | .receive e p => (blockFrame p.payload).map (.receive e)
  | .internal i (.block command) => some (.internal i command)
  | .internal i .close => some (.respond i ())
  | _ => none

def blockConfig (epoch : Nat) (s : Config Node Edge) : Integrated.Config Node Edge
  | .inl i => (phaseView epoch (node s i)).core
  | .inr e => (transit s e).filterMap (fun p => blockFrame p.payload)

structure InBlock (G : Wiring Node Edge) (root : Node) (epoch : Nat)
    (old : Node → Option Nat) (parents : Node → Option Edge) (s : Config Node Edge) : Prop where
  rootEpoch : (node s root).epoch = epoch
  running : ∀ i, (node s i).core.stopped = false
  unfinished : ∀ i, (node s i).finished = false
  epochBound : ∀ i, (node s i).epoch ≤ epoch
  dormant : ∀ i, (node s i).epoch < epoch → localDrained G i (node s i)
  depths : ∀ i, (phaseView epoch (node s i)).startDepth = old i
  parents_eq : ∀ i, (phaseView epoch (node s i)).startParent = parents i
  tagged : ∀ e p, p ∈ transit s e → p.epoch = epoch ∧ p.payload ≠ .finish

omit [DecidableEq Edge] in
theorem phase_view_current {s : Local Edge} (same : s.epoch = epoch) :
    phaseView epoch s = s := by
  simp [phaseView,same]

private theorem integrated_send_needs_pending {i : Node} {s t : Integrated.LocalState Edge} {e : Edge}
    {f : Integrated.Frame}
    (move : Integrated.localStep G root (blockAt width epoch) old parents i s (.send e f) t)
    (empty : Integrated.ready G i s)
    (acks : ∀ d, G.source d = i → s.acks d = 0) : False := by
  cases f with
  | acknowledgment =>
    obtain ⟨source,_,positive,_⟩ := move
    rw [acks e source] at positive
    omega
  | work job =>
    cases job with
    | wake tag =>
      obtain ⟨source,_,_,pending,_,_⟩ := move
      rw [(empty e source).1] at pending
      contradiction
    | search data =>
      obtain ⟨source,_,_,tail,pending,_⟩ := move
      rw [(empty e source).2.1] at pending
      contradiction
    | register flag =>
      obtain ⟨source,_,_,tail,pending,_⟩ := move
      rw [(empty e source).2.2.1] at pending
      contradiction

theorem block_send_current {s t : Config Node Edge} {e : Edge} {p : Packet}
    (valid : InBlock G root epoch old parents s)
    (move : (network G root width).step s (.send e p) t)
    (block : p.payload ≠ .finish) :
    p.epoch = epoch := by
  have physical : localStep G root width (G.source e) (node s (G.source e)) (.send e p)
      (node t (G.source e)) := actor_step move
  have tag := physical.2.1
  by_contra different
  have older : (node s (G.source e)).epoch < epoch := by
    have bounded := valid.epochBound (G.source e)
    omega
  have drained := valid.dormant (G.source e) older
  have incompatible (f : Integrated.Frame) (next : Integrated.LocalState Edge)
      (actual : inner G root width (G.source e) (node s (G.source e)) (.send e f) next) : False :=
    integrated_send_needs_pending actual drained.2.1 drained.2.2
  cases p with
  | mk tag body =>
    obtain ⟨_,_,physical⟩ := physical
    cases body with
    | finish => exact (block rfl).elim
    | work job => obtain ⟨_,next,actual,_⟩ := physical; exact incompatible _ next actual
    | ack bit => obtain ⟨_,_,next,actual,_⟩ := physical; exact incompatible _ next actual

theorem block_receive_current {s t : Config Node Edge} {e : Edge} {p : Packet}
    (valid : InBlock G root epoch old parents s)
    (move : (network G root width).step s (.receive e p) t) :
    p.epoch = epoch ∧ p.payload ≠ .finish := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.receive e p) (transit t e) := move.2 (.inr e)
  have wire : transit s e = p :: transit t e := by
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part
  exact valid.tagged e p (wire ▸ List.mem_cons_self)

private theorem phase_actor_projects {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (move : (network G root width).step s a t) (mapped : blockAction a = some label) :
    Integrated.localStep G root (blockAt width epoch) old parents (actor G a)
      (phaseView epoch (node s (actor G a))).core label (phaseView epoch (node t (actor G a))).core := by
  have actual := actor_step move
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | respond => contradiction
  | internal i c =>
    change localStep G root width i (node s i) (.internal i c) (node t i) at actual
    change Integrated.localStep G root (blockAt width epoch) old parents i
      (phaseView epoch (node s i)).core label (phaseView epoch (node t i)).core
    cases c with
    | advance | finish => contradiction
    | close =>
      cases Option.some.inj mapped
      obtain ⟨_,_,next,inside,post⟩ := actual
      have atRoot : i = root := inside.2.1
      have before : (node s i).epoch = epoch := atRoot ▸ valid.rootEpoch
      have after : (node t i).epoch = epoch := by rw [post]; exact before
      have depth := valid.depths i
      have parent := valid.parents_eq i
      rw [phase_view_current before] at depth parent ⊢
      rw [phase_view_current after,post]
      simpa only [before] using (inner_uses_local_snapshot i _ _ _ depth parent).mp inside
    | block command =>
      cases Option.some.inj mapped
      obtain ⟨_,_,next,inside,post⟩ := actual
      have before : (node s i).epoch = epoch := by
        cases command with
        | begin =>
          have atRoot : i = root := inside.2.1
          exact atRoot ▸ valid.rootEpoch
        | release =>
          by_contra different
          have bounded := valid.epochBound i
          have past : (node s i).epoch < epoch := by omega
          obtain ⟨e,engaged,_⟩ := inside.2.2.2.2
          rw [(valid.dormant i past).1] at engaged
          contradiction
      have after : (node t i).epoch = epoch := by rw [post]; exact before
      have depth := valid.depths i
      have parent := valid.parents_eq i
      rw [phase_view_current before] at depth parent ⊢
      rw [phase_view_current after,post]
      simpa only [before] using (inner_uses_local_snapshot i _ _ _ depth parent).mp inside
  | send e p =>
    change localStep G root width (G.source e) (node s (G.source e)) (.send e p)
      (node t (G.source e)) at actual
    cases p with
    | mk tag body =>
      have activeTag := block_send_current valid move (by
        intro finish
        change body = .finish at finish
        subst body
        contradiction)
      change tag = epoch at activeTag
      have same : (node s (G.source e)).epoch = epoch := actual.2.1.symm.trans activeTag
      have depth := valid.depths (G.source e)
      have parent := valid.parents_eq (G.source e)
      rw [phase_view_current same] at depth parent
      cases body with
      | finish => contradiction
      | work job =>
        cases Option.some.inj mapped
        obtain ⟨_,_,_,next,inside,post⟩ := actual
        have after : (node t (G.source e)).epoch = epoch := by rw [post]; exact same
        change Integrated.localStep G root (blockAt width epoch) old parents (G.source e)
          (phaseView epoch (node s (G.source e))).core (.send e (.work job))
          (phaseView epoch (node t (G.source e))).core
        rw [phase_view_current same,phase_view_current after,post]
        simpa only [same] using (inner_uses_local_snapshot _ _ _ _ depth parent).mp inside
      | ack bit =>
        cases Option.some.inj mapped
        obtain ⟨_,_,_,_,next,inside,post⟩ := actual
        have after : (node t (G.source e)).epoch = epoch := by rw [post]; exact same
        change Integrated.localStep G root (blockAt width epoch) old parents (G.source e)
          (phaseView epoch (node s (G.source e))).core (.send e .acknowledgment)
          (phaseView epoch (node t (G.source e))).core
        rw [phase_view_current same,phase_view_current after,post]
        simpa only [same] using (inner_uses_local_snapshot _ _ _ _ depth parent).mp inside
  | receive e p =>
    have receiveTag := (block_receive_current valid move).1
    cases p with
    | mk tag body =>
      change tag = epoch at receiveTag
      subst tag
      cases body with
      | finish => contradiction
      | work job =>
        cases Option.some.inj mapped
        have localMove : localStep G root width (G.target e) (node s (G.target e))
            (.receive e ⟨epoch,.work job⟩) (node t (G.target e)) := actual
        have resetAllowed (past : (node s (G.target e)).epoch < epoch) :
            G.target e ≠ root ∧ localDrained G (G.target e) (node s (G.target e)) := by
          refine ⟨?_,valid.dormant _ past⟩
          intro atRoot
          rw [atRoot,valid.rootEpoch] at past
          omega
        obtain ⟨atEpoch,_,_,inside⟩ := project_current_work_receive localMove
          (valid.running _) (valid.unfinished _) (valid.epochBound _) resetAllowed
          (valid.depths _) (valid.parents_eq _)
        change Integrated.localStep G root (blockAt width epoch) old parents (G.target e)
          (phaseView epoch (node s (G.target e))).core (.receive e (.work job))
          (phaseView epoch (node t (G.target e))).core
        rwa [phase_view_current atEpoch]
      | ack bit =>
        cases Option.some.inj mapped
        have localMove : localStep G root width (G.target e) (node s (G.target e))
            (.receive e ⟨epoch,.ack bit⟩) (node t (G.target e)) := actual
        change Integrated.localStep G root (blockAt width epoch) old parents (G.target e)
          (phaseView epoch (node s (G.target e))).core (.receive e .acknowledgment)
          (phaseView epoch (node t (G.target e))).core
        by_cases same : (node s (G.target e)).epoch = epoch
        · have after : (node t (G.target e)).epoch = epoch := by
            rw [localMove.2]
            simp [receivePacket,valid.running,valid.unfinished,same]
          rw [phase_view_current same,phase_view_current after]
          exact (project_current_acknowledgment localMove (valid.running _) (valid.unfinished _) same).2
        · have unchanged : node t (G.target e) = node s (G.target e) := by
            rw [localMove.2]
            simp [receivePacket,valid.running,valid.unfinished,Ne.symm same]
          have older : (node s (G.target e)).epoch < epoch := by
            have bounded := valid.epochBound (G.target e)
            omega
          rw [unchanged]
          exact ⟨rfl,by simp [phaseView,older,reset]⟩

private theorem projected_roles (c : PointToPoint.Component Node Edge) {a : Act Node Edge}
    {label : Integrated.Act Node Edge} (mapped : blockAction a = some label) :
    PointToPoint.role G.toTopology c a = .absent ↔ PointToPoint.role G.toTopology c label = .absent := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | respond => contradiction
  | internal i command =>
    cases command with
    | advance | finish => contradiction
    | block c =>
      cases Option.some.inj mapped
      rfl
    | close =>
      cases Option.some.inj mapped
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
  | send e p | receive e p =>
    cases p with
    | mk tag body =>
      cases body with
      | finish => contradiction
      | work | ack => cases Option.some.inj mapped; rfl

theorem phase_endpoint_projects {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (step : (network G root width).step s a t) (mapped : blockAction a = some label) (i : Node) :
    Participates (Integrated.process G root (blockAt width epoch) old parents i)
      (Integrated.node (blockConfig epoch s) i) label (Integrated.node (blockConfig epoch t) i) := by
  have role := projected_roles (G := G) (.inl i) mapped
  change (process G root width i).role a = .absent ↔
    (Integrated.process G root (blockAt width epoch) old parents i).role label = .absent at role
  by_cases here : actor G a = i
  · subst i
    have active : (process G root width (actor G a)).role a ≠ .absent := by
      cases a with
      | invoke _ impossible => exact impossible.elim
      | send | receive | internal | respond | stop =>
        simp [actor,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    rw [Participates,ite_eq_right (fun absent => active (role.mpr absent))]
    exact phase_actor_projects valid step mapped
  · have idle : (process G root width i).role a = .absent := by
      cases a with
      | invoke _ impossible => exact impossible.elim
      | send | receive | internal | respond | stop =>
        simp only [actor] at here
        simp [here,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    rw [Participates,ite_eq_left (role.mp idle)]
    change (phaseView epoch (node t i)).core = (phaseView epoch (node s i)).core
    rw [other_endpoint step here]

omit [DecidableEq Node] [DecidableEq Edge] in
private def wireView (packets : List Packet) : List Integrated.Frame :=
  packets.filterMap (fun p => blockFrame p.payload)

omit [DecidableEq Node] in
private theorem phase_fifo_projects (e : Edge) {s t : List Packet}
    {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge)) s a t)
    (mapped : blockAction a = some label) :
    Participates (PointToPoint.fifo e : Automaton (List Integrated.Frame) (Integrated.Act Node Edge))
      (wireView s) label (wireView t) := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | respond => contradiction
  | internal i cmd =>
    have same : t = s := by simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    cases cmd with
    | advance | finish => contradiction
    | block c => cases Option.some.inj mapped; simp [Participates,PointToPoint.port,LabeledFIFO.channel,same]
    | close => cases Option.some.inj mapped; simp [Participates,PointToPoint.port,LabeledFIFO.channel,same]
  | send d p =>
    obtain ⟨tag,body⟩ := p
    by_cases target : d = e
    · subst d
      have appended : t = s ++ [⟨tag,body⟩] := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases body with
      | finish => contradiction
      | work | ack =>
        cases Option.some.inj mapped
        simp [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,
          SerialFIFO.channel,wireView,appended,blockFrame]
    · have same : t = s := by simpa [Participates,PointToPoint.port,LabeledFIFO.channel,target] using part
      cases body with
      | finish => contradiction
      | work | ack =>
        cases Option.some.inj mapped
        simp [Participates,PointToPoint.port,LabeledFIFO.channel,target,same]
  | receive d p =>
    obtain ⟨tag,body⟩ := p
    by_cases target : d = e
    · subst d
      have removed : s = ⟨tag,body⟩ :: t := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases body with
      | finish => contradiction
      | work | ack =>
        cases Option.some.inj mapped
        simp [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,
          SerialFIFO.channel,wireView,removed,blockFrame]
    · have same : t = s := by simpa [Participates,PointToPoint.port,LabeledFIFO.channel,target] using part
      cases body with
      | finish => contradiction
      | work | ack =>
        cases Option.some.inj mapped
        simp [Participates,PointToPoint.port,LabeledFIFO.channel,target,same]

/-- Every ordinary physical action of a phase is a legal network step of
the integrated single-block protocol, including the shared FIFO update. -/
theorem phase_network_projects {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (step : (network G root width).step s a t) (mapped : blockAction a = some label) :
    (Integrated.network G root (blockAt width epoch) old parents).step
      (blockConfig epoch s) label (blockConfig epoch t) := by
  constructor
  · intro absent
    apply step.1
    apply (familyRole_absent_iff _ _).mpr
    intro c
    have away := (familyRole_absent_iff _ _).mp absent c
    rw [PointToPoint.family_role] at away ⊢
    exact (projected_roles c mapped).mpr away
  · intro component
    cases component with
    | inl i => exact phase_endpoint_projects valid step mapped i
    | inr e => exact phase_fifo_projects e (step.2 (.inr e)) mapped


end DistributedAlgorithms.HybridBFS.Epochs


import DistributedAlgorithms.IOA.AsyncHybridBFSEpochDecision
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTasks

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

private theorem projected_local_enabled {s : Config Node Edge}
    (valid : InBlock G root epoch old parents s) (i : Node)
    {a : Integrated.Act Node Edge} {t : Integrated.LocalState Edge}
    (owner : LocallyControlled (Integrated.process G root (blockAt width epoch) old parents i) a)
    (move : Integrated.localStep G root (blockAt width epoch) old parents i
      (phaseView epoch (node s i)).core a t) :
    ∃ action next, LocallyControlled (process G root width i) action ∧
      localStep G root width i (node s i) action next := by
  have lift (current : (node s i).epoch = epoch) :
      inner G root width i (node s i) a t := by
    have depth := valid.depths i
    have parent := valid.parents_eq i
    rw [phase_view_current current] at depth parent move
    apply (inner_uses_local_snapshot i _ _ _ depth parent).mpr
    simpa only [current] using move
  have currentIfRoot (atRoot : i = root) : (node s i).epoch = epoch := atRoot ▸ valid.rootEpoch
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | receive =>
    simp [LocallyControlled,Integrated.process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] at owner
    split at owner <;> contradiction
  | respond j result =>
    cases result
    have same : j = i := move.1
    exact ⟨.internal j .close,{node s i with core := t},
      by simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,same],
      same,valid.unfinished i,t,lift (currentIfRoot move.2.1),rfl⟩
  | internal j c =>
    cases c with
    | begin =>
      have same : j = i := move.1
      exact ⟨.internal j (.block .begin),{node s i with core := t},
        by simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,same],
        same,valid.unfinished i,t,lift (currentIfRoot move.2.1),rfl⟩
    | release =>
      have atEpoch : (node s i).epoch = epoch := by
        by_contra diff
        have bound := valid.epochBound i
        have older : (node s i).epoch < epoch := by omega
        obtain ⟨e,held,_⟩ := move.2.2.2.2
        simp [phaseView,older,reset] at held
      have same : j = i := move.1
      exact ⟨.internal j (.block .release),{node s i with core := t},
        by simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,same],
        same,valid.unfinished i,t,lift atEpoch,rfl⟩
  | send e frame =>
    cases frame with
    | acknowledgment =>
      have atEpoch : (node s i).epoch = epoch := by
        by_contra diff
        have bound := valid.epochBound i
        have older : (node s i).epoch < epoch := by omega
        have positive := move.2.2.1
        simp [phaseView,older,reset] at positive
      have source : G.source e = i := move.1
      exact ⟨.send e ⟨epoch,.ack (node s i).found⟩,{node s i with core := t},
        by simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,source],
        source,atEpoch.symm,valid.unfinished i,rfl,t,lift atEpoch,rfl⟩
    | work job =>
      have atEpoch : (node s i).epoch = epoch := by
        by_contra diff
        have bound := valid.epochBound i
        have older : (node s i).epoch < epoch := by omega
        cases job with
        | wake tag =>
          have pending := move.2.2.2.1
          simp [phaseView,older,reset] at pending
        | search payload =>
          obtain ⟨tail,pending,_⟩ := move.2.2.2
          simp [phaseView,older,reset] at pending
        | register flag =>
          obtain ⟨tail,pending,_⟩ := move.2.2.2
          simp [phaseView,older,reset] at pending
      have source : G.source e = i := by cases job <;> exact move.1
      exact ⟨.send e ⟨epoch,.work job⟩,{node s i with core := t},
        by simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,source],
        source,atEpoch.symm,valid.unfinished i,t,lift atEpoch,rfl⟩

variable [Countable Node] [Countable Edge]

private theorem physical_endpoint_enabled {s : Config Node Edge} {i : Node}
    {a : Act Node Edge} {t : Local Edge}
    (owner : LocallyControlled (process G root width i) a)
    (move : localStep G root width i (node s i) a t) :
    ∃ c, (tasks G root width).Enabled c s := by
  let P := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
  obtain ⟨c,member⟩ := ((processTasks G root width i).covers a).mp owner
  exact ⟨⟨.inl i,c⟩, (family_task_enabled_iff
    (PointToPoint.compatible (endpoints G root width)) P s (.inl i) c).mpr ⟨a,t,member,move⟩⟩

/-- If every actual controlled task is disabled, all tasks of the
projected block are disabled at the same boundary. -/
theorem physical_disabled_projects {s : Config Node Edge}
    (valid : InBlock G root epoch old parents s)
    (disabled : ∀ c, ¬ (tasks G root width).Enabled c s) :
    ∀ c, ¬ (Integrated.tasks G root (blockAt width epoch) old parents).Enabled c (blockConfig epoch s) := by
  intro c en
  obtain ⟨component,task⟩ := c
  let blockEndpoints := Integrated.endpoints G root (blockAt width epoch) old parents
  let blockTasks := PointToPoint.localTasks blockEndpoints (Integrated.processTasks G root (blockAt width epoch) old parents)
  have localEnabled := (family_task_enabled_iff (PointToPoint.compatible blockEndpoints)
    blockTasks (blockConfig epoch s) component task).mp en
  cases component with
  | inl i =>
    obtain ⟨a,t,member,move⟩ := localEnabled
    have memberAt : (Integrated.processTasks G root (blockAt width epoch) old parents i).member task a := member
    have owner := ((Integrated.processTasks G root (blockAt width epoch) old parents i).covers a).mpr
      ⟨task,memberAt⟩
    obtain ⟨physical,post,controls,legal⟩ := projected_local_enabled valid i owner move
    obtain ⟨c,enabled⟩ := physical_endpoint_enabled controls legal
    exact disabled c enabled
  | inr e =>
    cases task
    have projectedNonempty : Integrated.transit (blockConfig epoch s) e ≠ [] :=
      (LabeledFIFO.deliveryTask_enabled_iff (Act := Integrated.Act Node Edge) (PointToPoint.port e)
        (PointToPoint.Action.receive e) (fun frame => by simp [PointToPoint.port]) _).mp localEnabled
    have physicalNonempty : transit s e ≠ [] := by
      intro empty
      apply projectedNonempty
      change (transit s e).filterMap _ = []
      rw [empty]
      rfl
    let P := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    have physicalEnabled := (LabeledFIFO.deliveryTask_enabled_iff (Act := Act Node Edge)
      (PointToPoint.port e) (PointToPoint.Action.receive e) (fun packet => by simp [PointToPoint.port])
      (transit s e)).mpr physicalNonempty
    exact disabled ⟨.inr e,()⟩ ((family_task_enabled_iff
      (PointToPoint.compatible (endpoints G root width)) P s (.inr e) ()).mpr physicalEnabled)

theorem root_decision_enabled {s : Config Node Edge}
    (cut : ClosedCut G root s) (running : (node s root).core.stopped = false) :
    ∃ c, (tasks G root width).Enabled c s := by
  have controlled (c : Command) :
      LocallyControlled (process G root width root) (.internal root c) := by
    simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
  cases flag : (node s root).found
  · exact physical_endpoint_enabled (controlled .finish)
      ⟨rfl,rfl,running,cut.unfinished _,cut.reported,flag,cut.drained _,rfl⟩
  · exact physical_endpoint_enabled (controlled .advance)
      ⟨rfl,rfl,running,cut.unfinished _,cut.reported,flag,cut.drained _,rfl⟩


end DistributedAlgorithms.HybridBFS.Epochs


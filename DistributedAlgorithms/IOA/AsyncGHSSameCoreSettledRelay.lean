import DistributedAlgorithms.IOA.AsyncGHSIncidentImportRank
import DistributedAlgorithms.IOA.AsyncGHSIncidentRestartHistory
import DistributedAlgorithms.IOA.AsyncGHSSettledSnapshotCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- An already stored core and its settled reinstall have distinct
physical origins. Their deliveries are in service order, even when
the earlier and later installations used different input links. -/
theorem settled_reinstall_retains_distinct_ordered_inputs
    (run : r.IsExecution (network W.toLinks))
    {stage i p level core tail t}
    (handled : r.events.get? stage = some (.internal i (),t))
    (head : (r.stateAt stage (.inl i)).inbox = (p,.initiate level core .settled) :: tail)
    (held : (r.stateAt stage (.inl i)).core = some core) :
    ∃ previousParent, W.source previousParent = i ∧
      ∃ previous : ParentInstallation W.toLinks r stage previousParent,
        previous.core = core ∧
        ∃ old : InstallationOrigin W.toLinks r previous.installation,
          ∃ new : InstallationOrigin W.toLinks r stage,
            old.wire = W.reverse previousParent ∧ new.wire = W.reverse p ∧
            new.level = level ∧ new.core = core ∧ new.mode = .settled ∧
            new.sentAt < stage ∧ old.deliveredAt < new.deliveredAt ∧
            old.sentAt ≠ new.sentAt ∧
            (previousParent = p → old.sentAt < new.sentAt) := by
  obtain ⟨j,_,u,previousParent,mode,rest,event,atHead,parent⟩ :=
    stored_core_parent_has_initiate run stage held
  have owner : W.source previousParent = i :=
    (inbox_packet_has_receive run j (atHead ▸ List.mem_cons_self ..)).1
  have parentAtOwner : (r.stateAt stage (.inl (W.source previousParent))).parent =
      some previousParent := by rwa [owner]
  obtain ⟨previous⟩ := latest_parent_has_precise_initiate run parentAtOwner
  have oldCore := previous.coreAtObservation
  rw [owner] at oldCore
  obtain ⟨s,oldLevel,name,oldMode,oldTail,oldService,oldHead⟩ := previous.actual
  obtain ⟨old,oldWire⟩ := installation_has_origin_on_input_wire run oldService oldHead
  obtain ⟨d,ds,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a,ad,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  have target : W.target (W.reverse p) = i :=
    (W.target_reverse p).trans (inbox_packet_has_receive run stage (head ▸ List.mem_cons_self ..)).1
  let new : InstallationOrigin W.toLinks r stage :=
    ⟨W.reverse p,level,core,.settled,a,d,u,v,t,labels,sent,received,by rwa [target],
      by rwa [W.reverse_reverse,target],ordinal⟩
  have sameReceiver : W.target old.wire = W.target new.wire := by
    rw [oldWire,W.target_reverse,owner]
    exact target.symm
  have delivery := old.delivery_lt_of_same_receiver run new previous.installedBeforeObservation
    sameReceiver
  have distinct : old.sentAt ≠ new.sentAt :=
    fun eq => previous.installedBeforeObservation.ne (old.same_send_same_service run new eq)
  refine ⟨previousParent,owner,previous,Option.some.inj (oldCore.symm.trans held),
    old,new,oldWire,rfl,rfl,rfl,rfl,ad.trans ds,delivery,distinct,?_⟩
  intro sameParent
  exact old.send_lt_of_same_wire run new previous.installedBeforeObservation
    (oldWire.trans (congrArg W.reverse sameParent))

/-- The exact input of the same-core reinstall has an earlier strict
absorption. The completed-link prefix places that absorber in the
reinstalling process's component before the handler runs. -/
theorem settled_reinstall_exact_input_has_prior_absorption
    (run : r.IsExecution (network W.toLinks))
    {stage i p level core tail t}
    (handled : r.events.get? stage = some (.internal i (),t))
    (head : (r.stateAt stage (.inl i)).inbox = (p,.initiate level core .settled) :: tail)
    (held : (r.stateAt stage (.inl i)).core = some core)
    (linked : InitiatesUseCompletedLinks W r stage) :
    ∃ previousParent, ∃ previous : ParentInstallation W.toLinks r stage previousParent,
      ∃ old : InstallationOrigin W.toLinks r previous.installation,
        ∃ new : InstallationOrigin W.toLinks r stage,
          old.sentAt ≠ new.sentAt ∧ (previousParent = p → old.sentAt < new.sentAt) ∧
          ∃ root absorbed, absorbed < stage ∧
            Nonempty (SettledAbsorption W.toLinks r root absorbed level core) ∧
            (CompletedJoinGraph W r stage).Reachable (W.source root) i := by
  obtain ⟨previousParent,_,previous,_,old,new,_,newWire,tag,name,mode,before,_,different,order⟩ :=
    settled_reinstall_retains_distinct_ordered_inputs run handled head held
  have actual := new.sent
  rw [newWire,tag,name,mode] at actual
  have chain := sent_settled_initiate_has_chain run new.sentAt actual rfl
  obtain ⟨source,sourceStage,beforeSource,actualSource,path⟩ :=
    chain.completed_absorption_origin run before linked
  have arrival := (W.target_reverse p).trans
    (inbox_packet_has_receive run stage (head ▸ List.mem_cons_self ..)).1
  rw [arrival] at path
  exact ⟨previousParent,previous,old,new,different,order,source,sourceStage,beforeSource,actualSource,path⟩


end DistributedAlgorithms.GHS.Protocol


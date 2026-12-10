import DistributedAlgorithms.IOA.AsyncGHSHaltLateFrontierRouting

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A physical Connect staged within an epoch that returns an empty
minimum cannot come from a wake or a finite saved hop. Thus it was
staged before the installation. -/
theorem SearchingReportSnapshot.empty_return_connect_staged_before_installation
    {p b x m} (snapshot : SearchingReportSnapshot W r p b x m)
    (run : r.IsExecution (network W.toLinks)) {e s tag action u}
    (early : s < b) (owner : W.source e = W.source p)
    (event : r.events.get? s = some (action,u))
    (old : (e,Packet.connect tag) ∉ (r.stateAt s (.inl (W.source e))).outbox)
    (new : (e,Packet.connect tag) ∈ (u (.inl (W.source e))).outbox)
    (empty : (r.stateAt m (.inl x)).bestWeight = none) :
    s < snapshot.installed.installation := by
  rw [owner] at old new
  have generation := actual_connect_generation run event old new
  by_contra! noEarlier
  rcases noEarlier.eq_or_lt with equal | after
  · rw [← equal] at generation event
    obtain ⟨v,_,_,_,_,install,head⟩ := snapshot.installed.actual
    rcases generation with ⟨wake,_⟩ | ⟨q,msg,tail,_,atHead,cause⟩
    · rw [wake] at event
      have conflict := congrArg Prod.fst (Option.some.inj (event.symm.trans install))
      cases conflict
    · have identity := congrArg Prod.snd (List.cons.inj (atHead.symm.trans head)).1
      cases cause <;> cases identity
  · have steady : NoInstallation r (W.source p) s b :=
      fun k sk kb => snapshot.installed.epoch k (after.trans_le sk) kb
    have retained := metadata_preserved_without_installation run early.le steady
    have awake : (r.stateAt s (.inl (W.source p))).phase ≠ .asleep := by
      intro sleeping
      have none := sleeping_core_invariant.stateAt run s _ sleeping
      have named := retained.1.symm.trans snapshot.installed.coreAtObservation
      rw [none] at named
      cases named
    have selected : (r.stateAt s (.inl (W.source p))).bestHop = some e := by
      rcases generation with ⟨_,wake⟩ | ⟨q,msg,tail,_,_,cause⟩
      · exact (awake wake.1).elim
      · cases cause with
        | wakingConnect wake => exact (awake wake.1).elim
        | wakingTest wake => exact (awake wake.1).elim
        | changeRoot route => exact route.1
        | parentReport route _ _ _ => exact route.1
    obtain ⟨_,_,_,_,_,choose⟩ := best_hop_has_accept_or_report run selected
    have finite : ∃ w, (r.stateAt s (.inl (W.source p))).bestWeight = some w := by
      rcases choose with ⟨_,weight⟩ | ⟨w,_,_,weight⟩
      · exact ⟨_,weight⟩
      · exact ⟨w,weight⟩
    obtain ⟨w,value⟩ := finite
    have saved := local_minimum_persists_without_installation run.2 early.le steady
    have bound := (snapshot.returned.minimum_le_origin run).trans saved
    rw [empty,value] at bound
    simp [candidateWeight] at bound

/-- A remote first completion before the frontier reporter's empty
Report has a physical original Connect that was already staged
before the reporter installed. Its Branch mark was present at that
searching installation, even if the edge was not yet completed. -/
theorem SearchReportFrontier.earlier_remote_was_branch_at_installation
    {n leaf x m} (front : SearchReportFrontier W r n leaf x m)
    (run : r.IsExecution (network W.toLinks))
    (before : front.completedAt < front.reportAt)
    (remote : JoinCompletedAt W.toLinks r front.nextPort front.completedAt)
    (empty : (r.stateAt m (.inl x)).bestWeight = none) :
    HasBranch (r.stateAt front.snapshot.installed.installation) (W.source front.parent) front.nextPort := by
  obtain ⟨tag,a,_,t,_,_,_,ad,dj,sent,_,_,_,_,_⟩ := remote.wire_origin run
  obtain ⟨s,sa,action,u,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have post : r.stateAt (s+1) = u := by simp only [Path.stateAt,event]
  have new := post ▸ (window (s+1) (Nat.lt_succ_self s) sa).1
  have oldInstall := front.snapshot.empty_return_connect_staged_before_installation run
    (sa.trans (ad.trans (dj.trans before))) front.owner event absent new empty
  have branch : HasBranch (r.stateAt (s+1)) (W.source front.nextPort) front.nextPort :=
    (window (s+1) (Nat.lt_succ_self s) sa).2.1
  have marked := branch_persists run.2 oldInstall branch
  rwa [front.owner] at marked


end DistributedAlgorithms.GHS.Protocol


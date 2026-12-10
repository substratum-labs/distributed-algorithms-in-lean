import DistributedAlgorithms.IOA.AsyncGHSReciprocalRejectedStaging
import DistributedAlgorithms.IOA.AsyncGHSRejectionTestTrace

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- If both orientations of a core edge announce the same level, a
stored occurrence of that core at another level requires a parallel
oriented port on the same endpoints. -/
theorem different_level_matching_core_has_parallel_port
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e j k l f n i} (weight : W.weight e = f)
    (forward : CoreAnnouncementAt W.toLinks r e j l)
    (reverse : CoreAnnouncementAt W.toLinks r (W.reverse e) k l)
    (named : (r.stateAt n (.inl i)).core = some f)
    (different : (r.stateAt n (.inl i)).level ≠ l) :
    ∃ p q, (p = e ∨ p = W.reverse e) ∧ q ≠ p ∧
      W.source q = W.source p ∧ W.target q = W.target p := by
  obtain ⟨q,a,earlier,name,origin⟩ := (stored_core_has_seed run named).has_announcement
  have neq : ∀ p, CoreAnnouncementAt W.toLinks r p j l → q ≠ p := by
    intro p known same
    subst p
    exact different (origin.unique run known).2
  have notForward := neq e forward
  have notReverse : q ≠ W.reverse e := by
    intro same
    have compared := origin
    rw [same] at compared
    exact different (compared.unique run reverse).2
  have edge (p : Port) : s(W.source p,W.target p) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩
  have sameEdge : s(W.source q,W.target q) = s(W.source e,W.target e) := by
    apply distinct (edge q) (edge e)
    rw [← W.correct_weight,← W.correct_weight,← name,weight]
  rcases Sym2.eq_iff.mp sameEdge with ⟨src,dst⟩ | ⟨src,dst⟩
  · exact ⟨e,q,Or.inl rfl,notForward,src,dst⟩
  · exact ⟨W.reverse e,q,Or.inr rfl,notReverse,
      src.trans (W.source_reverse e).symm,dst.trans (W.target_reverse e).symm⟩

/-- Without parallel ports, a rejection earlier than the reciprocal
announcement must be caused by a Test of a different core. -/
theorem earlier_rejection_has_different_test_core
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (noParallel : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e j k l f z msg tail} (weight : W.weight e = f)
    (forward : CoreAnnouncementAt W.toLinks r e j l)
    (reverse : CoreAnnouncementAt W.toLinks r (W.reverse e) k l)
    (earlier : z < k)
    (noDrop : ∀ n < k, (r.stateAt n (.inl (W.target e))).level ≤
      (r.stateAt (n+1) (.inl (W.target e))).level)
    (event : ∃ t, r.events.get? z = some (.internal (W.target e) (),t))
    (head : (r.stateAt z (.inl (W.target e))).inbox = (W.reverse e,msg) :: tail)
    (cause : RejectionCause (W.incident (W.target e)) W.weight
      {r.stateAt z (.inl (W.target e)) with inbox := tail} msg) :
    (∃ trace : SameCoreTestTrace W.toLinks r z (W.reverse e), trace.core ≠ f) ∨
    (∃ trace : SameCoreTestTrace W.toLinks r z e, trace.core ≠ f) := by
  have rank : l = (r.stateAt k (.inl (W.target e))).level + 1 := by
    obtain ⟨remote,rest,u,service,announceHead,marked,ready,tag⟩ := reverse
    have woken : (wake (W.incident (W.target e)) W.weight
        {r.stateAt k (.inl (W.target e)) with inbox := rest}).level =
        (r.stateAt k (.inl (W.target e))).level :=
      wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run k
        (W.target e) (sleeping_core_invariant.stateAt run k (W.target e) asleep))
    change l = (wake (W.incident (W.source (W.reverse e))) W.weight
      {r.stateAt k (.inl (W.source (W.reverse e))) with inbox := rest}).level + 1 at tag
    rw [W.source_reverse,woken] at tag
    exact tag
  have rejectMatch {n : Nat} (before : n ≤ k)
      (named : (r.stateAt n (.inl (W.target e))).core = some f) : False := by
    have ordered : ∀ m, n ≤ m → m ≤ k → (r.stateAt n (.inl (W.target e))).level ≤
        (r.stateAt m (.inl (W.target e))).level := by
      intro m relation
      induction relation with
      | refl => exact fun _ => le_rfl
      | @step m _ ih =>
        intro limit
        exact (ih (Nat.le_of_succ_le limit)).trans (noDrop m (Nat.lt_of_succ_le limit))
    have low := ordered k before le_rfl
    have different : (r.stateAt n (.inl (W.target e))).level ≠ l := by omega
    obtain ⟨p,q,_,diff,source,target⟩ := different_level_matching_core_has_parallel_port
      W run distinct weight forward reverse named different
    exact diff (noParallel source target)
  rcases rejection_cause_has_same_core_trace run event head cause with ⟨⟨trace⟩⟩ | ⟨⟨trace⟩⟩
  · refine Or.inl ⟨trace,?_⟩
    intro same
    have named := trace.receiverCore
    change (r.stateAt trace.service (.inl (W.source (W.reverse e)))).core = some trace.core at named
    rw [W.source_reverse,same] at named
    exact rejectMatch (trace.serviceByRejection.trans earlier.le) named
  · have trace' : SameCoreTestTrace W.toLinks r z e := by
      rw [W.reverse_reverse] at trace
      exact trace
    refine Or.inr ⟨trace',?_⟩
    intro same
    have named := trace'.senderCore
    change (r.stateAt trace'.send (.inl (W.target e))).core = some trace'.core at named
    rw [same] at named
    exact rejectMatch ((trace'.sendBeforeDelivery.trans trace'.deliveryBeforeService).le.trans
      (trace'.serviceByRejection.trans earlier.le)) named

/-- For the exact reciprocal case without parallel ports, exhibit
the actual earlier rejection and the different-core Test behind it,
and the earlier physical Initiate path between the edge endpoints. -/
theorem higher_reciprocal_same_core_requires_different_rejection_test
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (noParallel : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e b a h l f remote} (reply : ReciprocalCoreCompletion W.toLinks r e b a h l f remote)
    (announcement : CoreAnnouncementAt W.toLinks r e b l)
    (weight : W.weight e = f) (same : remote = l)
    (named : (r.stateAt reply.connectSend (.inl (W.target e))).core = some f)
    (noDrop : ∀ n < h, (r.stateAt n (.inl (W.target e))).level ≤
      (r.stateAt (n+1) (.inl (W.target e))).level) :
    ∃ j k, j < k ∧ k < reply.connectSend ∧ CoreAnnouncementAt W.toLinks r (W.reverse e) j l ∧
      ∃ z < j, ∃ u packet tail, r.events.get? z = some (.internal (W.target e) (),u) ∧
        (r.stateAt z (.inl (W.target e))).status (W.reverse e) = .basic ∧
        (r.stateAt z (.inl (W.target e))).inbox = (W.reverse e,packet) :: tail ∧
        RejectionCause (W.incident (W.target e)) W.weight
          {r.stateAt z (.inl (W.target e)) with inbox := tail} packet ∧
        InitiatedConnected W.toLinks r z (W.source e) (W.target e) ∧
        ((∃ trace : SameCoreTestTrace W.toLinks r z (W.reverse e), trace.core ≠ f) ∨
          (∃ trace : SameCoreTestTrace W.toLinks r z e, trace.core ≠ f)) := by
  rcases higher_reciprocal_same_core_has_parallel_or_earlier_rejection W run distinct
    reply announcement weight same named with
      ⟨p,q,_,different,src,dst⟩ | ⟨j,k,after,before,origin,z,earlier,u,msg,tail,event,basic,head,cause,_⟩
  · exact (different (noParallel src dst)).elim
  · have beforeDeferral := after.trans (before.trans (reply.connectBeforeStage.trans
      (reply.stageBeforeSend.trans (reply.sendBeforeDelivery.trans
        (reply.deliveryBeforeService.trans reply.serviceBeforeObservation)))))
    have test := earlier_rejection_has_different_test_core W run distinct noParallel weight
      announcement origin earlier (fun n prior => noDrop n (prior.trans beforeDeferral))
      ⟨u,event⟩ head cause
    have historical := rejection_service_already_connects_endpoints W run distinct ⟨u,event⟩ head cause
    change InitiatedConnected W.toLinks r z (W.source (W.reverse e)) (W.target (W.reverse e)) at historical
    rw [W.source_reverse,W.target_reverse] at historical
    exact ⟨j,k,after,before,origin,z,earlier,u,msg,tail,event,basic,head,cause,.symm _ _ historical,test⟩


end DistributedAlgorithms.GHS.Protocol


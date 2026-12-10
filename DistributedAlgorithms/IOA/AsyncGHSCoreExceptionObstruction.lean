import DistributedAlgorithms.IOA.AsyncGHSStrictReciprocalObstruction

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem directed_completion_unique
    (run : r.IsExecution (network W.toLinks))
    {p h j} (first : JoinCompletedAt W.toLinks r p h) (second : JoinCompletedAt W.toLinks r p j) :
    h = j := by
  obtain ⟨_,_,_,event,head,done⟩ := first
  obtain ⟨_,_,_,later,inbox,completed⟩ := second
  exact completed_connect_index_unique run event head done later inbox completed

/-- A core-origin exception is witnessed by a prior level drop or an
actual Connect with an older level obstruction. For a second completion
following strict absorption, the obstruction is already present at the
first completion of the same undirected edge. -/
theorem CoreRankOriginException.prior_drop_or_connect_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n name level} (exception : CoreRankOriginException W r n name level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    (∃ z < n, ∃ i, (r.stateAt (z+1) (.inl i)).level < (r.stateAt z (.inl i)).level) ∨
      ∃ p h a stage tag t, stage < a ∧ a < h ∧ h < n ∧ W.weight p = name ∧
        r.events.get? a = some (.send p (.connect tag),t) ∧
        JoinLevelObstruction W.toLinks r p tag stage h := by
  cases exception with
  | @levelDrop z i before drop =>
    exact Or.inl ⟨z,before,i,drop⟩
  | @staleConnect p h stage before edgeName _ cert prior obstruction =>
    have named : W.weight (W.reverse p) = name := by rw [W.toLinks.weight_reverse]; exact edgeName
    exact Or.inr ⟨W.reverse p,h,cert.sendAt,stage,cert.tag,cert.sendState,prior,
      cert.beforeDelivery.trans cert.beforeService,before,named,cert.sent,obstruction⟩
  | @reciprocalAbsorption p j h tag t tail jn named announcement hj oldEvent oldHead lower =>
    obtain ⟨l,rest,v,event,head,marked,_,_⟩ := announcement
    have first : JoinCompletedAt W.toLinks r p h :=
      ⟨tag,t,tail,oldEvent,oldHead,Or.inl lower⟩
    have last : JoinCompletedAt W.toLinks r (W.reverse p) j := by
      refine ⟨l,?_⟩
      simpa only [W.target_reverse,W.reverse_reverse] using
        (show ConnectCompletedAt W.toLinks r (W.source p) p l j from ⟨v,rest,event,head,Or.inr marked⟩)
    have fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) := by
      rintro (⟨q,source,target,k,kh,done⟩ | ⟨q,source,target,k,kh,done⟩)
      · have equal := onePort source target
        subst q
        exact kh.ne (directed_completion_unique run done first)
      · have equal : q = W.reverse p :=
          onePort (source.trans (W.source_reverse p).symm) (target.trans (W.target_reverse p).symm)
        subst q
        exact (kh.trans hj).ne (directed_completion_unique run done last)
    obtain ⟨d,dj,_,rx,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨a,ad,tx,sent,_⟩ := receive_has_wire_occurrence run received
    have wakeLevel := wake_keeps_level_of_sleep_zero
      (s := {r.stateAt h (.inl (W.target p)) with inbox := tail})
      (ports := W.incident (W.target p)) (w := W.weight)
      (fun asleep => coreless_level_invariant.stateAt run h _
        (sleeping_core_invariant.stateAt run h _ asleep))
    have strict : tag < (r.stateAt h (.inl (W.target p))).level := by
      rwa [wakeLevel] at lower
    obtain ⟨ah,_,_,stage,sa,_,_,_,_,_,obstruction⟩ :=
      strict_first_completion_reciprocal_send_has_prior_obstruction run distinct onePort
        (hj.trans jn) (ad.trans (dj.trans jn)) fresh oldEvent oldHead strict sent forest earlier
    have reverseNamed : W.weight (W.reverse p) = name := by
      rw [W.toLinks.weight_reverse]
      exact named
    exact Or.inr ⟨W.reverse p,h,a,stage,l,tx,sa,ah,hj.trans jn,reverseNamed,sent,obstruction⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSReciprocalDonorRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A deferral on the root port precedes even the physical send which
will first complete in the reciprocal direction. The send already
requires a persistent Branch mark incompatible with the deferral. -/
theorem SettledAbsorption.deferral_precedes_reciprocal_send
    (run : r.IsExecution (network W.toLinks))
    {e stage level core first h rest}
    (root : SettledAbsorption W.toLinks r e stage level core)
    (deferred : ¬ CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt h (.inl (W.source e)) with inbox := rest} e root.incomingLevel)
    (done : JoinCompletedAt W.toLinks r e first) :
    ∃ a l t, h < a ∧ a < first ∧ r.events.get? a = some (.send e (.connect l),t) := by
  obtain ⟨l,a,d,t,_,_,_,ad,df,sent,_,_,_,_,_⟩ := done.wire_origin run
  refine ⟨a,l,t,?_,ad.trans df,sent⟩
  by_contra! tooEarly
  have marked := branch_persists run.2 tooEarly (sent_connect_has_branch run sent)
  have kept := wake_keeps (W.incident (W.source e)) W.weight
    {r.stateAt h (.inl (W.source e)) with inbox := rest} e marked
  exact deferred (Or.inr (by rw [kept]; decide))

/-- At a deferred head the absorber is still below its eventual
installed level. It crosses that threshold at a real later installation
strictly between the deferred service and the eventual absorption. -/
theorem SettledAbsorption.deferral_has_later_local_threshold_installation
    (run : r.IsExecution (network W.toLinks))
    {e stage level core h rest}
    (root : SettledAbsorption W.toLinks r e stage level core)
    (before : h < stage)
    (head : (r.stateAt h (.inl (W.source e))).inbox = (e,.connect root.incomingLevel) :: rest)
    (deferred : ¬ CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt h (.inl (W.source e)) with inbox := rest} e root.incomingLevel) :
    ∃ j, h < j ∧ j < stage ∧ (r.stateAt j (.inl (W.source e))).level < level ∧
      ∃ u p incoming f mode tail, r.events.get? j = some (.internal (W.source e) (),u) ∧
        (r.stateAt j (.inl (W.source e))).inbox = (p,.initiate incoming f mode) :: tail ∧
        (u (.inl (W.source e))).level = incoming ∧ level ≤ incoming := by
  have same := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.source e)) (w := W.weight)
    (s := {r.stateAt h (.inl (W.source e)) with inbox := rest})
    (fun asleep => coreless_level_invariant.stateAt run h _
      (sleeping_core_invariant.stateAt run h _ asleep))
  have low : (r.stateAt h (.inl (W.source e))).level ≤ root.incomingLevel := by
    by_contra! high
    exact deferred (Or.inl (same.symm ▸ high))
  obtain ⟨j,hj,js,pre,u,p,l,f,mode,tail,service,front,post,reached⟩ :=
    level_threshold_crossing_has_initiate run before.le (low.trans_lt root.lower)
      (root.root_level run).ge
  have strict : h < j := by
    apply lt_of_le_of_ne hj
    intro eq
    subst j
    have clashes := (Prod.mk.inj (List.cons.inj (head.symm.trans front)).1).2
    cases clashes
  exact ⟨j,strict,js,pre,u,p,l,f,mode,tail,service,front,post,reached⟩


end DistributedAlgorithms.GHS.Protocol


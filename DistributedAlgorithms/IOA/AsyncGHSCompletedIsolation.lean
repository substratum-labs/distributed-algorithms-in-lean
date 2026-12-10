import DistributedAlgorithms.IOA.AsyncGHSThresholdConnectivity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem no_sent_settled_hop_at_lower_level (run : r.IsExecution (network G))
    {k i l f u} (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level) :
    ¬ CompletedSettledHop G r k l f i u := by
  rintro ⟨e,owner,_,a,d,b,sendBefore,receiveBefore,serviceBefore,v,_,_,_,sent,_,_,_⟩
  have before := sendBefore.trans (receiveBefore.trans serviceBefore)
  have atSend := sent_settled_initiate_has_sender_level run sent
  rw [owner] at atSend
  have ordered : ∀ m, a ≤ m → m ≤ k →
      (r.stateAt a (.inl i)).level ≤ (r.stateAt m (.inl i)).level := by
    intro m forward
    induction forward with
    | refl => exact fun _ => le_rfl
    | @step n _ ih =>
      intro finish
      exact (ih (Nat.le_of_succ_le finish)).trans (noDrop n (Nat.lt_of_succ_le finish))
  exact (Nat.not_lt_of_ge (atSend.symm.trans_le (ordered k before.le le_rfl))) below

/-- In the undirected closure of completed hops of a higher tag, a
lower process remains an isolated vertex before installation. -/
theorem completed_settled_component_isolated_below_level (run : r.IsExecution (network G))
    {k i l f u} (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level)
    (reaches : Relation.EqvGen (CompletedSettledHop G r k l f) u i) : u = i := by
  have isolated {x y : Node} (path : Relation.EqvGen (CompletedSettledHop G r k l f) x y) :
      x = i ↔ y = i := by
    induction path with
    | rel a b hop =>
      constructor
      · rintro rfl
        exact (no_sent_settled_hop_at_lower_level run below noDrop hop).elim
      · rintro rfl
        exact (no_completed_settled_hop_at_lower_level run below noDrop hop).elim
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right => exact left.trans right
  exact (isolated reaches).mpr rfl

/-- Completing the threshold-crossing hop crosses a cut in the
undirected completed history of its own tag. -/
theorem settled_crossing_joins_completed_components (run : r.IsExecution (network G))
    {k i p l f t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level) :
    ∃ root stage, stage < k ∧ Nonempty (SettledAbsorption G r root stage l f) ∧
      Relation.EqvGen (CompletedSettledHop G r k l f) (G.source root) (G.source (G.reverse p)) ∧
      (¬ Relation.EqvGen (CompletedSettledHop G r k l f) (G.source root) i) ∧
      Relation.EqvGen (CompletedSettledHop G r (k+1) l f) (G.source root) i := by
  obtain ⟨root,stage,prior,absorption,completed,unreached,after⟩ :=
    settled_crossing_has_completed_prefix_frontier run event head below noDrop
  have widen {n : Nat} {a b : Node}
      (path : Relation.ReflTransGen (CompletedSettledHop G r n l f) a b) :
      Relation.EqvGen (CompletedSettledHop G r n l f) a b := by
    induction path with
    | refl => exact .refl _
    | tail _ hop ih => exact .trans _ _ _ ih (.rel _ _ hop)
  refine ⟨root,stage,prior,absorption,widen completed,?_,widen after⟩
  intro before
  have same := completed_settled_component_isolated_below_level run below noDrop before
  exact unreached (same.symm ▸ Relation.ReflTransGen.refl)

omit [DecidableEq Node] [DecidableEq Port] in
/-- Completing a settled Initiate can add only one directed port to
the completed history, determined by the actual service and its inbox head. -/
private theorem completed_settled_hop_at_next
    {k i p l f level core t tail u v}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (edge : CompletedSettledHop G r (k+1) level core u v) :
    CompletedSettledHop G r k level core u v ∨
      (u = G.source (G.reverse p) ∧ v = i ∧ (level,core) = (l,f)) := by
  obtain ⟨e,src,dst,a,d,b,aBefore,dBefore,bBefore,x,y,z,rest,sent,received,service,inbox⟩ := edge
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bBefore) with prior | rfl
  · exact Or.inl ⟨e,src,dst,a,d,b,aBefore,dBefore,prior,x,y,z,rest,sent,received,service,inbox⟩
  · have stepEq := Prod.mk.inj (Option.some.inj (service.symm.trans event))
    have receiver : v = i := by cases stepEq.1; rfl
    have sameHead : (G.reverse e,Packet.initiate level core .settled) = (p,Packet.initiate l f .settled) := by
      rw [receiver] at inbox
      exact (List.cons.inj (inbox.symm.trans head)).1
    have reversePort : e = G.reverse p := by
      simpa only [G.reverse_reverse] using congrArg G.reverse (congrArg Prod.fst sameHead)
    have tags := Packet.initiate.inj (congrArg Prod.snd sameHead)
    exact Or.inr ⟨src.symm.trans (congrArg G.source reversePort),receiver,
      Prod.ext tags.1 tags.2.1⟩

omit [DecidableEq Node] [DecidableEq Port] in
private theorem completed_settled_hop_lift
    {k level core : Nat} {a b : Node} (old : CompletedSettledHop G r k level core a b) :
    CompletedSettledHop G r (k+1) level core a b := by
  obtain ⟨e,src,dst,j,d,c,early,middle,late,after⟩ := old
  exact ⟨e,src,dst,j,d,c,early,middle,late.trans (Nat.lt_succ_self k),after⟩

omit [DecidableEq Node] [DecidableEq Port] in
/-- Completing an installation of one tag leaves the completed edge
relation for every other tag unchanged. -/
theorem completed_settled_other_tag_unchanged
    {k i p l f level core t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (different : (level,core) ≠ (l,f)) (x y : Node) :
    Relation.EqvGen (CompletedSettledHop G r (k+1) level core) x y ↔
      Relation.EqvGen (CompletedSettledHop G r k level core) x y := by
  constructor
  · apply Relation.EqvGen.mono
    intro u v edge
    rcases completed_settled_hop_at_next event head edge with old | ⟨_,_,same⟩
    · exact old
    · exact (different same).elim
  · exact Relation.EqvGen.mono (fun _ _ => completed_settled_hop_lift) _ _

/-- The just-serviced settled message supplies its completed hop. -/
private theorem completed_settled_hop_after_service (run : r.IsExecution (network G))
    {k i p l f t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail) :
    CompletedSettledHop G r (k+1) l f (G.source (G.reverse p)) i := by
  obtain ⟨owner,send,delivery,sendBefore,deliveryBefore,chain,v,received⟩ :=
    settled_installation_has_chain run event head
  obtain ⟨u,sent⟩ := chain.final_send
  refine ⟨G.reverse p,rfl,(G.target_reverse p).trans owner,send,delivery,k,sendBefore,
    deliveryBefore,Nat.lt_succ_self k,u,v,t,tail,sent,received,event,?_⟩
  rw [G.reverse_reverse]
  exact head

/-- A threshold-crossing installation merges precisely the previously
isolated receiver into its physical sender's completed component for this
tag. Collapsing the receiver to the sender recovers the old connectivity
relation for every pair of vertices. -/
theorem settled_crossing_completed_component_equiv (run : r.IsExecution (network G))
    {k i p l f t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level)
    (x y : Node) :
    let sender := G.source (G.reverse p)
    let collapse := fun v => if v = i then sender else v
    Relation.EqvGen (CompletedSettledHop G r (k+1) l f) x y ↔
      Relation.EqvGen (CompletedSettledHop G r k l f) (collapse x) (collapse y) := by
  let sender := G.source (G.reverse p)
  let collapse := fun v => if v = i then sender else v
  have added := completed_settled_hop_after_service run event head
  have senderOther : sender ≠ i := by
    intro same
    obtain ⟨_,send,d,sendBefore,receiveBefore,chain,_⟩ :=
      settled_installation_has_chain run event head
    have before := sendBefore.trans receiveBefore
    have level := chain.sender_level run
    change (r.stateAt send (.inl sender)).level = l at level
    rw [same] at level
    have ordered : ∀ n, send ≤ n → n ≤ k →
        (r.stateAt send (.inl i)).level ≤ (r.stateAt n (.inl i)).level := by
      intro n earlier
      induction earlier with
      | refl => exact fun _ => le_rfl
      | @step n _ ih =>
        intro stop
        exact (ih (Nat.le_of_succ_le stop)).trans (noDrop n (Nat.lt_of_succ_le stop))
    exact (Nat.not_lt_of_ge (level.symm.trans_le (ordered k before.le le_rfl))) below
  have attaches (v : Node) : Relation.EqvGen (CompletedSettledHop G r (k+1) l f) v (collapse v) := by
    by_cases same : v = i
    · simpa only [collapse,same,ite_true] using
        Relation.EqvGen.symm _ _ (.rel sender i added)
    · simpa only [collapse,same,ite_false] using
        (Relation.EqvGen.refl (r := CompletedSettledHop G r (k+1) l f) v)
  change Relation.EqvGen _ x y ↔ Relation.EqvGen _ (collapse x) (collapse y)
  constructor
  · intro path
    induction path with
    | rel u v edge =>
      rcases completed_settled_hop_at_next event head edge with old | ⟨rfl,rfl,_⟩
      · have a : u ≠ i := by
          rintro rfl
          exact no_sent_settled_hop_at_lower_level run below noDrop old
        have b : v ≠ i := by
          rintro rfl
          exact no_completed_settled_hop_at_lower_level run below noDrop old
        simpa only [collapse,a,b,ite_false] using Relation.EqvGen.rel u v old
      · simpa only [collapse,sender,senderOther,ite_true,ite_false] using
          (Relation.EqvGen.refl (r := CompletedSettledHop G r k l f) sender)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ left right => exact .trans _ _ _ left right
  · intro path
    have widened := Relation.EqvGen.mono (fun _ _ => completed_settled_hop_lift) _ _ path
    exact .trans _ _ _ (attaches x) (.trans _ _ _ widened (.symm _ _ (attaches y)))


end DistributedAlgorithms.GHS.Protocol


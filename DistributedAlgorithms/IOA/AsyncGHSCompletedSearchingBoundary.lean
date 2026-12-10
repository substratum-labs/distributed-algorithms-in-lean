import DistributedAlgorithms.IOA.AsyncGHSCompletedIsolation

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A physical higher-tag Initiate from a still-lower source must be the
original searching announcement on the port named by that core tag. -/
theorem sent_initiate_from_lower_prefix_is_core_announcement
    (run : r.IsExecution (network G)) {k a e l f m t} (before : a < k)
    (sent : r.events.get? a = some (.send e (.initiate l f m),t))
    (below : (r.stateAt k (.inl (G.source e))).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl (G.source e))).level ≤
      (r.stateAt (j+1) (.inl (G.source e))).level) :
    m = .searching ∧ f = G.weight e ∧ l = (r.stateAt k (.inl (G.source e))).level + 1 := by
  have ordered : ∀ n, a ≤ n → n ≤ k →
      (r.stateAt a (.inl (G.source e))).level ≤ (r.stateAt n (.inl (G.source e))).level := by
    intro n forward
    induction forward with
    | refl => exact fun _ => le_rfl
    | @step n _ ih =>
      intro finish
      exact (ih (Nat.le_of_succ_le finish)).trans (noDrop n (Nat.lt_of_succ_le finish))
  have noHigher := ordered k before.le le_rfl
  obtain ⟨_,_,_,_,_,kind⟩ := sent_initiate_handler_cases run sent
  rcases kind with ⟨level,_⟩ | ⟨_,_,_,_,kind⟩
  · exact (Nat.not_lt_of_ge (level.trans_le noHigher) below).elim
  · rcases kind with ⟨_,level⟩ | ⟨_,level,core,mode⟩
    · exact (Nat.not_lt_of_ge (level.trans_le noHigher) below).elim
    · exact ⟨mode,core,by omega⟩

/-- Below a tag's level, any two physical sends of that tag by the
same process must go to the same neighbor if undirected weights are distinct. -/
theorem sent_higher_tag_has_unique_neighbor (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {k a b e p i l f m m' t t'}
    (first : r.events.get? a = some (.send e (.initiate l f m),t))
    (second : r.events.get? b = some (.send p (.initiate l f m'),t'))
    (firstBefore : a < k) (secondBefore : b < k)
    (owner : W.source e = i) (owner' : W.source p = i)
    (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level) :
    W.target e = W.target p := by
  have one := sent_initiate_from_lower_prefix_is_core_announcement run firstBefore first
    (owner.symm ▸ below) (fun j earlier => owner.symm ▸ noDrop j earlier)
  have two := sent_initiate_from_lower_prefix_is_core_announcement run secondBefore second
    (owner'.symm ▸ below) (fun j earlier => owner'.symm ▸ noDrop j earlier)
  have edge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩
  have same : s(W.source e,W.target e) = s(W.source p,W.target p) := by
    apply distinct (edge e) (edge p)
    rw [← W.correct_weight,← W.correct_weight,← one.2.1,← two.2.1]
  rw [owner,owner'] at same
  rcases Sym2.eq_iff.mp same with ⟨_,direct⟩ | ⟨reverse₁,reverse₂⟩
  · exact direct
  · exact reverse₂.trans reverse₁

/-- A completed hop at a fixed tag with either search mode. -/
def CompletedInitiateHop (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (k level core : Nat) (sender receiver : Node) : Prop :=
  ∃ mode, CompletedHopOfMode G r k level core mode sender receiver

/-- The target of a completed hop already reached the advertised
level, at the service poststate or later. -/
theorem completed_initiate_target_reaches_level (run : r.IsExecution (network G))
    {k u v l f} (hop : CompletedInitiateHop G r k l f u v)
    (noDrop : ∀ j < k, (r.stateAt j (.inl v)).level ≤ (r.stateAt (j+1) (.inl v)).level) :
    l ≤ (r.stateAt k (.inl v)).level := by
  obtain ⟨mode,e,_,_,a,d,b,_,_,before,x,y,t,tail,sent,received,service,head⟩ := hop
  have sets : (t (.inl v)).level = l := by
    rw [service_head_effect run.2 service head]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have post : r.stateAt (b+1) = t := by simp only [Path.stateAt,service]
  have ordered : ∀ n, b+1 ≤ n → n ≤ k →
      (r.stateAt (b+1) (.inl v)).level ≤ (r.stateAt n (.inl v)).level := by
    intro n forward
    induction forward with
    | refl => exact fun _ => le_rfl
    | @step n _ ih =>
      intro finish
      exact (ih (Nat.le_of_succ_le finish)).trans (noDrop n (Nat.lt_of_succ_le finish))
  have later := ordered k before le_rfl
  rwa [post,sets] at later

/-- Including searching announcements allows a lower vertex to have a
completed outgoing core edge, but it still has no incoming completed hop
and at most one neighbor for the higher tag. -/
theorem lower_vertex_has_only_one_completed_neighbor (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {k i l f} (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level) :
    (∀ u, ¬ CompletedInitiateHop W.toLinks r k l f u i) ∧
      ∀ u v, CompletedInitiateHop W.toLinks r k l f i u →
        CompletedInitiateHop W.toLinks r k l f i v → u = v := by
  constructor
  · intro u edge
    exact (Nat.not_lt_of_ge (completed_initiate_target_reaches_level run edge noDrop)) below
  · rintro u v
      ⟨_,p,owner,target,a,d,b,early,mid,late,_,_,_,_,first,_,_,_⟩
      ⟨_,q,owner',target',a',d',b',early',mid',late',_,_,_,_,second,_,_,_⟩
    have same := sent_higher_tag_has_unique_neighbor W run distinct first second
      (early.trans (mid.trans late)) (early'.trans (mid'.trans late')) owner owner' below noDrop
    exact target.symm.trans (same.trans target')

/-- Excluding vertices that have not reached the tag's level does not
change connectivity between vertices that have reached it. This is a
property of the completed history, including searching and settled hops. -/
theorem completed_initiate_connectivity_restricts_to_reached_level
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {k l f : Nat}
    (noDrop : ∀ j < k, ∀ v : Node,
      (r.stateAt j (.inl v)).level ≤ (r.stateAt (j+1) (.inl v)).level)
    {x y : Node} (xReached : l ≤ (r.stateAt k (.inl x)).level)
    (yReached : l ≤ (r.stateAt k (.inl y)).level) :
    Relation.EqvGen (CompletedInitiateHop W.toLinks r k l f) x y ↔
      Relation.EqvGen (fun a b => CompletedInitiateHop W.toLinks r k l f a b ∧
        l ≤ (r.stateAt k (.inl a)).level ∧ l ≤ (r.stateAt k (.inl b)).level) x y := by
  classical
  let reached := fun v : Node => l ≤ (r.stateAt k (.inl v)).level
  let hop := CompletedInitiateHop W.toLinks r k l f
  let inner := fun a b => hop a b ∧ reached a ∧ reached b
  let project := fun v : Node => if reached v then v
    else if h : ∃ u, hop v u then Classical.choose h else v
  have preserves {a b : Node} (edge : hop a b) :
      Relation.EqvGen inner (project a) (project b) := by
    have bReached : reached b :=
      completed_initiate_target_reaches_level run edge (fun j earlier => noDrop j earlier b)
    by_cases aReached : reached a
    · simpa only [project,aReached,bReached,ite_true] using
        (Relation.EqvGen.rel a b (r := inner) ⟨edge,aReached,bReached⟩)
    · have existsEdge : ∃ u, hop a u := ⟨b,edge⟩
      have chosenEdge : hop a (Classical.choose existsEdge) := Classical.choose_spec existsEdge
      have below : (r.stateAt k (.inl a)).level < l := Nat.lt_of_not_ge aReached
      have chosen := (lower_vertex_has_only_one_completed_neighbor W run distinct below
        (fun j earlier => noDrop j earlier a)).2 _ _ chosenEdge edge
      simpa only [project,aReached,bReached,ite_false,ite_true,dite_eq_left existsEdge,chosen] using
        (Relation.EqvGen.refl (r := inner) b)
  constructor
  · intro path
    have mapped {a b : Node} (path : Relation.EqvGen hop a b) :
        Relation.EqvGen inner (project a) (project b) := by
      induction path with
      | rel _ _ edge => exact preserves edge
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ left right => exact .trans _ _ _ left right
    have reachedX : reached x := xReached
    have reachedY : reached y := yReached
    simpa only [project,reachedX,reachedY,ite_true] using mapped path
  · exact Relation.EqvGen.mono (fun _ _ edge => edge.1) _ _

/-- A below-level vertex connected to a reached vertex has a unique
completed outgoing hop into the reached part of the tag's history. -/
theorem connected_lower_vertex_attaches_to_reached_neighbor
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {k l f : Nat}
    (noDrop : ∀ j < k, ∀ v : Node,
      (r.stateAt j (.inl v)).level ≤ (r.stateAt (j+1) (.inl v)).level)
    {i x : Node} (below : (r.stateAt k (.inl i)).level < l)
    (reached : l ≤ (r.stateAt k (.inl x)).level)
    (connected : Relation.EqvGen (CompletedInitiateHop W.toLinks r k l f) x i) :
    ∃ q, CompletedInitiateHop W.toLinks r k l f i q ∧
      (∀ v, CompletedInitiateHop W.toLinks r k l f i v → v = q) ∧
      Relation.EqvGen (fun a b => CompletedInitiateHop W.toLinks r k l f a b ∧
        l ≤ (r.stateAt k (.inl a)).level ∧ l ≤ (r.stateAt k (.inl b)).level) x q := by
  have neither := lower_vertex_has_only_one_completed_neighbor W run distinct (f := f) below
    (fun j earlier => noDrop j earlier i)
  have outgoing : ∃ q, CompletedInitiateHop W.toLinks r k l f i q := by
    by_contra none
    have isolated {a b : Node}
        (path : Relation.EqvGen (CompletedInitiateHop W.toLinks r k l f) a b) :
        a = i ↔ b = i := by
      induction path with
      | rel u v edge =>
        constructor
        · rintro rfl
          exact (none ⟨v,edge⟩).elim
        · rintro rfl
          exact (neither.1 u edge).elim
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ left right => exact left.trans right
    have same : x = i := (isolated connected).mpr rfl
    exact (Nat.not_lt_of_ge (same ▸ reached)) below
  obtain ⟨q,hop⟩ := outgoing
  have qReached := completed_initiate_target_reaches_level run hop (fun j earlier => noDrop j earlier q)
  have reachesQ := Relation.EqvGen.trans x i q connected (.rel _ _ hop)
  exact ⟨q,hop,fun v other => neither.2 v q other hop,
    (completed_initiate_connectivity_restricts_to_reached_level W run distinct noDrop
      reached qReached).mp reachesQ⟩


end DistributedAlgorithms.GHS.Protocol


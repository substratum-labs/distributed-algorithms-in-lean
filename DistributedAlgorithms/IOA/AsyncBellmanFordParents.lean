import DistributedAlgorithms.IOA.AsyncBellmanFordOptimality

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- The stored incoming parent of a known nonroot estimate is justified by
the actual event that first installed that particular, strictly improved value. -/
theorem parent_origin (run : r.IsExecution (network G root w)) {i : Node} (notRoot : i ≠ root)
    (k : Nat) {distance : ℝ≥0} (held : (node (r.stateAt k) i).distance = some distance) :
    ∃ e, (node (r.stateAt k) i).parent = some e ∧ G.target e = i ∧
      ∃ n < k, ∃ advertised t, r.events.get? n = some (.receive e advertised,t) ∧
        advertised+w.cost e = distance ∧ (node t i).distance = some distance ∧
        improves distance (node (r.stateAt n) i).distance := by
  induction k generalizing distance with
  | zero =>
    have init : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
    rw [init] at held
    simp only [initial,notRoot] at held
    contradiction
  | succ k ih =>
    have carry {s : Config Node Edge} (sameParent : (node s i).parent = (node (r.stateAt k) i).parent)
        (prior : (node (r.stateAt k) i).distance = some distance) :
        ∃ e, (node s i).parent = some e ∧ G.target e = i ∧
          ∃ n < k+1, ∃ advertised t, r.events.get? n = some (.receive e advertised,t) ∧
            advertised+w.cost e = distance ∧ (node t i).distance = some distance ∧
            improves distance (node (r.stateAt n) i).distance := by
      obtain ⟨e,parent,target,n,earlier,value,t,hit,cost,post,strict⟩ := ih prior
      exact ⟨e,sameParent.trans parent,target,n,Nat.lt_succ_of_lt earlier,value,t,hit,cost,post,strict⟩
    cases hit : r.events.get? k with
    | none =>
      exact carry (by simp only [Path.stateAt,hit]) (by simpa only [Path.stateAt,hit] using held)
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit] at held ⊢
      have step := run.2 _ _ _ hit
      by_cases here : owner G a = i
      · subst i
        have change := owner_step step
        cases a with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop _ =>
          rw [change.2] at held
          exact carry (by rw [change.2]) held
        | send _ _ =>
          obtain ⟨_,_,tail,_,post⟩ := change
          rw [post] at held
          exact carry (by rw [post]) held
        | receive e m =>
          have post := change.2
          simp only [relax] at post
          split at post
          · rename_i better
            have equal : m+w.cost e = distance := Option.some.inj (by rw [post] at held; exact held)
            refine ⟨e,by rw [post],rfl,k,Nat.lt_succ_self _,m,t,hit,equal,held,?_⟩
            exact equal ▸ better.2
          · rw [post] at held
            exact carry (by rw [post]) held
      · have eq := other_node step here
        exact carry (by rw [eq]) (by rwa [eq] at held)

/-- A strict update installing a known value could not have had the same
value anywhere earlier on that node's history. -/
theorem improves_excludes_prior (run : r.IsExecution (network G root w)) {i : Node}
    {k b : Nat} (earlier : b ≤ k) {m : ℝ≥0}
    (strict : improves m (node (r.stateAt k) i).distance) :
    (node (r.stateAt b) i).distance ≠ some m := by
  intro known
  obtain ⟨v,below,stored⟩ := distance_persists run earlier known
  rw [stored] at strict
  exact (not_lt_of_ge below) strict

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem finalVisit {i : Node} {m : ℝ≥0} {edges visits}
    (path : SimpleCost G w root i m edges visits) : (i,m) ∈ visits := by
  cases path <;> simp

section Fair

variable [Fintype Node] [Fintype Edge]

/-- At a common settled boundary each reachable nonroot has a cost-tight
parent that reached its own final distance strictly earlier. This rank
handles parent links of weight zero. -/
theorem fair_parents_are_tight_and_acyclic
    (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ cut, ∃ rank : Node → Nat, ∀ i, i ≠ root → ∀ distance,
      (node (r.stateAt cut) i).distance = some distance →
      ∃ e, (node (r.stateAt cut) i).parent = some e ∧ G.target e = i ∧
        rank (G.source e) < rank i ∧
        ∃ prior, (node (r.stateAt cut) (G.source e)).distance = some prior ∧
          prior+w.cost e = distance := by
  classical
  obtain ⟨cut,correct⟩ := fair_converges_to_shortest fair live
  have attained (i : Node) : ∃ k, (node (r.stateAt k) i).distance = (node (r.stateAt cut) i).distance :=
    ⟨cut,rfl⟩
  let rank (i : Node) : Nat := Nat.find (attained i)
  refine ⟨cut,rank,?_⟩
  intro i notRoot d held
  obtain ⟨e,parent,target,n,earlier,m,t,received,cost,post,strict⟩ := parent_origin fair.1 notRoot cut held
  obtain ⟨j,before,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root w) r e fair.1 received
  obtain ⟨_,_,tail,head,_⟩ := owner_step (fair.1.2 _ _ _ sent)
  have waits : m ∈ (node (r.stateAt j) (G.source e)).pending e := by
    change (node (r.stateAt j) (G.source e)).pending e = m::tail at head
    rw [head]
    exact List.mem_cons_self
  obtain ⟨_,visits,path,knows⟩ := (states_have_simple_costs fair.1 j (G.source e)).2 e m waits
  obtain ⟨seen,seen_le,pre⟩ := knows _ _ (finalVisit path)
  obtain ⟨final,final_le,finalStored⟩ := distance_persists fair.1 (before.trans earlier).le pre
  have srcWalk := distance_has_walk fair.1 cut (G.source e) finalStored
  have extended : WalkCost G w root i (final+w.cost e) :=
    target ▸ WalkCost.extend (e := e) srcWalk
  have optimal := ((correct cut le_rfl i).2 d held).2 _ extended
  have same : final = m := by
    refine le_antisymm (final_le.trans seen_le) ?_
    rw [← cost] at optimal
    exact le_of_add_le_add_right optimal
  have seenEq : seen = m := le_antisymm seen_le (same ▸ final_le)
  have srcAcquired : rank (G.source e) ≤ j := by
    apply Nat.find_min'
    rw [pre,finalStored,same,seenEq]
  have childAcquired : n < rank i := by
    apply Nat.lt_of_not_ge
    intro bad
    have preExisting := (Nat.find_spec (attained i)).trans held
    exact improves_excludes_prior fair.1 bad strict preExisting
  exact ⟨e,parent,target,(srcAcquired.trans before.le).trans_lt childAcquired,final,finalStored,same ▸ cost⟩

/-- A root-to-node route whose edges are exactly the stored parent links
at the specified execution boundary. -/
inductive ParentRoute (G : Wiring Node Edge) (w : Weights G) (root : Node)
    (s : Config Node Edge) : Node → ℝ≥0 → Prop
  | root : ParentRoute G w root s root 0
  | extend {e : Edge} {c : ℝ≥0} :
      ParentRoute G w root s (G.source e) c →
      (node s (G.target e)).parent = some e →
      ParentRoute G w root s (G.target e) (c+w.cost e)

/-- The stored parents themselves realize the shortest known routes,
including in graphs with zero-weight edges. -/
theorem fair_shortest_parent_routes
    (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ cut, ∀ i c, (node (r.stateAt cut) i).distance = some c →
      ParentRoute G w root (r.stateAt cut) i c := by
  obtain ⟨cut,rank,tight⟩ := fair_parents_are_tight_and_acyclic fair live
  refine ⟨cut,?_⟩
  intro i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    intro c known
    by_cases atRoot : i = root
    · subst i
      have equal : 0 = c := Option.some.inj ((root_distance_zero fair.1 cut).symm.trans known)
      subst c
      exact .root
    · obtain ⟨e,parent,target,less,prior,old,cost⟩ := tight i atRoot c known
      have route := ih (G.source e) less prior old
      have actual : (node (r.stateAt cut) (G.target e)).parent = some e := target.symm ▸ parent
      exact cost ▸ target ▸ ParentRoute.extend route actual

end Fair
end DistributedAlgorithms.AsyncBellmanFord

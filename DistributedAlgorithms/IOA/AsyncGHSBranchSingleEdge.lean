import DistributedAlgorithms.IOA.AsyncGHSBranchMstStep

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem branch_dispatch_marks_at_most_one
    {ports : List Port} {w : Port → Nat} {s : State Port} {p e q : Port} {msg : Packet}
    (oldE : s.status e ≠ .branch) (oldQ : s.status q ≠ .branch)
    (newE : (dispatch ports w s p msg).status e = .branch)
    (newQ : (dispatch ports w s p msg).status q = .branch) : e = q := by
  have first := dispatch_new_branch_cause oldE newE
  have second := dispatch_new_branch_cause oldQ newQ
  cases first with
  | wakeConnect asleep picked =>
    cases second with
    | wakeConnect _ other => exact Option.some.inj (picked.symm.trans other)
    | absorb lower =>
      simp [wake,asleep,picked,emit,select] at lower
  | wakeTest _ picked =>
    cases second with
    | wakeTest _ other => exact Option.some.inj (picked.symm.trans other)
  | absorb lower =>
    cases second with
    | wakeConnect asleep picked =>
      simp [wake,asleep,picked,emit,select] at lower
    | absorb _ => rfl
  | changeRoot best =>
    cases second with
    | changeRoot other => exact Option.some.inj (best.symm.trans other)
  | parentReport best _ _ _ =>
    cases second with
    | parentReport other _ _ _ => exact Option.some.inj (best.symm.trans other)

omit [DecidableEq Node] in
private theorem branch_local_step_marks_at_most_one
    {i : Node} {s t : State Port} {a : Action Node Port} {e p : Port}
    (move : localStep G i s a t)
    (oldE : s.status e ≠ .branch) (oldP : s.status p ≠ .branch)
    (newE : t.status e = .branch) (newP : t.status p = .branch) : e = p := by
  cases a with
  | respond _ impossible => exact impossible.elim
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact (oldE newE).elim
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact (oldE newE).elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput at newE newP
    by_cases stopped : s.stopped = true
    · exact (oldE (by simpa only [ite_eq_left stopped] using newE)).elim
    · simp only [ite_eq_right stopped] at newE newP
      have first := (wake_new_branch_witness newE oldE).2
      have second := (wake_new_branch_witness newP oldP).2
      exact Option.some.inj (first.symm.trans second)
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := move
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons pair tail =>
      obtain ⟨input,msg⟩ := pair
      simp only [handle,head] at newE newP
      exact branch_dispatch_marks_at_most_one
        (s := {s with inbox := tail}) oldE oldP newE newP

private theorem new_branch_mark_event_owner
    (run : r.IsExecution (network G)) {k i e a t}
    (event : r.events.get? k = some (a,t))
    (old : ¬ HasBranch (r.stateAt k) i e) (new : HasBranch t i e) :
    a = .invoke i () ∨ a = .internal i () := by
  have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
    (run.2 k a t event).2 (.inl i)
  unfold HasBranch at old new
  unfold Participates at part
  split at part
  · rw [part] at new
    exact (old new).elim
  · have move : localStep G i (r.stateAt k (.inl i)) a (t (.inl i)) := part
    cases a with
    | respond _ impossible => exact impossible.elim
    | invoke p x =>
      cases x
      exact Or.inl (move.1 ▸ rfl)
    | internal p x =>
      cases x
      exact Or.inr (move.1 ▸ rfl)
    | stop | receive =>
      obtain ⟨_,after⟩ := move
      rw [after] at new
      exact (old new).elim
    | send =>
      obtain ⟨_,_,_,_,after⟩ := move
      rw [after] at new
      exact (old new).elim

/-- A global event can produce at most one new local Branch mark. -/
theorem actual_branch_marks_at_most_one
    (run : r.IsExecution (network G)) {k i j e p a t}
    (event : r.events.get? k = some (a,t))
    (oldE : ¬ HasBranch (r.stateAt k) i e) (oldP : ¬ HasBranch (r.stateAt k) j p)
    (newE : HasBranch t i e) (newP : HasBranch t j p) : i = j ∧ e = p := by
  have same : i = j := by
    rcases new_branch_mark_event_owner run event oldE newE with h | h <;>
      rcases new_branch_mark_event_owner run event oldP newP with b | b <;>
      simpa using h.symm.trans b
  subst j
  refine ⟨rfl,?_⟩
  have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
    (run.2 k a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · unfold HasBranch at oldE newE
    rw [part] at newE
    exact (oldE newE).elim
  · exact branch_local_step_marks_at_most_one part oldE oldP newE newP

/-- A legal step leaves the Branch graph unchanged or adds exactly
one undirected link. The witness port is newly marked and the link
was absent in both orientations from the previous graph. -/
theorem branch_graph_step_eq_or_add_edge
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {k a t}
    (event : r.events.get? k = some (a,t)) :
    BranchGraph W t = BranchGraph W (r.stateAt k) ∨
      ∃ e, ¬ (BranchGraph W (r.stateAt k)).Adj (W.source e) (W.target e) ∧
        HasBranch t (W.source e) e ∧
        BranchGraph W t = BranchGraph W (r.stateAt k) ⊔ edge (W.source e) (W.target e) := by
  let before := BranchGraph W (r.stateAt k)
  let after := BranchGraph W t
  have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
  have persists : before ≤ after := by
    change BranchGraph W (r.stateAt k) ≤ BranchGraph W t
    rw [←post]
    exact branch_graph_mono W run.2 (Nat.le_succ k)
  by_cases fresh : ∃ e, ¬ before.Adj (W.source e) (W.target e) ∧ HasBranch t (W.source e) e
  · obtain ⟨e,absent,marked⟩ := fresh
    have old : ¬ HasBranch (r.stateAt k) (W.source e) e :=
      fun previous => absent (Or.inl ⟨e,rfl,rfl,previous⟩)
    have only (q : Port) (new : HasBranch t (W.source q) q)
        (missing : ¬ before.Adj (W.source q) (W.target q)) : q = e :=
      (actual_branch_marks_at_most_one run event
        (fun previous => missing (Or.inl ⟨q,rfl,rfl,previous⟩)) old new marked).2
    have endpoints : W.source e ≠ W.target e :=
      ((W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩).ne
    have edgePresent : (edge (W.source e) (W.target e)).Adj (W.source e) (W.target e) :=
      (edge_adj ..).2 ⟨Or.inl ⟨rfl,rfl⟩,endpoints⟩
    have added : edge (W.source e) (W.target e) ≤ after :=
      (edge_le_iff (G := after)).2 (.inr (Or.inl ⟨e,rfl,rfl,marked⟩))
    refine Or.inr ⟨e,absent,marked,le_antisymm ?_ (sup_le persists added)⟩
    intro x y adjacent
    by_cases existed : before.Adj x y
    · exact Or.inl existed
    · right
      rcases adjacent with ⟨q,rfl,rfl,new⟩ | ⟨q,rfl,rfl,new⟩
      · rw [only q new existed]
        exact edgePresent
      · rw [only q new (fun h => existed h.symm)]
        exact edgePresent.symm
  · refine Or.inl (le_antisymm ?_ persists)
    intro x y adjacent
    by_contra existed
    rcases adjacent with ⟨q,rfl,rfl,new⟩ | ⟨q,rfl,rfl,new⟩
    · exact fresh ⟨q,existed,new⟩
    · exact fresh ⟨q,fun h => existed h.symm,new⟩

/-- A cut from an earlier search may certify the current fresh edge.
Once it lies in the same fixed MST as the old graph, the new graph
is still a subgraph of that tree and the endpoints were disconnected
before the mark. No component-crossing assumption at staging or
acyclicity assumption after adding the edge is needed. -/
theorem fresh_branch_edge_preserves_mst_from_cut
    [Fintype Node] (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j a t e} (event : r.events.get? j = some (a,t))
    (prior : BranchGraph W (r.stateAt j) ≤ T)
    (fresh : ¬ (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e))
    (new : HasBranch t (W.source e) e)
    (cut : Set Node) (inside : W.source e ∈ cut) (outside : W.target e ∉ cut)
    (lightest : ∀ x y, x ∈ cut → y ∉ cut → W.graph.Adj x y →
      W.edgeWeight s(W.source e,W.target e) ≤ W.edgeWeight s(x,y)) :
    BranchGraph W t ≤ T ∧
      ¬ (BranchGraph W (r.stateAt j)).Reachable (W.source e) (W.target e) := by
  have available : W.graph.Adj (W.source e) (W.target e) := (W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩
  have edgeInTree := lightest_cut_edge_mem optimal distinct cut inside outside available lightest
  have singletonInTree := (edge_le_iff (G := T)).2 (.inr edgeInTree)
  have old : ¬ HasBranch (r.stateAt j) (W.source e) e :=
    fun mark => fresh (Or.inl ⟨e,rfl,rfl,mark⟩)
  have add : BranchGraph W t = BranchGraph W (r.stateAt j) ⊔ edge (W.source e) (W.target e) := by
    rcases branch_graph_step_eq_or_add_edge W run event with same |
      ⟨p,missing,marked,graph⟩
    · exact (fresh (same ▸ (show (BranchGraph W t).Adj (W.source e) (W.target e) from
        Or.inl ⟨e,rfl,rfl,new⟩))).elim
    · have oldP : ¬ HasBranch (r.stateAt j) (W.source p) p :=
        fun mark => missing (Or.inl ⟨p,rfl,rfl,mark⟩)
      have port := (actual_branch_marks_at_most_one run event oldP old marked new).2
      simpa only [port] using graph
  have subset : BranchGraph W t ≤ T := add.symm ▸ sup_le prior singletonInTree
  refine ⟨subset,?_⟩
  have forest := optimal.1.2.isAcyclic.anti (sup_le prior singletonInTree)
  have prevents := (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp forest).2
  exact fun path => (prevents path).elim available.ne fresh


end DistributedAlgorithms.GHS.Protocol


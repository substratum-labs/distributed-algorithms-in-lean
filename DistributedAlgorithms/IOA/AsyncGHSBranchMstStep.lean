import DistributedAlgorithms.IOA.AsyncGHSChangeRootCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Fintype Node]

/-- An exact non-wake selection staged at the step that marks a
fresh port. The physical Connect need not have been sent yet. -/
def WinningBranchPromotion (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat)
    (t : Config Node Port) (e : Port) : Prop :=
  ∃ l, (e,Packet.connect l) ∉ (r.stateAt j (.inl (W.source e))).outbox ∧
    (e,Packet.connect l) ∈ (t (.inl (W.source e))).outbox ∧
    WinningConnectAt W r e j

/-- For a genuinely new undirected Branch edge, wake is MST-safe
and absorption is impossible because the reverse sender was already
marked. The remaining case is an actual non-wake selection. -/
theorem fresh_branch_mark_safe_or_winning_promotion
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j a t e} (event : r.events.get? j = some (a,t))
    (fresh : ¬ (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e))
    (new : HasBranch t (W.source e) e) :
    T.Adj (W.source e) (W.target e) ∨ WinningBranchPromotion W r j t e := by
  let i := W.source e
  let s := r.stateAt j (.inl i)
  have newMark : (t (.inl i)).status e = .branch := new
  have old : s.status e ≠ .branch := fun mark => fresh (Or.inl ⟨e,rfl,rfl,mark⟩)
  have part : Participates (process W.toLinks i) s a (t (.inl i)) :=
    (run.2 j a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (old ((congrArg (fun u : State Port => u.status e) part).symm.trans newMark)).elim
  · have move : localStep W.toLinks i s a (t (.inl i)) := part
    cases a with
    | respond _ x => exact x.elim
    | invoke p x =>
      cases x
      have owner : p = i := move.1
      subst p
      exact Or.inl (wake_input_new_branch_safe W move newMark old optimal distinct)
    | stop | receive =>
      obtain ⟨_,after⟩ := move
      exact (old (by simpa only [after] using newMark)).elim
    | send =>
      obtain ⟨_,_,_,_,after⟩ := move
      exact (old (by simpa only [after] using newMark)).elim
    | internal p x =>
      cases x
      obtain ⟨rfl,_,_,nonempty,empty,_⟩ := move
      cases head : s.inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨q,m⟩ := entry
        let rest : State Port := {s with inbox := tail}
        have effect := service_head_effect run.2 event head
        have marked : (dispatch (W.incident i) W.weight rest q m).status e = .branch :=
          (congrArg (fun u : State Port => u.status e) effect).symm.trans newMark
        have classify (queued : (e,Packet.connect s.level) ∈ (t (.inl i)).outbox) :
            T.Adj (W.source e) (W.target e) ∨ WinningBranchPromotion W r j t e := by
          have absent : (e,Packet.connect s.level) ∉ s.outbox := by simp [empty]
          rcases staged_connect_has_wake_or_winning_component_bound W run event absent queued with
            woke | winner
          · exact Or.inl (least_incident_safe W woke.2.1 optimal distinct)
          · exact Or.inr ⟨s.level,absent,queued,winner⟩
        have stagedFollow (best : rest.bestHop = some e) :
            (e,Packet.connect s.level) ∈ (followBest rest).outbox := by
          have before : s.bestHop = some e := best
          simp [followBest,rest,before,old,emit,select]
        cases dispatch_new_branch_cause (s := rest) old marked with
        | wakeConnect asleep picked | wakeTest asleep picked =>
          exact Or.inl (least_incident_safe W picked optimal distinct)
        | absorb lower =>
          obtain ⟨_,k,earlier,v,sent,level,opposite⟩ :=
            inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
          have oldReverse := branch_persists run.2 earlier.le opposite
          exact (fresh (Or.inr
            ⟨W.reverse e,W.source_reverse e,W.target_reverse e,oldReverse⟩)).elim
        | changeRoot best =>
          apply classify
          rw [effect]
          exact stagedFollow best
        | parentReport best parent ready wins =>
          apply classify
          rw [effect]
          change (e,Packet.connect s.level) ∈ (receiveReport rest q _).outbox
          unfold receiveReport
          rw [ite_eq_right (not_not_intro parent),ite_eq_right ready,ite_eq_left wins]
          exact stagedFollow best

/-- The graph-to-MST invariant reduces to the actual non-wake
promotions of previously absent edges. Wake selections and reverse
confirmations need no fresh boundary coverage proof. -/
theorem branch_step_le_mst_of_safe_winning_promotions
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j a t} (event : r.events.get? j = some (a,t))
    (previous : BranchGraph W (r.stateAt j) ≤ T)
    (safeSelections : ∀ e, ¬ (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e) →
      HasBranch t (W.source e) e → WinningBranchPromotion W r j t e →
      T.Adj (W.source e) (W.target e)) :
    BranchGraph W (r.stateAt (j+1)) ≤ T := by
  have after : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have oriented (e : Port) (mark : HasBranch t (W.source e) e) :
      T.Adj (W.source e) (W.target e) := by
    by_cases existing : (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e)
    · exact previous existing
    · exact (fresh_branch_mark_safe_or_winning_promotion W run optimal distinct event existing mark).elim
        id (safeSelections e existing mark)
  rw [after]
  intro x y edge
  rcases edge with ⟨e,src,dst,mark⟩ | ⟨e,src,dst,mark⟩
  · exact src ▸ dst ▸ oriented e (src.symm ▸ mark)
  · exact (src ▸ dst ▸ oriented e (src.symm ▸ mark)).symm

/-- A first violation of the Branch-graph subset relation with a
fixed MST is an actual fresh non-wake promotion. The older graph
is still a subgraph of that MST at the staging prestate. -/
theorem branch_outside_mst_has_first_winning_promotion
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n} (bad : ¬ BranchGraph W (r.stateAt n) ≤ T) :
    ∃ j < n, ∃ a t e, r.events.get? j = some (a,t) ∧
      BranchGraph W (r.stateAt j) ≤ T ∧
      ¬ (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e) ∧
      HasBranch t (W.source e) e ∧
      ¬ T.Adj (W.source e) (W.target e) ∧ WinningBranchPromotion W r j t e := by
  induction n with
  | zero =>
    apply (bad ?_).elim
    intro x y edge
    rcases edge with ⟨e,source,_,mark⟩ | ⟨e,source,_,mark⟩
    all_goals
      have atStart : HasBranch (r.stateAt 0) (W.source e) e := source.symm ▸ mark
      have init : r.start (.inl (W.source e)) = initial := run.1 (.inl (W.source e))
      simp [HasBranch,Path.stateAt,init,initial] at atStart
  | succ n ih =>
    classical
    by_cases prior : BranchGraph W (r.stateAt n) ≤ T
    · cases event : r.events.get? n with
      | none => exact (bad (by simpa only [Path.stateAt,event] using prior)).elim
      | some next =>
        obtain ⟨a,t⟩ := next
        by_contra missing
        apply bad
        apply branch_step_le_mst_of_safe_winning_promotions W run optimal distinct event prior
        intro e fresh mark promotion
        by_contra noEdge
        exact missing ⟨n,Nat.lt_succ_self n,a,t,e,event,prior,fresh,mark,noEdge,promotion⟩
    · obtain ⟨j,earlier,witness⟩ := ih prior
      exact ⟨j,earlier.trans (Nat.lt_succ_self n),witness⟩

/-- A conditional cut certificate for a non-wake promotion can be
used before the mark is added. Separating its endpoints at staging
is an independent premise, so preservation of the Branch forest
after the event is not needed. -/
theorem winning_branch_promotion_safe_of_boundary_coverage
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {j t e} (promotion : WinningBranchPromotion W r j t e)
    (crosses : ¬ (BranchGraph W (r.stateAt j)).Reachable (W.source e) (W.target e))
    (unobstructed : ¬ ChangeRootWeightObstruction W.toLinks r j j)
    (coverage : ∀ root k p value a u, k ≤ j → WinningParentReportAt r root k →
      (BranchGraph W (r.stateAt j)).Reachable root (W.source e) →
      r.events.get? a = some (.send (W.reverse p) (.report value),u) →
      a < k → candidateWeight (r.stateAt k (.inl root)).bestWeight <
        candidateWeight (r.stateAt a (.inl (W.target p))).bestWeight →
      WinningConnectCoverage W r j root k (W.target p) a) :
    T.Adj (W.source e) (W.target e) := by
  obtain ⟨l,absent,staged,best,unmarked,root,k,prior,winner,inside,bound | obstacle⟩ := promotion
  · obtain ⟨b,old,accepted,weight⟩ := outgoing_best_hop_has_exact_accept W run best crosses
    have outside : ¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) :=
      fun path => crosses (inside.symm.trans path)
    have selected := weight ▸ bound
    obtain ⟨p,value,a,d,u,v,sentFirst,receivedFirst,report,delivery,comparison⟩ :=
      winner.has_physical_comparison run
    have covered := coverage root k p value a u prior winner inside report
      (sentFirst.trans receivedFirst) comparison
    obtain ⟨left,right,edge,lightest⟩ :=
      winning_connect_lightest_of_boundary_coverage W run distinct inside outside selected comparison covered
    exact lightest_cut_edge_mem optimal distinct
      {x | (BranchGraph W (r.stateAt j)).Reachable root x} left right edge lightest
  · exact (unobstructed obstacle).elim


end DistributedAlgorithms.GHS.Protocol


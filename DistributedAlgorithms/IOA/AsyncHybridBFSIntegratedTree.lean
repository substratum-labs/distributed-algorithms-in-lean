import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedAccounting

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

private theorem wf_attach_leaf {N : Type} {old new : N → N → Prop} {leaf parent : N}
    (tree : WellFounded old) (noChildren : ∀ i, ¬ old leaf i) (different : parent ≠ leaf)
    (edges : ∀ p i, new p i → old p i ∨ p = parent ∧ i = leaf) : WellFounded new := by
  have others : ∀ i, i ≠ leaf → Acc new i := by
    intro i
    induction i using tree.induction with
    | h i ih =>
      intro notLeaf
      refine Acc.intro i ?_
      intro p related
      rcases edges p i related with prior | ⟨_,byLeaf⟩
      · exact ih p prior (fun eq => noChildren i (eq ▸ prior))
      · exact (notLeaf byLeaf).elim
  refine ⟨fun i => ?_⟩
  by_cases isLeaf : i = leaf
  · subst i
    refine Acc.intro leaf (fun p related => others p ?_)
    rcases edges p leaf related with before | ⟨atParent,_⟩
    · exact fun eq => noChildren leaf (eq ▸ before)
    · exact fun eq => different (atParent.symm.trans eq)
  · exact others i isLeaf

private theorem wf_subrelation {N : Type} {old new : N → N → Prop}
    (tree : WellFounded old) (edges : ∀ p i, new p i → old p i) : WellFounded new := by
  refine ⟨fun i => ?_⟩
  induction i using tree.induction with
  | h i ih => exact Acc.intro i (fun p related => ih p (edges p i related))

theorem actual_engagement_wellFounded {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    WellFounded (holdsCreditFor G (r.stateAt n)) := by
  induction n with
  | zero => exact (initial_credit _ run.1).acyclic
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      let s := r.stateAt n
      have retainedOrNew (p i : Node) (after : holdsCreditFor G t p i) :
          holdsCreditFor G s p i ∨
          ∃ d job, a = .receive d (.work job) ∧ G.source d = p ∧ G.target d = i ∧
            ¬ owns root i (node s i) := by
        obtain ⟨e,source,held⟩ := after
        by_cases here : actor G a = i
        · subst i
          rcases local_parent_retained_or_received (actor_step move) held with
            prior | ⟨job,event,target,idle⟩
          · exact Or.inl ⟨e,source,prior⟩
          · exact Or.inr ⟨e,job,event,source,target,idle⟩
        · rw [other_endpoint move here] at held
          exact Or.inl ⟨e,source,held⟩
      by_cases newLeaf : ∃ d job, a = .receive d (.work job) ∧
          ¬ owns root (G.target d) (node s (G.target d))
      · obtain ⟨d,job,rfl,idle⟩ := newLeaf
        apply wf_attach_leaf (leaf := G.target d) (parent := G.source d) ih
        · rintro child ⟨e,source,held⟩
          have target := actual_parent_target run n child e held
          have balanced := actual_exact_credit run live n e
          unfold credit at balanced
          rw [target,held] at balanced
          simp only [ite_true] at balanced
          have inactive : ¬ owns root (G.source e) (node s (G.source e)) := source.symm ▸ idle
          have zero := (actual_inactivity run n _ inactive e rfl).2.2.2
          omega
        · intro same
          have head := remove_frame move
          have balanced := actual_exact_credit run live n d
          unfold credit at balanced
          rw [head,List.countP_cons] at balanced
          simp only [isWork,ite_true] at balanced
          have inactive : ¬ owns root (G.source d) (node s (G.source d)) := same.symm ▸ idle
          have zero := (actual_inactivity run n _ inactive d rfl).2.2
          omega
        · intro p i edge
          rcases retainedOrNew p i edge with unchanged | ⟨e,other,event,source,target,_⟩
          · exact Or.inl unchanged
          · cases event
            exact Or.inr ⟨source.symm,target.symm⟩
      · apply wf_subrelation ih
        intro p i edge
        rcases retainedOrNew p i edge with kept | ⟨d,job,event,_,target,idle⟩
        · exact kept
        · exact (newLeaf ⟨d,job,event,target.symm ▸ idle⟩).elim

theorem actual_credits {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    CreditInvariant G root (r.stateAt n) := by
  refine ⟨actual_exact_credit run live n,actual_parent_target run n,
    actual_engagement_wellFounded run live n,?_,?_⟩
  · intro e active
    by_contra inactive
    obtain ⟨noWake,noSearch,noRegister,_⟩ := actual_inactivity run n _ inactive e rfl
    simp [noWake,noSearch,noRegister] at active
  · intro e positive
    by_contra inactive
    have noDebt := (actual_inactivity run n _ inactive e rfl).2.2.2
    omega

theorem actual_report_no_work {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ (node (r.stateAt n) root).search.started = true ∧
      ∀ e, (node (r.stateAt n) (G.source e)).wakePending e = false ∧
        (node (r.stateAt n) (G.source e)).search.work.pending e = [] ∧
        (node (r.stateAt n) (G.source e)).registrationPending e = [] ∧
        (transit (r.stateAt n) e).countP isWork = 0 := by
  have move := run.2 _ _ _ report
  have localReport : localStep G root b old parents i (node (r.stateAt n) i) (.respond i ()) (node t i) :=
    actor_step move
  obtain ⟨_,isRoot,_,started,_,_,_⟩ := localReport
  subst i
  exact ⟨rfl,started,actual_report_no_work_if_credit move (actual_credits run live n)⟩


end DistributedAlgorithms.HybridBFS.Integrated


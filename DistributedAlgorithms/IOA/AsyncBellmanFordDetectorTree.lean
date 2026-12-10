import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorAccounting

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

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

private theorem retains_old_parent {i : Node} {s t : Local Edge} {a : Act Node Edge} {e : Edge}
    (move : localStep G root w i s a t) (kept : t.engagesVia = some e)
    (other : ∀ link m, a ≠ .receive link (.work m)) : s.engagesVia = some e := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,post⟩ := move
    rwa [post] at kept
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,link,_,post⟩ := move
    rw [post] at kept
    contradiction
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,post⟩ := move
    rwa [post] at kept
  | send d frame =>
    cases frame with
    | work m =>
      obtain ⟨_,_,_,tail,_,post⟩ := move
      rwa [post] at kept
    | acknowledgment =>
      obtain ⟨_,_,_,post⟩ := move
      simpa only [post,ackSent] using kept
  | receive d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,post⟩ := move
      simpa only [post,ackReceived] using kept
    | work m => exact (other d m rfl).elim

/-- The actual acknowledgment parents form a well-founded relation.
An inactive receiver has no child, and can only attach as a new leaf
to a sender that already owns outstanding work. -/
theorem actual_parent_order {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (n : Nat) :
    WellFounded (parentRelation G (r.stateAt n)) := by
  induction n with
  | zero => exact (initial_credits run.1).rootedOrder
  | succ n before =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using before
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases receives : ∃ d m, a = .receive d (.work m)
      · obtain ⟨d,m,rfl⟩ := receives
        obtain ⟨_,post⟩ := actor_step move
        change localAt t (G.target d) =
          workReceived G root w (G.target d) d m (localAt (r.stateAt n) (G.target d)) at post
        have running := actual_running run live n (G.target d)
        have notStopped : (localAt (r.stateAt n) (G.target d)).work.stopped ≠ true := by simp [running]
        rw [workReceived,ite_eq_right notStopped] at post
        by_cases active : G.target d = root ∨ (localAt (r.stateAt n) (G.target d)).engagesVia.isSome
        · rw [ite_eq_left active] at post
          apply wf_subrelation before
          rintro p i ⟨e,source,parent⟩
          refine ⟨e,source,?_⟩
          by_cases here : G.target d = i
          · subst i
            simpa only [post] using parent
          · rwa [other_endpoint move here] at parent
        · rw [ite_eq_right active] at post
          apply wf_attach_leaf (leaf := G.target d) (parent := G.source d) before
          · rintro child ⟨e,source,held⟩
            have ends := actual_parent_target run n child e held
            have credit := actual_exact_credit run live n e
            unfold returnedCredit at credit
            rw [ends,held] at credit
            simp only [ite_true] at credit
            have positive : (localAt (r.stateAt n) (G.source e)).outstanding e > 0 := by omega
            have idle : ¬ engaged root (G.source e) (localAt (r.stateAt n) (G.source e)) := by
              rwa [source]
            have zero := (actual_inactivity run n (G.source e) idle e rfl).2
            omega
          · intro same
            have queued : transit (r.stateAt n) d = .work m :: transit t d := by
              have part : Participates (PointToPoint.fifo d : Automaton (List Frame) (Act Node Edge))
                  (transit (r.stateAt n) d) (.receive d (.work m)) (transit t d) := move.2 (.inr d)
              simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part
            have credit := actual_exact_credit run live n d
            unfold returnedCredit at credit
            rw [queued,List.countP_cons] at credit
            simp only [isWork,ite_true] at credit
            have positive : (localAt (r.stateAt n) (G.source d)).outstanding d > 0 := by omega
            have idle : ¬ engaged root (G.source d) (localAt (r.stateAt n) (G.source d)) := by
              rwa [same]
            have zero := (actual_inactivity run n (G.source d) idle d rfl).2
            omega
          · rintro p i ⟨e,source,parent⟩
            by_cases here : G.target d = i
            · subst i
              rw [post] at parent
              exact Or.inr ⟨(Option.some.inj parent) ▸ source.symm,rfl⟩
            · rw [other_endpoint move here] at parent
              exact Or.inl ⟨e,source,parent⟩
      · apply wf_subrelation before
        rintro p i ⟨e,source,parent⟩
        refine ⟨e,source,?_⟩
        by_cases here : actor G a = i
        · subst i
          exact retains_old_parent (actor_step move) parent (fun d m eq => receives ⟨d,m,eq⟩)
        · rwa [other_endpoint move here] at parent

theorem actual_credits {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (n : Nat) :
    CreditsGoToRoot G root (r.stateAt n) := by
  refine ⟨actual_exact_credit run live n,actual_parent_target run n,actual_parent_order run live n,?_,?_⟩
  · intro e pending
    by_contra inactive
    exact pending ((actual_inactivity run n _ inactive) e rfl).1
  · intro e debt
    by_contra inactive
    have zero := ((actual_inactivity run n _ inactive) e rfl).2
    omega

/-- A real report in a stop-free execution certifies that all pending
work queues and all in-transit work frames are empty. -/
theorem actual_report_no_work {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) {n : Nat} {i : Node} {t : Config Node Edge}
    (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ ∀ e, (localAt (r.stateAt n) (G.source e)).work.pending e = [] ∧
      (transit (r.stateAt n) e).countP isWork = 0 :=
  completion_step_no_work (actual_credits run live n) (run.2 _ _ _ report)

end DistributedAlgorithms.AsyncBellmanFord.Detector

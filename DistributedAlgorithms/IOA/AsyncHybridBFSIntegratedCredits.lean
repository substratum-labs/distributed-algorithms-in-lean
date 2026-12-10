import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedModel

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

abbrev node (s : Config Node Edge) (i : Node) : LocalState Edge := s (.inl i)
abbrev transit (s : Config Node Edge) (e : Edge) : List Frame := s (.inr e)

def isWork : Frame → Bool
  | .work _ => true
  | .acknowledgment => false

def isAck : Frame → Bool
  | .work _ => false
  | .acknowledgment => true

def owns (root i : Node) (s : LocalState Edge) : Prop := i = root ∨ s.engagedVia.isSome

def holdsCreditFor (G : Wiring Node Edge) (s : Config Node Edge) (parent child : Node) : Prop :=
  ∃ e, G.source e = parent ∧ (node s child).engagedVia = some e

def credit (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) : Nat :=
  (transit s e).countP isWork +
    (if (node s (G.target e)).engagedVia = some e then 1 else 0) +
    (node s (G.target e)).acks (G.reverse e) +
    (transit s (G.reverse e)).countP isAck

structure CreditInvariant (G : Wiring Node Edge) (root : Node) (s : Config Node Edge) : Prop where
  balanced : ∀ e, (node s (G.source e)).outstanding e = credit G s e
  incoming : ∀ i e, (node s i).engagedVia = some e → G.target e = i
  acyclic : WellFounded (holdsCreditFor G s)
  pendingOwned : ∀ e, (node s (G.source e)).wakePending e = true ∨
      (node s (G.source e)).search.work.pending e ≠ [] ∨
      (node s (G.source e)).registrationPending e ≠ [] →
    owns root (G.source e) (node s (G.source e))
  debtOwned : ∀ e, (node s (G.source e)).outstanding e > 0 →
    owns root (G.source e) (node s (G.source e))

theorem initial_credit (s : Config Node Edge) (init : (network G root b old parents).initial s) :
    CreditInvariant G root s := by
  have localInit (i : Node) : node s i = makeInitial G old parents i := init (.inl i)
  have empty (e : Edge) : transit s e = [] := init (.inr e)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    simp [credit,localInit,makeInitial,empty]
  · intro i e h
    simp [localInit,makeInitial] at h
  · refine ⟨fun i => .intro i ?_⟩
    rintro j ⟨e,_,edge⟩
    simp [localInit,makeInitial] at edge
  · intro e waiting
    simp [localInit,makeInitial] at waiting
  · intro e positive
    simp [localInit,makeInitial] at positive

private theorem ready_has_no_nonroot_engagement {s : Config Node Edge}
    (valid : CreditInvariant G root s) (rootReady : ready G root (node s root)) :
    ∀ i, i ≠ root → (node s i).engagedVia = none := by
  intro i
  induction i using valid.acyclic.induction with
  | h i ih =>
    intro different
    cases engaged : (node s i).engagedVia with
    | none => rfl
    | some e =>
      have here := valid.incoming i e engaged
      have sourceDebt := valid.balanced e
      unfold credit at sourceDebt
      rw [here,engaged] at sourceDebt
      simp only [ite_true] at sourceDebt
      have positive : (node s (G.source e)).outstanding e > 0 := by omega
      by_cases rootParent : G.source e = root
      · have zero := (rootReady e rootParent).2.2.2
        rw [rootParent,zero] at positive
        omega
      · have idle := ih (G.source e) ⟨e,rfl,engaged⟩ rootParent
        have owning := valid.debtOwned e positive
        simp [owns,idle,rootParent] at owning

/-- With the credit invariant, the local root guard implies that both wake
and search traffic are exhausted. Projected frontier seeds still require
a separate proof that every recorded old node received its wake. -/
theorem ready_root_no_work {s : Config Node Edge}
    (valid : CreditInvariant G root s) (rootReady : ready G root (node s root)) :
    ∀ e, (node s (G.source e)).wakePending e = false ∧
      (node s (G.source e)).search.work.pending e = [] ∧
      (node s (G.source e)).registrationPending e = [] ∧ (transit s e).countP isWork = 0 := by
  intro e
  have finished := ready_has_no_nonroot_engagement valid rootReady
  have sourceReady : (node s (G.source e)).wakePending e = false ∧
      (node s (G.source e)).search.work.pending e = [] ∧
      (node s (G.source e)).registrationPending e = [] ∧ (node s (G.source e)).outstanding e = 0 := by
    by_cases here : G.source e = root
    · exact here.symm ▸ rootReady e here
    · have idle : ¬ owns root (G.source e) (node s (G.source e)) := by
        simp [owns,here,finished _ here]
      have noWork : ¬ ((node s (G.source e)).wakePending e = true ∨
          (node s (G.source e)).search.work.pending e ≠ [] ∨
          (node s (G.source e)).registrationPending e ≠ []) := fun h => idle (valid.pendingOwned e h)
      have wake : (node s (G.source e)).wakePending e = false := by
        cases value : (node s (G.source e)).wakePending e
        · rfl
        · exact (noWork (Or.inl value)).elim
      have noPending : (node s (G.source e)).search.work.pending e = [] :=
        Classical.byContradiction (fun waiting => noWork (Or.inr (Or.inl waiting)))
      have noNotices : (node s (G.source e)).registrationPending e = [] :=
        Classical.byContradiction (fun waiting => noWork (Or.inr (Or.inr waiting)))
      have zero : (node s (G.source e)).outstanding e = 0 := by
        by_contra! positive
        exact idle (valid.debtOwned e (by omega))
      exact ⟨wake,noPending,noNotices,zero⟩
  have eq := valid.balanced e
  rw [sourceReady.2.2.2] at eq
  unfold credit at eq
  exact ⟨sourceReady.1,sourceReady.2.1,sourceReady.2.2.1,by omega⟩

/-- A real block report uses the root's local readiness guard. The
pending work conclusion is conditional on the invariant at that boundary. -/
theorem actual_report_no_work_if_credit {s t : Config Node Edge}
    (move : (network G root b old parents).step s (.respond root ()) t)
    (valid : CreditInvariant G root s) :
    ∀ e, (node s (G.source e)).wakePending e = false ∧
      (node s (G.source e)).search.work.pending e = [] ∧
      (node s (G.source e)).registrationPending e = [] ∧ (transit s e).countP isWork = 0 := by
  have participates : Participates (process G root b old parents root)
      (node s root) (.respond root ()) (node t root) := move.2 (.inl root)
  have step : localStep G root b old parents root (node s root)
      (.respond root ()) (node t root) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using participates
  exact ready_root_no_work valid step.2.2.2.2.1

end DistributedAlgorithms.HybridBFS.Integrated


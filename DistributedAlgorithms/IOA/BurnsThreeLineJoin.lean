import DistributedAlgorithms.IOA.BurnsJoinedRings
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Fin

namespace DistributedAlgorithms.Burns

open scoped BigOperators

open IOA
open DistributedAlgorithms.Ring

variable {State Message Private : Type}
variable {P : Protocol State Message Private}

/-- Election safety concerns distinct announcing processes. Liveness is
required on every scheduled failure-free ring with distinct IDs. -/
def SolvesRingElection (P : Protocol State Message Private) : Prop :=
  ∀ {n : Nat} [NeZero n] (ids : Fin n → Nat), Function.Injective ids →
    ∃ tasks : TaskPartition (network P ringTarget ids),
      (∀ r, r.IsFairExecution tasks → StopFree r →
        ∃ i m u, r.events.get? m = some (.respond i (),u)) ∧
      (∀ r, r.IsFairExecution tasks → StopFree r →
        ∀ i j m n u v, r.events.get? m = some (.respond i (),u) →
          r.events.get? n = some (.respond j (),v) → i = j)

variable {h : Nat} [NeZero (2*h)] [NeZero (2*h*2)] [NeZero (2*h*3)]

def orderedPair (lines : Fin 3 → LineHistory P (2*h)) (first second : Fin 3) :
    Fin 2 → LineHistory P (2*h) :=
  Fin.cases (lines first) (fun _ => lines second)

omit [NeZero (2*h*2)] [NeZero (2*h*3)] in
private theorem consecutive_eq_ordered {k : Nat} [NeZero k]
    (lines : Fin 3 → LineHistory P (2*h)) (order : Fin k → Fin 3) (j : Fin k) :
    consecutiveLines (fun i => lines (order i)) j =
      orderedPair lines (order j) (order (advance j 1)) := by
  funext i
  have choices : i = 0 ∨ i = 1 := by
    have bound := i.isLt
    by_cases zero : i.val = 0
    · exact Or.inl (Fin.ext zero)
    · exact Or.inr (Fin.ext (by omega))
  rcases choices with rfl | rfl
  · change lines (order (advance j 0)) = lines (order j)
    rw [advance_zero]
  · rfl

omit [NeZero (2*h*3)] in
private theorem window_candidate_cast {lines other : Fin 2 → LineHistory P (2*h)}
    (eq : other = lines) (seam : BoundedSeam P other) (p : Fin (2*h*2)) :
    windowCandidate lines (eq ▸ seam) p ↔ windowCandidate other seam p := by
  cases eq
  rfl

variable (lines : Fin 3 → LineHistory P (2*h))

variable (seams : ∀ i j : Fin 3, i ≠ j → BoundedSeam P (orderedPair lines i j))

def DirectedWindow (i j : Fin 3) : Prop :=
  ∃ distinct : i ≠ j, ∃ p : Fin (2*h*2), h ≤ p.val ∧ p.val < 3*h ∧
    windowCandidate (orderedPair lines i j) (seams i j distinct) p

omit [NeZero (2*h*3)] in
private theorem cyclic_order_winner {k : Nat} [NeZero k] [NeZero (2*h*k)]
    (elects : SolvesRingElection P) (enough : 2 ≤ k)
    (separate : Function.Injective (fun x : Fin 3 × Fin (2*h) => (lines x.1).uid x.2))
    (drained : ∀ j e, insideLine e → queue (lines j).endState e = [])
    (blocked : ∀ j i, ¬ CanSendLocally P (node (lines j).endState i))
    (order : Fin k → Fin 3) (distinctOrder : Function.Injective order) :
    ∃! j, DirectedWindow lines seams (order j) (order (advance j 1)) := by
  let cyclic := fun j => lines (order j)
  have nextDistinct (j : Fin k) : order j ≠ order (advance j 1) := by
    intro same
    exact before_lap_ne j (k := 1) (by decide) (by omega) (distinctOrder same).symm
  let chosen (j : Fin k) : BoundedSeam P (consecutiveLines cyclic j) :=
    (consecutive_eq_ordered lines order j).symm ▸ seams _ _ (nextDistinct j)
  obtain ⟨closed⟩ := close_bounded_seams enough cyclic (fun j => drained (order j))
    (fun j => blocked (order j)) chosen
  have uidDistinct : Function.Injective (cyclicIDs cyclic) := by
    apply cyclic_ids_injective
    intro a b eq
    have same : (order a.1,a.2) = (order b.1,b.2) := separate eq
    exact Prod.ext (distinctOrder (congrArg Prod.fst same)) (congrArg (fun x : Fin 3 × Fin (2*h) => x.2) same)
  obtain ⟨tasks,live,safe⟩ := elects _ uidDistinct
  obtain ⟨winner,winning,sole⟩ := unique_elected_window enough cyclic chosen closed tasks live safe
  have agree (j : Fin k) :
      (∃ p : Fin (2*h*2), h ≤ p.val ∧ p.val < 3*h ∧
        windowCandidate (consecutiveLines cyclic j) (chosen j) p) ↔
        DirectedWindow lines seams (order j) (order (advance j 1)) := by
    constructor
    · rintro ⟨p,low,high,hit⟩
      exact ⟨nextDistinct j,p,low,high,(window_candidate_cast
        (consecutive_eq_ordered lines order j).symm (seams _ _ (nextDistinct j)) p).mp hit⟩
    · rintro ⟨ne,p,low,high,hit⟩
      exact ⟨p,low,high,(window_candidate_cast
        (consecutive_eq_ordered lines order j).symm (seams _ _ ne) p).mpr hit⟩
  exact ⟨winner,(agree winner).mp winning,fun j win => sole j ((agree j).mpr win)⟩

private theorem no_three_pair_choices (ab ba bc cb ca ac : Prop)
    (abOrBa : ab ∨ ba) (bcOrCb : bc ∨ cb) (caOrAc : ca ∨ ac)
    (abBc : ¬(ab ∧ bc)) (bcCa : ¬(bc ∧ ca)) (caAb : ¬(ca ∧ ab))
    (baCb : ¬(ba ∧ cb)) (cbAc : ¬(cb ∧ ac)) (acBa : ¬(ac ∧ ba)) :
    False := by
  tauto

include seams in
/-- Six ordered joins cannot all have a bounded seam. Each two-line ring
needs a winning orientation. The two three-line orientations permit at
most one winner each, contrary to the three two-line choices. -/
theorem bounded_seams_impossible
    (elects : SolvesRingElection P)
    (separate : Function.Injective (fun x : Fin 3 × Fin (2*h) => (lines x.1).uid x.2))
    (drained : ∀ j e, insideLine e → queue (lines j).endState e = [])
    (blocked : ∀ j i, ¬ CanSendLocally P (node (lines j).endState i)) : False := by
  let win := DirectedWindow lines seams
  have winners {k : Nat} [NeZero k] [NeZero (2*h*k)] (large : 2 ≤ k)
      (order : Fin k → Fin 3) (inj : Function.Injective order) :
      ∃! j, win (order j) (order (advance j 1)) :=
    cyclic_order_winner lines seams elects large separate drained blocked order inj
  have two (i j : Fin 3) (different : i ≠ j) : win i j ∨ win j i := by
    let order : Fin 2 → Fin 3 := Fin.cases i (fun _ => j)
    have shapes (x : Fin 2) : x = 0 ∨ x = 1 := by
      by_cases same : x.val = 0
      · exact Or.inl (Fin.ext same)
      · have := x.isLt
        exact Or.inr (Fin.ext (by omega))
    have inj : Function.Injective order := by
      intro a b eq
      rcases shapes a with rfl | rfl <;> rcases shapes b with rfl | rfl
      · rfl
      · exact (different eq).elim
      · exact (different eq.symm).elim
      · rfl
    obtain ⟨slot,chosen,_⟩ := winners (by decide) order inj
    rcases shapes slot with rfl | rfl
    · exact Or.inl chosen
    · exact Or.inr chosen
  have limit (order : Fin 3 → Fin 3) (inj : Function.Injective order)
      {a b : Fin 3} (different : a ≠ b) :
      ¬(win (order a) (order (advance a 1)) ∧ win (order b) (order (advance b 1))) := by
    rintro ⟨first,second⟩
    obtain ⟨slot,_,sole⟩ := winners (by decide) order inj
    exact different ((sole a first).trans (sole b second).symm)
  let backward : Fin 3 → Fin 3 := Fin.rev
  have backwardInj : Function.Injective backward := fun _ _ eq => by
    have back := congrArg Fin.rev eq
    simpa [backward] using back
  exact no_three_pair_choices _ _ _ _ _ _
    (two 0 1 (by decide)) (two 1 2 (by decide)) (two 2 0 (by decide))
    (limit id Function.injective_id (a := 0) (b := 1) (by decide))
    (limit id Function.injective_id (a := 1) (b := 2) (by decide))
    (limit id Function.injective_id (a := 2) (b := 0) (by decide))
    (limit backward backwardInj (a := 1) (b := 0) (by decide))
    (limit backward backwardInj (a := 0) (b := 2) (by decide))
    (limit backward backwardInj (a := 2) (b := 1) (by decide))

def pairedIDs {w : Nat} (left right : Fin w → Nat) (p : Fin (w*2)) : Nat :=
  let loc := (blockCoordinates w 2).symm p
  (Fin.cases (motive := fun _ => Fin w → Nat) left (fun _ => right) loc.1) loc.2

omit [NeZero (2*h*3)] [NeZero (2*h*2)] in
private theorem two_history_ids (a b : LineHistory P (2*h)) :
    cyclicIDs (Fin.cases a (fun _ => b)) = pairedIDs a.uid b.uid := by
  funext p
  obtain ⟨⟨j,i⟩,rfl⟩ := (blockCoordinates (2*h) 2).surjective p
  change cyclicIDs (Fin.cases a (fun _ => b)) (place j i) = pairedIDs a.uid b.uid (place j i)
  have casesJ : j = 0 ∨ j = 1 := by
    have bound := j.isLt
    by_cases first : j.val = 0
    · exact Or.inl (Fin.ext first)
    · exact Or.inr (Fin.ext (by omega))
  rw [cyclic_ids_place]
  simp only [pairedIDs,place,Equiv.symm_apply_apply]
  rcases casesJ with rfl | rfl <;> rfl

omit [NeZero (2*h*3)] in
theorem add_line_costs {a b : Fin (2*h) → Nat} {first second : Nat}
    (left : LineCost P a first) (right : LineCost P b second) :
    LineCost P (pairedIDs a b) (first+second) := by
  obtain ⟨s,t,A,startA,runA,quietA,costA⟩ := left
  obtain ⟨v,u,B,startB,runB,quietB,costB⟩ := right
  let firstLine : LineHistory P (2*h) := ⟨a,s,t,A,startA,runA,quietA⟩
  let secondLine : LineHistory P (2*h) := ⟨b,v,u,B,startB,runB,quietB⟩
  let pair : Fin 2 → LineHistory P (2*h) := Fin.cases firstLine (fun _ => secondLine)
  obtain ⟨trace,init,run,count,events⟩ := cyclic_baseline pair
  have identities : cyclicIDs pair = pairedIDs a b := two_history_ids firstLine secondLine
  have allowed := baseline_keeps_outer_cut pair (fun act member => (events act).1 member)
  rw [identities] at init run
  refine ⟨_,_,trace,init,run,allowed,?_⟩
  rw [count,Fin.sum_univ_two]
  exact Nat.add_le_add costA costB

/-- The operational three-line lemma for Burns's message lower bound.
Among three pairwise ID-disjoint even lines each permitting `cost` sends,
one ordered join permits at least twice that cost plus half the width. -/
theorem three_line_join (elects : SolvesRingElection P)
    (ids : Fin 3 → Fin (2*h) → Nat)
    (distinct : Function.Injective (fun x : Fin 3 × Fin (2*h) => ids x.1 x.2))
    (cost : Nat) (runs : ∀ j, LineCost P (ids j) cost) :
    ∃ a b : Fin 3, a ≠ b ∧ LineCost P (pairedIDs (ids a) (ids b)) (2*cost+h) := by
  classical
  by_contra! bounded
  have noJoin (a b : Fin 3) (ne : a ≠ b) :
      ¬ LineCost P (pairedIDs (ids a) (ids b)) (2*cost+h) := fun hit => bounded a b ne hit
  have noLine (j : Fin 3) : ¬ LineCost P (ids j) (2*cost+h) := by
    intro large
    let next := advance j 1
    have different : j ≠ next :=
      fun same => before_lap_ne j (k := 1) (by decide) (by decide) same.symm
    obtain ⟨s,t,a,initial,run,quiet,paid⟩ := add_line_costs large (runs next)
    exact noJoin j next different ⟨s,t,a,initial,run,quiet,by omega⟩
  have witnesses (j : Fin 3) : ∃ line : LineHistory P (2*h),
      line.uid = ids j ∧ cost ≤ sends line.actions ∧
      (∀ e, insideLine e → queue line.endState e = []) ∧
      ∀ i, ¬ CanSendLocally P (node line.endState i) := by
    obtain ⟨s,t,a,initial,run,quiet,paid,drained,saturated⟩ :=
      saturated_open_line (runs j) (noLine j)
    exact ⟨⟨ids j,s,t,a,initial,run,quiet⟩,rfl,paid,drained,
      fun i => local_blocked_by_open_saturation (i := i) saturated⟩
  choose lines identities enough drained blocked using witnesses
  have separated : Function.Injective (fun x : Fin 3 × Fin (2*h) => (lines x.1).uid x.2) := by
    intro a b equal
    apply distinct
    simpa only [identities] using equal
  have canChoose (a b : Fin 3) (different : a ≠ b) : Nonempty (BoundedSeam P (orderedPair lines a b)) := by
    apply bounded_seam_for_pair (baseline := 2*cost)
    · rw [Fin.sum_univ_two,Nat.two_mul]
      exact Nat.add_le_add (enough a) (enough b)
    · intro j
      exact Fin.cases (drained a) (fun _ => drained b) j
    · change ¬ LineCost P (cyclicIDs (Fin.cases (lines a) (fun _ => lines b))) (2*cost+h)
      rw [two_history_ids,identities,identities]
      exact noJoin a b different
  exact bounded_seams_impossible lines (fun a b ne => Classical.choice (canChoose a b ne))
    elects separated drained blocked

end DistributedAlgorithms.Burns

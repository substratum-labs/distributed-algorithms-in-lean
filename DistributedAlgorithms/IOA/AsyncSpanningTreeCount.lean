import DistributedAlgorithms.IOA.AsyncSpanningTreeReach
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DistributedAlgorithms.AsyncSpanningTree

open IOA
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private def sentBit (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) : Nat :=
  (node s (G.source e)).sent e |>.toNat

private def sendDelta (a : Act Node Edge) (e : Edge) : Nat :=
  match a with
  | .send d _ => if d = e then 1 else 0
  | _ => 0

omit [Fintype Edge] in
private theorem sent_delta {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) (e : Edge) :
    sentBit G t e = sentBit G s e + sendDelta a e := by
  unfold sentBit
  rw [sent_effect move e]
  cases a <;> simp only [sendDelta,Nat.add_zero]
  case send d m =>
    by_cases same : d = e
    · subst d
      have unsent : (node s (G.source e)).sent e = false := (owner_step move).2.2.2.1
      simp [unsent]
    · simp [same]

theorem send_accounting (run : r.IsExecution (network G root)) (k : Nat) :
    PointToPoint.sendCount r k = ∑ e, sentBit G (r.stateAt k) e := by
  induction k with
  | zero =>
    have start (e : Edge) : node (r.stateAt 0) (G.source e) = initial := run.1 (.inl (G.source e))
    simp [PointToPoint.sendCount,Word.count,Word.rank,sentBit,start,initial]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,PointToPoint.sendCount,Word.count_succ,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      have total : (∑ e, sentBit G t e) =
          (∑ e, sentBit G (r.stateAt k) e) + (∑ e, sendDelta a e) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => sent_delta (run.2 _ _ _ hit) e)
      rw [total,← ih]
      cases a <;> simp [PointToPoint.sendCount,Word.count_succ,hit,sendDelta]
      case send e _ =>
        rw [Finset.sum_eq_single e]
        · simp
        · intro j _ other
          simp [Ne.symm other]
        · simp

/-- Asynchronous first-arrival spanning tree construction sends at most
one search per directed link, in every legal prefix. -/
theorem send_bound (run : r.IsExecution (network G root)) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge := by
  rw [send_accounting run]
  simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset Edge)
    (fun e => sentBit G (r.stateAt k) e) 1 (by
      intro e _
      unfold sentBit
      cases (node (r.stateAt k) (G.source e)).sent e <;> decide)

end DistributedAlgorithms.AsyncSpanningTree

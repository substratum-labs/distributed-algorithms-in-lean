import DistributedAlgorithms.IOA.AsyncLayeredBFSPhaseLimit

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def countSent (accept : Frame → Bool) : Act Node Edge → Nat
  | .send _ frame => if accept frame then 1 else 0
  | _ => 0

def isExploration (frame : Frame) : Bool := isSearch frame || isAnswer frame

variable [Fintype Edge]

omit [DecidableEq Node] in
private theorem count_sent_sum (accept : Frame → Bool) (act : Act Node Edge) :
    countSent accept act = ∑ e, sentOn e accept act := by
  cases act <;> simp [countSent,sentOn]
  case send d frame =>
    cases marked : accept frame with
    | false => simp
    | true =>
      simp only [ite_true,and_true]
      rw [Finset.sum_eq_single d]
      · simp
      · intro e _ ne
        simp [Ne.symm ne]
      · simp

omit [DecidableEq Node] in
theorem sum_port_occurrences (accept : Frame → Bool) (k : Nat) :
    occurrences r (countSent accept) k = ∑ e, occurrences r (sentOn e accept) k := by
  induction k with
  | zero => simp [occurrences]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [occurrences,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      simp only [occurrences,hit,ih,count_sent_sum,Finset.sum_add_distrib]

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem exploration_occurrences_add (k : Nat) :
    occurrences r (countSent isExploration) k =
      occurrences r (countSent isSearch) k + occurrences r (countSent isAnswer) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [occurrences,hit] using ih
    | some event =>
      obtain ⟨act,t⟩ := event
      have one : countSent isExploration act = countSent isSearch act + countSent isAnswer act := by
        cases act <;> simp [countSent]
        case send e frame => cases frame <;> rfl
      simp [occurrences,hit,ih,one,Nat.add_assoc,Nat.add_left_comm]

/-- Across an arbitrary legal prefix there are at most two exploration
messages per directed port in aggregate: one search and one answer. -/
theorem exploration_messages_le_two_per_port (run : r.IsExecution (network G root)) (k : Nat) :
    occurrences r (countSent isExploration) k ≤ 2 * Fintype.card Edge := by
  have search : (∑ e, occurrences r (sentOn e isSearch) k) ≤ Fintype.card Edge := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun e _ => search_send_count_le_one run e k)
  have answer : (∑ e, occurrences r (sentOn e isAnswer) k) ≤ Fintype.card Edge := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun e _ => answer_send_count_le_one run e k)
  rw [exploration_occurrences_add,sum_port_occurrences,sum_port_occurrences]
  omega

end DistributedAlgorithms.LayeredBFS

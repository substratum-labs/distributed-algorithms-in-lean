import DistributedAlgorithms.SparseStopping

namespace DistributedAlgorithms.SparseStopping
open StoppingConsensus
variable {n : Nat} {V : Type} [DecidableEq V]
variable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f : Nat)

private theorem state_after_witness {r t : Nat} {v a} (later : r ≤ t)
    (h : (SparseStopping.run x s g f r v).witness = some a) :
    SparseStopping.run x s g f t v = SparseStopping.run x s g f r v := by
  induction later with
  | refl => rfl
  | step _ ih =>
    exact (run_retains x s g f _ v a (by rw [ih]; exact h)).trans ih

private theorem positive_payload {r : Nat} {v a} (pos : r ≠ 0) (h : payload x s g f r v = some a) :
    (SparseStopping.run x s g f r v).arrival.map (·+1) = some r ∧
    (SparseStopping.run x s g f r v).witness = some a := by
  by_cases time : r < f+1
  · by_cases due : (SparseStopping.run x s g f r v).arrival.map (·+1) = some r
    · exact ⟨due,by simpa [payload,localPayload,pos,time,due] using h⟩
    · simp [payload,localPayload,pos,time,due] at h
  · simp [payload,localPayload,time] at h

/-- Two positive rounds offering a payload must be the same witness-send round. -/
theorem unique_rebroadcast (r t : Nat) (v : Fin n) (a b : V) (pr : r ≠ 0) (pt : t ≠ 0)
    (hr : payload x s g f r v = some a) (ht : payload x s g f t v = some b) : r = t := by
  obtain ⟨ar,wr⟩ := positive_payload x s g f pr hr
  obtain ⟨at',wt⟩ := positive_payload x s g f pt ht
  rcases Nat.le_total r t with le | le
  · rw [state_after_witness x s g f le wr,ar] at at'
    exact Option.some.inj at'
  · rw [state_after_witness x s g f le wt,at'] at ar
    exact (Option.some.inj ar).symm

private def row (t : Nat) (u : Fin n) :=
  ((List.finRange n).filter fun v => (SparseStopping.packet s g t (payload x s g f t) u v).isSome).length

private theorem row_bound (t : Nat) (u : Fin n) : row x s g f t u ≤ n-1 := by
  let targets := (List.finRange n).filter fun v => (SparseStopping.packet s g t (payload x s g f t) u v).isSome
  have nd : (u :: targets).Nodup := List.nodup_cons.mpr
    ⟨by simp [targets,packet,no_self_send],(List.nodup_finRange n).filter _⟩
  have h := nd.length_le_of_subset (show u :: targets ⊆ List.finRange n from fun v _ => List.mem_finRange v)
  change targets.length ≤ n-1
  simp only [List.length_cons,List.length_finRange] at h
  omega

private theorem empty_row {t u} (none : payload x s g f t u = Option.none) : row x s g f t u = 0 := by
  unfold row
  have h (v : Fin n) : SparseStopping.packet s g t (payload x s g f t) u v = Option.none := by
    simp [packet,none]
  simp [h,List.filter_eq_nil_iff.mpr]

/-- Actual nonempty transmissions by one sender in a finite prefix. -/
def senderCount (u : Fin n) : Nat → Nat
  | 0 => 0
  | t+1 => senderCount u t + row x s g f t u

/-- A sender can occupy at most n−1 ports in its initial round and at most n−1
in its unique positive witness-send round, including when it crashes mid-send. -/
theorem sender_cost (u : Fin n) (T : Nat) : senderCount x s g f u T ≤ 2*(n-1) := by
  let tag := ((SparseStopping.run x s g f T u).arrival.map (·+1)).getD 0
  have support (t : Nat) (lt : t<T) (positive : t ≠ 0) (other : t ≠ tag) :
      row x s g f t u = 0 := by
    apply empty_row
    cases hp : payload x s g f t u with
    | none => rfl
    | some a =>
      obtain ⟨arr,wit⟩ := positive_payload x s g f positive hp
      exact False.elim (other (by simp [tag,state_after_witness x s g f (Nat.le_of_lt lt) wit,arr]))
  have limit (t : Nat) (le : t ≤ T) : senderCount x s g f u t ≤
      (if 0<t then n-1 else 0) + (if tag<t then n-1 else 0) := by
    induction t with
    | zero => simp [senderCount]
    | succ t ih =>
      have before := ih (by omega)
      have per := row_bound x s g f t u
      simp only [senderCount]
      by_cases initial : t=0
      · subst t; simp [senderCount]; omega
      · have start : 0<t := Nat.pos_of_ne_zero initial
        by_cases now : t=tag
        · have notYet : ¬ tag<t := by omega
          have due : tag<t+1 := by omega
          simp only [start,Nat.zero_lt_succ,notYet,due,ite_true,ite_false,Nat.add_zero] at before ⊢
          omega
        · have zero := support t (by omega) initial now
          have same : (tag < t+1) = (tag<t) := propext (by omega)
          simpa only [zero,Nat.add_zero,same,start,Nat.zero_lt_succ,ite_true] using before
  have h := limit T (Nat.le_refl _)
  split at h <;> split at h <;> omega

private theorem sum_add (xs : List α) (a b : α → Nat) :
    (xs.map (fun v => a v + b v)).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

private theorem count_all (t : Nat) : SparseStopping.messages x s g f t =
    ((List.finRange n).map (fun u => senderCount x s g f u t)).sum := by
  induction t with
  | zero => simp [SparseStopping.messages,senderCount,List.map_const',List.sum_replicate_nat]
  | succ t ih =>
    simp only [SparseStopping.messages,ih,senderCount,sum_add]
    rw [SparseStopping.roundMessages,List.length_flatMap]; rfl

theorem messages_bound (t : Nat) : SparseStopping.messages x s g f t ≤ 2*n*(n-1) := by
  rw [count_all]
  have bounded (xs : List (Fin n)) :
      (xs.map (fun u => senderCount x s g f u t)).sum ≤ xs.length*(2*(n-1)) := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (sender_cost x s g f u t) ih
  simpa [Nat.mul_left_comm,Nat.mul_assoc] using bounded (List.finRange n)

end DistributedAlgorithms.SparseStopping

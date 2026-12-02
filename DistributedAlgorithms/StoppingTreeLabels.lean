import DistributedAlgorithms.StoppingTreeAgreement
import DistributedAlgorithms.StoppingTreeTraffic

/-!
# Final labels in ordinary EIGStop

Nancy A. Lynch, *Distributed Algorithms* (1996), §6.2.3, pp. 111–114,
Lemmas 6.11–6.13 and Theorem 6.14. [Publisher's book record](https://www.educate.elsevier.com/book/details/9781558603486).

At boundary `f+1`, `lookup_root` gives the owner's input even in a frozen tree.
For a child of depth `h+1`, the only opportunity to update it was the receive
step following send index `h`. On printed p. 110 that step assigns a decoration,
including an explicit null for a missing report. In `treeRun` an unexecuted
step also leaves the raw slot empty. `finalDecoration` records whether the
assignment step ran. The decision default belongs to the later choice from W.

The exercise numbers on printed pp. 154–155 have their own scope.

| Exercise | Scope in the frozen run |
| --- | --- |
| 6.11 | All three clauses hold for assigned decorations. For raw slots the empty-child clause requires a receiver that processed the layer. Coverage of an unconditional raw-slot reading is partial. |
| 6.12 | The first clause of Lemma 6.12 is the arbitrary-prefix result below. Origin and omission of the observer are the other two main-text clauses. |

Exercises 6.13 and 6.13† concern early decisions. Exercise 6.14 changes the
send rule and has partial simulation evidence. Exercise 6.15 concerns OptEIGStop.
-/

namespace DistributedAlgorithms.StoppingTree
open StoppingConsensus

variable {n : Nat} {V : Type} (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f : Nat)

private theorem lookup_at_depth (t : Nat) (i : Fin n) (l : List (Fin n)) (le : l.length ≤ t) :
    treeRun x s g f t i l = treeRun x s g f l.length i l := by
  induction le with
  | refl => rfl
  | step earlier ih => exact (lookup_retained x s g f _ i l earlier).trans ih

/-- Final child and parent slots at their respective owners. A self-copy uses
the local parent. A peer copy uses the actual emission in the parent's round. -/
theorem final_child_eq (i j : Fin n) (l : List (Fin n))
    (due : l.length < f+1) (simple : (l ++ [j]).Nodup) :
    treeRun x s g f (f+1) i (l ++ [j]) =
      if live s (l.length+1) i = true ∧ (j = i ∨ emitted s g l.length j i = true)
      then treeRun x s g f (f+1) j l else none := by
  obtain ⟨parent, _, disjoint⟩ := List.nodup_append.mp simple
  have level := path_mem_iff.mpr (And.intro rfl parent)
  have fresh : j ∉ l := fun mem => disjoint j mem j (by simp) rfl
  have depth : (l ++ [j]).length = l.length+1 := by simp
  have unwritten : treeRun x s g f l.length i (l ++ [j]) = none := by
    cases slot : treeRun x s g f l.length i (l ++ [j]) with
    | none => rfl
    | some a =>
      have bound := (report_history x s g f l.length i _ a slot).2.2
      omega
  calc
    _ = treeRun x s g f (l.length+1) i (l ++ [j]) := by
      simpa only [depth] using lookup_at_depth x s g f (f+1) i (l ++ [j]) (by omega)
    _ = _ := by
      rw [lookup_received, lookup_at_depth x s g f (f+1) j l (Nat.le_of_lt due)]
      simp only [due, level, fresh, unwritten, not_false_eq_true, and_true, true_and]

/-- Lemma 6.11(2). The sender may stop during the very send that supplied this child. -/
theorem lemma_6_11_child_some {i j : Fin n} {l : List (Fin n)} {a : V}
    (seen : treeRun x s g f (f+1) i (l ++ [j]) = some a) :
    treeRun x s g f (f+1) j l = some a := by
  obtain ⟨_, level, bound⟩ := report_history x s g f (f+1) i _ a seen
  simp only [List.length_append, List.length_singleton] at bound
  rw [final_child_eq x s g f i j l (by omega) (path_simple level)] at seen
  split at seen
  · exact seen
  · contradiction

/-- Lemma 6.11(3) for a raw slot. A receiver that processed the layer has an
empty child exactly when the final parent is empty or the peer send was missed. -/
theorem lemma_6_11_child_none_iff (i j : Fin n) (l : List (Fin n))
    (due : l.length < f+1) (simple : (l ++ [j]).Nodup)
    (processed : live s (l.length+1) i = true) :
    treeRun x s g f (f+1) i (l ++ [j]) = none ↔
      treeRun x s g f (f+1) j l = none ∨ (j ≠ i ∧ emitted s g l.length j i = false) := by
  rw [final_child_eq x s g f i j l due simple]
  by_cases self : j = i <;> cases emitted s g l.length j i <;> simp [processed, self]

/-- Observe the actual final slot of a distinct-name label whose assignment
boundary was reached locally. Outer `none` means unwritten, `some none` an
assigned null, and `some (some a)` an assigned value. The root has depth zero. -/
def finalDecoration (i : Fin n) (l : List (Fin n)) : Option (Option V) :=
  if l.length ≤ f+1 ∧ l.Nodup ∧ live s l.length i = true then
    some (treeRun x s g f (f+1) i l)
  else none

/-- An explicit null in the sense of the printed assignment entails the
empty-parent or missed-peer alternative, including when the receiver later stops. -/
theorem lemma_6_11_assigned_null {i j : Fin n} {l : List (Fin n)}
    (assigned : finalDecoration x s g f i (l ++ [j]) = some none) :
    treeRun x s g f (f+1) j l = none ∨ (j ≠ i ∧ emitted s g l.length j i = false) := by
  unfold finalDecoration at assigned
  split at assigned
  · rename_i written
    obtain ⟨due, simple, processed⟩ := written
    simp only [List.length_append, List.length_singleton] at due processed
    exact (lemma_6_11_child_none_iff x s g f i j l due simple processed).mp (Option.some.inj assigned)
  · contradiction

/-- Lemma 6.11(3) for assigned decorations. An explicit null child has an
explicit null parent at the sender, or the peer send was missed. -/
theorem lemma_6_11_null_parent_or_missed {i j : Fin n} {l : List (Fin n)}
    (assigned : finalDecoration x s g f i (l ++ [j]) = some none) :
    finalDecoration x s g f j l = some none ∨ (j ≠ i ∧ emitted s g l.length j i = false) := by
  have raw := lemma_6_11_assigned_null x s g f assigned
  unfold finalDecoration at assigned ⊢
  split at assigned
  · rename_i written
    obtain ⟨bound, simple, processed⟩ := written
    simp only [List.length_append, List.length_singleton] at bound processed
    by_cases alive : live s l.length j = true
    · have parent : l.length ≤ f+1 ∧ l.Nodup ∧ live s l.length j = true :=
        ⟨by omega, (List.nodup_append.mp simple).1, alive⟩
      simpa only [ite_eq_left parent, Option.some.injEq] using raw
    · cases crash : s j with
      | none => simp [live, crash] at alive
      | some k =>
        have past : k < l.length := by simpa [live, crash] using alive
        refine .inr ⟨?_, silent_after_crash s g j i k l.length crash past⟩
        rintro rfl
        simp [live, crash] at processed
        omega
  · contradiction

/-- Lemma 6.12(1). At every prefix ending in `j`, read the preceding label
in `j`'s own final tree. The suffix may contain any number of further relays. -/
theorem lemma_6_12_prefix {i j : Fin n} {l y : List (Fin n)} {a : V}
    (pre : (l ++ [j]).IsPrefix y) (seen : treeRun x s g f (f+1) i y = some a) :
    treeRun x s g f (f+1) j l = some a := by
  obtain ⟨suffix, rfl⟩ := pre
  induction suffix generalizing l j with
  | nil => exact lemma_6_11_child_some x s g f (by simpa using seen)
  | cons p rest ih =>
    have atRelay := ih (l := l ++ [j]) (j := p) (by simpa [List.append_assoc] using seen)
    exact lemma_6_11_child_some x s g f atRelay

/-- Lemma 6.12(2). The first name supplies the input. For the empty label
the input belongs to the observing process itself. -/
theorem lemma_6_12_origin {i : Fin n} {y : List (Fin n)} {a : V}
    (seen : treeRun x s g f (f+1) i y = some a) : x (y.head?.getD i) = a :=
  (report_history x s g f (f+1) i y a seen).1.origin

/-- Lemma 6.12(3). Each populated slot has a witness for the same value in
the same tree whose label omits the observer. -/
theorem lemma_6_12_omits_observer {i : Fin n} {y : List (Fin n)} {a : V}
    (seen : treeRun x s g f (f+1) i y = some a) :
    ∃ l, i ∉ l ∧ treeRun x s g f (f+1) i l = some a := by
  by_cases inside : i ∈ y
  · obtain ⟨l, rest, rfl⟩ := List.append_of_mem inside
    have simple := path_simple (report_history x s g f (f+1) i _ a seen).2.1
    have disjoint := (List.nodup_append.mp simple).2.2
    exact ⟨l, fun mem => disjoint i mem i (by simp) rfl,
      lemma_6_12_prefix x s g f ⟨rest, by simp⟩ seen⟩
  · exact ⟨y, inside, seen⟩

/-- Lemma 6.13. Any two processes that reach the deadline have the same W
by membership, even if one of them is scheduled to stop later. -/
theorem lemma_6_13_learned_values_agree [DecidableEq V] (budget : (events s).length ≤ f)
    (i j : Fin n) (hi : live s (f+1) i = true) (hj : live s (f+1) j = true) (a : V) :
    a ∈ learnedValues x s g f (f+1) i ↔ a ∈ learnedValues x s g f (f+1) j := by
  rw [learned_values_match_full x s g f _ i a (Nat.le_refl _),
    learned_values_match_full x s g f _ j a (Nat.le_refl _)]
  exact sets_at_deadline x s g f budget i j hi hj a

/- Theorem 6.14 uses `agreement` for all decisions under the crash budget,
`termination` for each never-stopping process, and `unanimous_validity` for
agreement of all inputs. `decision_matches_full` and `observation_matches_full`
use the same input, schedule, partial sends, deadline and default in both runs.
`packetMessages_bound` counts at most min(t,f+1) * n * (n-1) directed peer
packets. `bundle_length_le_pow` counts at most (n-1)^h report entries in one
bundle at send index h, including entries carrying an empty slot. -/

end DistributedAlgorithms.StoppingTree

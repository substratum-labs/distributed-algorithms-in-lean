import DistributedAlgorithms.StoppingConsensus

namespace DistributedAlgorithms.StoppingConsensus

/-- One entry per distinct failed process. Simultaneous stops give repeated round numbers. -/
def events {n} (s : Schedule n) : List Nat := (List.finRange n).filterMap s

theorem exists_clean_round {n} (s : Schedule n) (f : Nat) (bound : (events s).length ≤ f) :
    ∃ t < f+1, ∀ v, s v ≠ some t := by
  apply Classical.byContradiction; intro missing
  have subset : List.range (f+1) ⊆ events s := by
    intro t mem
    have ht := List.mem_range.mp mem
    by_cases event : ∃ v, s v = some t
    · obtain ⟨v,hv⟩ := event
      exact List.mem_filterMap.mpr ⟨v,List.mem_finRange v,hv⟩
    · exact False.elim (missing ⟨t,ht,fun v hv => event ⟨v,hv⟩⟩)
  have h := List.nodup_range.length_le_of_subset subset
  simp only [List.length_range] at h
  omega

theorem exists_nonfaulty {n f} (s : Schedule n) (bound : (events s).length ≤ f) (lt : f < n) :
    ∃ v, s v = none := by
  apply Classical.byContradiction; intro missing
  have all (v : Fin n) : (s v).isSome = true := by
    cases hv : s v with
    | none => exact False.elim (missing ⟨v,hv⟩)
    | some => rfl
  have length (xs : List (Fin n)) : (xs.filterMap s).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (all u)
      simp [ht,ih]
  have total : (events s).length = n := by simpa [events] using length (List.finRange n)
  omega

theorem count_neighbours {n} (s : Schedule n) (g : PartialSends n) (t : Nat) (u : Fin n) :
    ((List.finRange n).filter (emitted s g t u)).length ≤ n-1 := by
  let sent := (List.finRange n).filter (emitted s g t u)
  have distinct : (u::sent).Nodup := List.nodup_cons.mpr
    ⟨by simp [sent,no_self_send], (List.nodup_finRange n).filter _⟩
  have h := distinct.length_le_of_subset (show u::sent ⊆ List.finRange n from fun v _ => List.mem_finRange v)
  change sent.length ≤ n-1
  simp only [List.length_cons,List.length_finRange] at h
  omega

private theorem flat_bound (xs : List α) (out : α → List β) (k : Nat) (bound : ∀ a, (out a).length ≤ k) :
    (xs.flatMap out).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (bound a) ih

theorem messages_bound {n} (s : Schedule n) (g : PartialSends n) (t : Nat) :
    messages s g t ≤ t * (n * (n-1)) := by
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    have slots := flat_bound (List.finRange n) (fun u => (List.finRange n).filter (emitted s g t u))
      (n-1) (count_neighbours s g t)
    simp only [List.length_finRange] at slots
    exact (Nat.succ_mul t _).symm ▸ Nat.add_le_add ih slots

end DistributedAlgorithms.StoppingConsensus

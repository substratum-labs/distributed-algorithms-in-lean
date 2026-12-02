import DistributedAlgorithms.Anonymous
import DistributedAlgorithms.LCR

namespace DistributedAlgorithms.Intro

/-- At any two observation times, announcements identify the same process. -/
def SingleAnnouncer {n : Nat} (observed : Nat → Fin n → Prop) : Prop :=
  ∀ t u i j, observed t i → observed u j → i = j

/-- At least one announcement has occurred by the supplied bound. -/
def AnnouncedBy {n : Nat} (observed : Nat → Fin n → Prop) (bound : Nat) : Prop :=
  ∃ t, t ≤ bound ∧ ∃ i, observed t i

/-- The LCR implementation satisfies both observations for every nonempty identified ring. -/
theorem identified_safety_and_progress {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (distinct : ∀ ⦃i j⦄, uid i = uid j → i = j) :
    SingleAnnouncer (LCR.announces uid) ∧ AnnouncedBy (LCR.announces uid) n := by
  obtain ⟨winner, _, elected, only⟩ := LCR.elects_maximum uid distinct
  constructor
  · intro t u i j hi hj
    exact (only t i hi).2.trans (only u j hj).2.symm
  · exact ⟨n, Nat.le_refl n, winner, elected⟩

/-- Identical deterministic anonymous processes cannot produce exactly one announcement. -/
theorem anonymous_no_unique {n : Nat} [NeZero n] (hn : 2 ≤ n) {S : Type}
    (update : S → S → S → S) (initial : Fin n → S)
    (same : ∀ i j, initial i = initial j) (leader : S → Prop) (t : Nat) :
    ¬ ∃ i, leader (Anonymous.run update initial t i) ∧
      ∀ j, leader (Anonymous.run update initial t j) → j = i := by
  exact Anonymous.no_unique_leader hn update initial same leader t

/-- Equal IDs return from each neighbor immediately, producing two announcements. -/
theorem duplicate_ids_double_announce :
    LCR.announces (n := 2) (fun _ => 7) 1 ⟨0, by decide⟩ ∧
    LCR.announces (n := 2) (fun _ => 7) 1 ⟨1, by decide⟩ := by
  simp [LCR.announces, LCR.outgoing]

/-- A reliable one-node ring returns its ID along the self loop in round one. -/
theorem self_loop_announces : LCR.announces (n := 1) (fun _ => 7) 1 ⟨0, by decide⟩ := by
  simp [LCR.announces, LCR.outgoing]

end DistributedAlgorithms.Intro

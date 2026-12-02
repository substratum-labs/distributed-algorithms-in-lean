import DistributedAlgorithms.MutualExclusion.ExecutiveME.Closed
import DistributedAlgorithms.MutualExclusion.BufferMainME.Quiet

/-! In a grant-free suffix, only finitely many cyclic user port events remain. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME.PortSuffix

open IOA SharedMemory.LocalReplay
open scoped BigOperators

variable {n : Nat} {U : Collection (signature n)}

private def regionRank : Region → Nat
  | .critical => 0
  | .exit => 1
  | .remainder => 2
  | .trying => 3

private def userRank (s : Config U) : Nat :=
  ∑ i : Fin n, regionRank (regionAt U s i)

def weight (a : Label (signature n)) : Nat :=
  match a.2 with
  | .port _ _ => 1
  | _ => 0

private def IsGrant (a : Label (signature n)) : Prop :=
  ∃ i : Fin n, a = ⟨i, .port .output .grant⟩

private theorem actorRank_add {s t : Config U} {i : Fin n} {op}
    (reachable : Reachable (machine n) U s)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (notGrant : ¬ IsGrant ⟨i, op⟩) :
    regionRank (regionAt U t i) = regionRank (regionAt U s i) + weight ⟨i, op⟩ := by
  cases op with
  | port d b =>
    cases d with
    | input =>
      have user := U.sends st.2.1
      change regionAt U s i = b.source ∧ regionAt U t i = b.target at user
      rw [user.1, user.2]
      cases b <;> rfl
    | output =>
      cases b with
      | grant => exact (notGrant ⟨i, rfl⟩).elim
      | done =>
        have user : regionAt U t i = Reply.done.target := U.receives st.2.1
        rw [user, wellFormed reachable st]
        rfl
  | access x a =>
    change regionRank (regionAt U t i) = regionRank (regionAt U s i) + 0
    have user : regionAt U t i = regionAt U s i := congrArg U.region st.2.1
    rw [user, Nat.add_zero]
  | internal a => exact nomatch a
  | user a => exact nomatch a

private theorem userRank_add {s t : Config U} {a}
    (reachable : Reachable (machine n) U s)
    (st : (closed (machine n) U).step s a t)
    (notGrant : ¬ IsGrant a) :
    userRank t = userRank s + weight a := by
  obtain ⟨i, op⟩ := a
  have frame := BufferMainME.sum_eq_of_eq_ne
    (f := fun j => regionRank (regionAt U s j))
    (g := fun j => regionRank (regionAt U t j)) (i := i)
    (fun j ne => congrArg (regionRank ∘ U.region) (st.2.2 j ne))
  have actor := actorRank_add reachable st notGrant
  unfold userRank
  omega

private theorem userRank_bounded (s : Config U) : userRank s ≤ 3 * n := by
  unfold userRank
  have h : ∀ i : Fin n, regionRank (regionAt U s i) ≤ 3 := by
    intro i
    cases (regionAt U s i) <;> decide
  calc
    _ ≤ ∑ _ : Fin n, 3 := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [Nat.mul_comm]

private theorem userRank_step {r : ClosedRun U}
    (execution : r.IsExecution (closed (machine n) U)) {l : Nat}
    (notGrant : ¬ Emits r l .grant) :
    userRank (r.stateAt l) ≤ userRank (r.stateAt (l + 1)) := by
  cases event : r.events.get? l with
  | none => simp [Path.stateAt, event]
  | some e =>
    obtain ⟨a, t⟩ := e
    have nonGrant : ¬ IsGrant a := by
      rintro ⟨i, rfl⟩
      exact notGrant ⟨i, t, event⟩
    have h := userRank_add (execution.reachable_at l) (execution.2 l a t event) nonGrant
    rw [show r.stateAt (l + 1) = t by simp [Path.stateAt, event], h]
    omega

/-- A trace with no later grants has a suffix with no user port events. -/
theorem eventually_port_free {r : ClosedRun U} {k : Nat}
    (execution : r.IsExecution (closed (machine n) U))
    (noGrants : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∃ m ≥ k, ∀ l ≥ m, ∀ (a : Label (signature n)) (t : Config U),
      r.events.get? l = some (a, t) → weight a = 0 := by
  have step : ∀ l ≥ k, userRank (r.stateAt l) ≤ userRank (r.stateAt (l + 1)) :=
    fun l hl => userRank_step execution (noGrants l hl)
  obtain ⟨m, hm, stable⟩ := BufferMainME.exists_stabilization_of_mono_bounded
    (k := k) (B := 3 * n) step (fun l _ => userRank_bounded (r.stateAt l))
  refine ⟨m, hm, ?_⟩
  intro l hl a t event
  have nonGrant : ¬ IsGrant a := by
    rintro ⟨i, rfl⟩
    exact noGrants l (hm.trans hl) ⟨i, t, event⟩
  have h := userRank_add (execution.reachable_at l) (execution.2 l a t event) nonGrant
  have before := stable l hl
  have after := stable (l + 1) (hl.trans (Nat.le_succ l))
  rw [show r.stateAt (l + 1) = t by simp [Path.stateAt, event]] at after
  omega

end DistributedAlgorithms.MutualExclusion.ExecutiveME.PortSuffix

import DistributedAlgorithms.SetAgreementRounds
import Lean

namespace SetAgreementRoundsChecks
open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.StoppingConsensus (emitted)

private def old : Simplex 5 Nat := fun p => #[some 3, some 5, some 7, some 11, none][p.val]!
private def after (p : Fin 5) := p == 2 || p == 3
private def leftView : Simplex 5 Nat := fun u => #[some 3, none, some 7, some 11, none][u.val]!
private def rightView : Simplex 5 Nat := fun u => #[none, some 5, some 7, some 11, none][u.val]!
private def joint : Output 5 Nat := fun p =>
  if p = 2 then some (7, leftView) else if p = 3 then some (11, rightView) else none

-- Noise on stale and self ports must not change either row. Both asymmetric
-- fragments and both survivors' own memories are checked in one execution.
private def fragment : DistributedAlgorithms.StoppingConsensus.PartialSends 5 := fun _ u p =>
  u == 4 || u == p || (u == 0 && p == 2) || (u == 1 && p == 3)

example : Reachable 2 old joint := by
  refine ⟨1, roundSchedule old after, fragment, fun p => (roundSchedule_before ..).symm,
    by decide, ?_⟩
  decide

#guard !emitted (roundSchedule old after) fragment 1 4 2
#guard !emitted (roundSchedule old after) fragment 1 3 3
#guard received old (roundSchedule old after) fragment 1 3 3 == some 11

example : ¬ Reachable 1 old joint := by
  intro run
  have spent := (image_of_reachable run).budget
  exact (by decide : ¬ ((ids old).card - (ids (survivors joint)).card ≤ 1)) spent

-- The purported row mentions the correct sender identity with a different
-- old state. No budget permits that view, even if the other row is correct.
private def wrong : Output 5 Nat := fun p =>
  if p = 2 then some (7, fun u => if u = 0 then some 13 else leftView u) else joint p
example (ℓ : Nat) : ¬ Reachable ℓ old wrong := by
  intro run
  have upper := ((image_of_reachable run).views 2 7 _ rfl).2
  have bad : old 0 = some 13 := upper 0 13 rfl
  contradiction

-- Parents disagree only on identity 0. The common successor with both
-- other processes alive costs one crash in either parent and zero in I.
private def parents (b : Bool) : Simplex 3 Nat := fun p =>
  if p = 0 then some (if b then 3 else 4) else some p.val
private def common := intersection parents false
private def both : Output 3 Nat := fun p => (common p).map fun a => (a, common)

example : common 0 = none ∧ codimension parents false = 1 := by decide

private theorem both_reachable : Reachable 0 common both := by
  refine ⟨1, roundSchedule common (fun _ => true), fun _ _ _ => false,
    fun p => (roundSchedule_before ..).symm, by decide, ?_⟩
  decide

example : ∀ b, Reachable 1 (parents b) both := by
  exact (common_successor_iff parents false 1 both (by decide)).mpr both_reachable

-- With ℓ below the codimension, truncated subtraction alone gives zero.
-- The clean image of I still exists, but cannot be common at parent budget zero.
example : ¬ (∀ b, Reachable 0 (parents b) both) := by
  intro runs
  have spent := (image_of_reachable (runs false)).budget
  exact (by decide : ¬ ((ids (parents false)).card - (ids (survivors both)).card ≤ 0)) spent

-- Forgetting the correction would also allow this single survivor at
-- budget one. Reaching it from either three-vertex parent needs two crashes.
private def single : Output 3 Nat := fun p =>
  if p = 1 then some (1, fun u => if u = 1 then some 1 else none) else none

example : Reachable 1 common single := by
  refine ⟨1, roundSchedule common (fun p => p == 1), fun _ _ _ => false,
    fun p => (roundSchedule_before ..).symm, by decide, ?_⟩
  decide

example : ¬ (∀ b, Reachable 1 (parents b) single) := by
  intro runs
  have run := (common_successor_iff parents false 1 single (by decide)).mp runs
  exact (by decide : ¬ ((ids common).card - (ids (survivors single)).card ≤
    1 - codimension parents false)) (image_of_reachable run).budget

-- A nonbinary instance. Any deterministic solution admits a permanent
-- survivor with no decision at boundary zero on this population.
example {X M : Type} (P : DistributedAlgorithms.GraphStopping.Protocol 4 Nat X M)
    (safe : SetAgreementSafety P 1 2) :
    ∃ e : DistributedAlgorithms.GraphStopping.Execution 4 Nat, ∃ p,
      (∀ q, e.stop q = none) ∧ DistributedAlgorithms.GraphStopping.event completeNetwork P e 0 p = none := by
  obtain ⟨_, e, p, clean, _, undecided⟩ :=
    lower_bound_of_lt P safe (by decide) (by decide) (Fin.valEmbedding : Fin 3 ↪ Nat)
  exact ⟨e, p, clean, undecided 0 (by decide)⟩

-- Without k+1 possible labels, every process can decide its own input at
-- zero. Two labels suffice for this four-process 2-agreement protocol.
private def echo : DistributedAlgorithms.GraphStopping.Protocol 4 (Fin 2) (Fin 2) Unit where
  init _ a := a
  send _ _ _ _ := none
  next _ _ a _ := a
  decide _ _ a := some a

private theorem echo_state (e : DistributedAlgorithms.GraphStopping.Execution 4 (Fin 2))
    (t : Nat) (p : Fin 4) :
    DistributedAlgorithms.GraphStopping.stoppingState completeNetwork echo e t p = e.input p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DistributedAlgorithms.GraphStopping.stoppingState_succ]
    split <;> exact ih

example : SetAgreementSafety echo 1 2 := by
  constructor
  · intro e _ t p b h
    unfold DistributedAlgorithms.GraphStopping.event at h
    split at h
    · exact ⟨p, (echo_state e t p).symm.trans (Option.some.inj h)⟩
    · contradiction
  · intro e _ B _
    exact (Finset.card_le_card (Finset.subset_univ B)).trans_eq (by decide)

example (x : Fin 4 → Fin 2) (p : Fin 4) :
    DistributedAlgorithms.GraphStopping.event completeNetwork echo (faultFree x) 0 p = some (x p) := rfl

end SetAgreementRoundsChecks

/- Audit all theorem bodies owned by the module, including private lemmas. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `DistributedAlgorithms.SetAgreementRounds do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  if count == 0 then throwError "no SetAgreementRounds theorems found"
  IO.println s!"Audited {count} SetAgreementRounds theorem declarations."

#print axioms DistributedAlgorithms.SetAgreementRounds.reachable_iff_image
#print axioms DistributedAlgorithms.SetAgreementRounds.budget_mono
#print axioms DistributedAlgorithms.SetAgreementRounds.extend_predecessor
#print axioms DistributedAlgorithms.SetAgreementRounds.common_successor_iff
#print axioms DistributedAlgorithms.SetAgreementRounds.immediate_eq_input
#print axioms DistributedAlgorithms.SetAgreementRounds.zero_round_lower_bound
#print axioms DistributedAlgorithms.SetAgreementRounds.lower_bound_of_lt

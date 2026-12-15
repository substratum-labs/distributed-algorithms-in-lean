import DistributedAlgorithms.NumericElection

namespace DistributedAlgorithms.NumericElection

open DistributedAlgorithms.Ring

section Tests

/-- Singleton ring (`n = 1`) with UID `3`: phase is round `2`, election at boundary `3`. -/
def singletonCfg : RingConfig 1 where
  uid _ := 3
  uid_pos _ := by omega
  uid_injective i j _ := Fin.ext (by have := i.isLt; have := j.isLt; omega)

example : outSlot singletonCfg 1 0 = none := rfl
example : outSlot singletonCfg 2 0 = some 3 := rfl
example : outSlot singletonCfg 3 0 = none := rfl
example : (state singletonCfg 2 0).elected = false := rfl
example : (state singletonCfg 3 0).elected = true := rfl
example : (state singletonCfg 4 0).elected = true := rfl
example : prefixSends singletonCfg 2 = 0 := rfl
example : prefixSends singletonCfg 3 = 1 := rfl
example : prefixSends singletonCfg 4 = 1 := rfl

/-- Two-process ring (`n = 2`) with UIDs `[2, 1]`. Process `1` wins at boundary `2`,
suppressing process `0` (UID `2`) at its exact phase boundary `2`. -/
def twoUid (i : Fin 2) : Nat :=
  if i.val = 0 then 2 else 1

def twoCfg : RingConfig 2 where
  uid := twoUid
  uid_pos i := by
    unfold twoUid
    by_cases h : i.val = 0 <;> simp [h]
  uid_injective i j h := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    unfold twoUid at h
    by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 0 <;> simp [h1, h2] at h <;> omega

example : outSlot twoCfg 0 0 = none := rfl
example : outSlot twoCfg 0 1 = some 1 := rfl
example : outSlot twoCfg 1 0 = some 1 := rfl
example : outSlot twoCfg 1 1 = none := rfl
example : outSlot twoCfg 2 0 = none := rfl
example : outSlot twoCfg 2 1 = none := rfl
example : (state twoCfg 1 1).elected = false := rfl
example : (state twoCfg 2 0).elected = false := rfl
example : (state twoCfg 2 1).elected = true := rfl
example : (state twoCfg 3 0).elected = false := rfl
example : (state twoCfg 3 1).elected = true := rfl
example : prefixSends twoCfg 1 = 1 := rfl
example : prefixSends twoCfg 2 = 2 := rfl
example : prefixSends twoCfg 4 = 2 := rfl

/-- Sparse-ID non-power-of-two ring (`n = 3`) with UIDs `[11, 2, 29]`:
phase rounds `[3, 6)`, minimum UID `2` at position `1`. -/
def sparseThreeUid (i : Fin 3) : Nat :=
  if i.val = 0 then 11
  else if i.val = 1 then 2
  else 29

private def sparseThreeInv (u : Nat) : Nat :=
  if u = 11 then 0
  else if u = 2 then 1
  else 2

private theorem sparseThreeInv_uid (i : Fin 3) :
    sparseThreeInv (sparseThreeUid i) = i.val := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [sparseThreeUid, sparseThreeInv, h0]
  · by_cases h1 : i.val = 1
    · simp [sparseThreeUid, sparseThreeInv, h1]
    · have h2 : i.val = 2 := by omega
      simp [sparseThreeUid, sparseThreeInv, h2]

def sparseThreeCfg : RingConfig 3 where
  uid := sparseThreeUid
  uid_pos i := by
    unfold sparseThreeUid
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1 <;> simp [h0, h1]
  uid_injective i j h := by
    apply Fin.ext
    rw [← sparseThreeInv_uid i, ← sparseThreeInv_uid j, h]

example : outSlot sparseThreeCfg 2 1 = none := rfl
example : outSlot sparseThreeCfg 3 1 = some 2 := rfl
example : outSlot sparseThreeCfg 4 2 = some 2 := rfl
example : outSlot sparseThreeCfg 5 0 = some 2 := rfl
example : outSlot sparseThreeCfg 6 0 = none := rfl
example : (state sparseThreeCfg 5 1).elected = false := rfl
example : (state sparseThreeCfg 6 0).elected = false := rfl
example : (state sparseThreeCfg 6 1).elected = true := rfl
example : (state sparseThreeCfg 6 2).elected = false := rfl
example : prefixSends sparseThreeCfg 3 = 0 := rfl
example : prefixSends sparseThreeCfg 6 = 3 := rfl

/-- Sparse-ID non-power-of-two ring (`n = 5`) with UIDs `[42, 14, 13, 101, 77]`:
minimum UID `13` at position `2` has phase `[60, 65)`, while its predecessor `1` holds UID `14`
and relays `13` in round `64` immediately before boundary `65`. -/
def sparseFiveUid (i : Fin 5) : Nat :=
  if i.val = 0 then 42
  else if i.val = 1 then 14
  else if i.val = 2 then 13
  else if i.val = 3 then 101
  else 77

private def sparseFiveInv (u : Nat) : Nat :=
  if u = 42 then 0
  else if u = 14 then 1
  else if u = 13 then 2
  else if u = 101 then 3
  else 4

private theorem sparseFiveInv_uid (i : Fin 5) :
    sparseFiveInv (sparseFiveUid i) = i.val := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [sparseFiveUid, sparseFiveInv, h0]
  · by_cases h1 : i.val = 1
    · simp [sparseFiveUid, sparseFiveInv, h1]
    · by_cases h2 : i.val = 2
      · simp [sparseFiveUid, sparseFiveInv, h2]
      · by_cases h3 : i.val = 3
        · simp [sparseFiveUid, sparseFiveInv, h3]
        · have h4 : i.val = 4 := by omega
          simp [sparseFiveUid, sparseFiveInv, h4]

def sparseFiveCfg : RingConfig 5 where
  uid := sparseFiveUid
  uid_pos i := by
    unfold sparseFiveUid
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · by_cases h2 : i.val = 2
        · simp [h2]
        · by_cases h3 : i.val = 3 <;> simp [h0, h1, h2, h3]
  uid_injective i j h := by
    apply Fin.ext
    rw [← sparseFiveInv_uid i, ← sparseFiveInv_uid j, h]

theorem sparseFiveCfg_isMin : IsMinUid sparseFiveCfg 2 := by
  intro j
  change sparseFiveUid 2 ≤ sparseFiveUid j
  have h2 : sparseFiveUid 2 = 13 := rfl
  rw [h2]
  unfold sparseFiveUid
  by_cases h0 : j.val = 0
  · simp [h0]
  · by_cases h1 : j.val = 1
    · simp [h1]
    · by_cases h2' : j.val = 2
      · simp [h2']
      · by_cases h3 : j.val = 3 <;> simp [h0, h1, h2', h3]

theorem sparseFiveCfg_no_send_before :
    ∀ r < 60, ∀ j : Fin 5, outSlot sparseFiveCfg r j = none :=
  fun _ hr j => outSlot_before_start sparseFiveCfg_isMin hr j

theorem sparseFiveCfg_final_relay :
    outSlot sparseFiveCfg 64 1 = some 13 := by
  have h := outSlot_during_phase sparseFiveCfg_isMin (d := 4) (by omega) 1
  have hadv : (1 : Fin 5) = advance (2 : Fin 5) 4 := rfl
  rw [ite_eq_left hadv] at h
  exact h

theorem sparseFiveCfg_next_phase_suppressed :
    outSlot sparseFiveCfg 65 1 = none :=
  outSlot_at_or_after_phaseEnd sparseFiveCfg_isMin (by change 13 * 5 ≤ 65; omega) 1

theorem sparseFiveCfg_elected_iff (t : Nat) (j : Fin 5) :
    (state sparseFiveCfg t j).elected = true ↔ 65 ≤ t ∧ j = 2 :=
  elected_iff sparseFiveCfg_isMin t j

theorem sparseFiveCfg_prefixSends_63 : prefixSends sparseFiveCfg 63 = 3 := by
  rw [prefixSends_eq sparseFiveCfg_isMin 63]
  rfl

theorem sparseFiveCfg_prefixSends_100 : prefixSends sparseFiveCfg 100 = 5 :=
  prefixSends_after_phaseEnd sparseFiveCfg_isMin (by change 13 * 5 ≤ 100; omega)

end Tests

end DistributedAlgorithms.NumericElection


#print axioms DistributedAlgorithms.NumericElection.numeric_election_correct
#print axioms DistributedAlgorithms.NumericElection.outSlot_during_phase
#print axioms DistributedAlgorithms.NumericElection.elected_iff
#print axioms DistributedAlgorithms.NumericElection.prefixSends_eq
#print axioms DistributedAlgorithms.NumericElection.prefixSends_after_phaseEnd

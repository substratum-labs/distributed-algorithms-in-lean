import DistributedAlgorithms.Ring

/-!
# Numeric-ID election on a synchronous ring

All processes start at boundary zero on a reliable clockwise ring of known size `n`.
The round numbered `r` goes from boundary `r` to boundary `r + 1`.
Positive ID `k` gets the `n` rounds beginning at boundary `(k - 1) * n`.
See [MIT 6.852J, lecture 1](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/77a61f8306aa20cbd64a022a08864526_MIT6_852JF09_lec01.pdf).
-/

namespace DistributedAlgorithms.NumericElection

open DistributedAlgorithms.Ring

/-- Local state of a ring process at a synchronous round boundary. -/
structure LocalState where
  /-- Eligible to originate its own UID when its dedicated phase begins. -/
  active : Bool
  /-- Foreign UID queued upon receipt to be relayed clockwise in the next round. -/
  pending : Option Nat
  /-- Persistent flag indicating that the process received its own UID and is elected. -/
  elected : Bool
  deriving DecidableEq, Repr

/-- Simultaneous initial local state of every process at boundary `0`. -/
def initState : LocalState :=
  { active := true, pending := none, elected := false }

/-- Local message-generation handler producing a process's clockwise outgoing slot for round `r`.
Depends only on the known ring size `n`, the process's own UID `myUid`, the common round index `r`,
and its boundary-`r` local state `st`. -/
def localSend (n myUid r : Nat) (st : LocalState) : Option Nat :=
  match st.pending, st.active with
  | some v, _ => some v
  | none, true => if r = (myUid - 1) * n then some myUid else none
  | none, false => none

/-- Local state transition from boundary `r` to boundary `r + 1` given the process's own UID
`myUid`, its boundary-`r` local state `st`, and the incoming message `inMsg` from the
counterclockwise neighbor's outgoing slot in round `r`.

On receiving a foreign UID while active, the process queues it for one clockwise relay in the next
round and becomes irrevocably passive for future originations. On receiving its own UID, it sets
and retains `elected := true`. -/
def localStep (myUid : Nat) (st : LocalState) (inMsg : Option Nat) : LocalState :=
  match inMsg with
  | none =>
      { active := st.active
        pending := none
        elected := st.elected }
  | some v =>
      if v = myUid then
        { active := false
          pending := none
          elected := true }
      else
        match st.active with
        | true =>
            { active := false
              pending := some v
              elected := st.elected }
        | false =>
            { active := false
              pending := none
              elected := st.elected }

theorem localStep_elected_mono (myUid : Nat) (st : LocalState) (inMsg : Option Nat)
    (he : st.elected = true) : (localStep myUid st inMsg).elected = true := by
  cases inMsg with
  | none => exact he
  | some v =>
      by_cases hv : v = myUid
      · simp [localStep, hv]
      · cases ha : st.active <;> simp [localStep, hv, ha, he]

/-- Configuration of a nonempty clockwise ring with distinct positive natural UIDs. -/
structure RingConfig (n : Nat) [NeZero n] where
  /-- Positive natural identifier assigned to each ring position. -/
  uid : Fin n → Nat
  /-- Every identifier is strictly positive. -/
  uid_pos : ∀ i, 0 < uid i
  /-- Identifiers are pairwise distinct. -/
  uid_injective : ∀ i j, uid i = uid j → i = j

/-- Process `m` holds the minimum UID in the ring. -/
def IsMinUid {n : Nat} [NeZero n] (cfg : RingConfig n) (m : Fin n) : Prop :=
  ∀ j : Fin n, cfg.uid m ≤ cfg.uid j

/-- Start boundary `(uid i - 1) * n` of process `i`'s dedicated `n`-round phase. -/
def phaseStart {n : Nat} [NeZero n] (cfg : RingConfig n) (i : Fin n) : Nat :=
  (cfg.uid i - 1) * n

/-- End boundary `uid i * n` immediately after the final round of process `i`'s phase. -/
def phaseEnd {n : Nat} [NeZero n] (cfg : RingConfig n) (i : Fin n) : Nat :=
  cfg.uid i * n

/-- Round-recursive global state at boundary `t` (after `t` completed rounds).
Each process updates from its own boundary-`r` state and the predecessor's actual
clockwise outgoing slot from round `r`. -/
def state {n : Nat} [NeZero n] (cfg : RingConfig n) : Nat → Fin n → LocalState
  | 0, _ => initState
  | r + 1, i =>
      localStep (cfg.uid i) (state cfg r i)
        (localSend n (cfg.uid (prev i)) r (state cfg r (prev i)))

/-- Actual clockwise outgoing slot emitted by process `i` during round `r`. -/
def outSlot {n : Nat} [NeZero n] (cfg : RingConfig n) (r : Nat) (i : Fin n) : Option Nat :=
  localSend n (cfg.uid i) r (state cfg r i)

theorem state_zero {n : Nat} [NeZero n] (cfg : RingConfig n) (i : Fin n) :
    state cfg 0 i = initState :=
  rfl

theorem state_succ {n : Nat} [NeZero n] (cfg : RingConfig n) (r : Nat) (i : Fin n) :
    state cfg (r + 1) i = localStep (cfg.uid i) (state cfg r i) (outSlot cfg r (prev i)) :=
  rfl

private theorem elected_add {n : Nat} [NeZero n] (cfg : RingConfig n) (i : Fin n)
    (t d : Nat) (he : (state cfg t i).elected = true) :
    (state cfg (t + d) i).elected = true := by
  induction d with
  | zero => exact he
  | succ d ih =>
      rw [← Nat.add_assoc, state_succ]
      exact localStep_elected_mono _ _ _ ih

/-- The `elected` flag is persistent across all later round boundaries. -/
theorem elected_mono {n : Nat} [NeZero n] (cfg : RingConfig n) (i : Fin n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (he : (state cfg t₁ i).elected = true) :
    (state cfg t₂ i).elected = true := by
  have h : t₁ + (t₂ - t₁) = t₂ := by omega
  rw [← h]
  exact elected_add cfg i t₁ (t₂ - t₁) he

/-! ### Phase Arithmetic and Minimum-UID Existence -/

theorem phaseEnd_eq_phaseStart_add {n : Nat} [NeZero n] (cfg : RingConfig n) (i : Fin n) :
    phaseEnd cfg i = phaseStart cfg i + n := by
  have hpos : 0 < cfg.uid i := cfg.uid_pos i
  unfold phaseEnd phaseStart
  cases h : cfg.uid i with
  | zero => omega
  | succ k => simp [Nat.succ_mul]

theorem uid_lt_of_ne_min {n : Nat} [NeZero n] {cfg : RingConfig n} {m j : Fin n}
    (hm : IsMinUid cfg m) (hne : j ≠ m) : cfg.uid m < cfg.uid j := by
  have hle : cfg.uid m ≤ cfg.uid j := hm j
  have hne_uid : cfg.uid j ≠ cfg.uid m := fun heq => hne (cfg.uid_injective j m heq)
  omega

theorem phaseStart_le_of_min {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) (j : Fin n) :
    phaseStart cfg m ≤ phaseStart cfg j := by
  have hle : cfg.uid m ≤ cfg.uid j := hm j
  exact Nat.mul_le_mul_right n (by omega)

theorem phaseEnd_le_phaseStart_of_ne_min {n : Nat} [NeZero n] {cfg : RingConfig n}
    {m j : Fin n} (hm : IsMinUid cfg m) (hne : j ≠ m) :
    phaseEnd cfg m ≤ phaseStart cfg j := by
  have hlt : cfg.uid m < cfg.uid j := uid_lt_of_ne_min hm hne
  exact Nat.mul_le_mul_right n (by omega)

private theorem exists_min_lt {n : Nat} (uid : Fin n → Nat) :
    ∀ k, 0 < k → (hk : k ≤ n) →
      ∃ m : Fin n, m.val < k ∧ ∀ j : Fin n, j.val < k → uid m ≤ uid j
  | 0, hpos, _ => by omega
  | 1, _, hk => by
      refine ⟨⟨0, hk⟩, by omega, ?_⟩
      intro j hj
      have hjeq : j = ⟨0, hk⟩ := Fin.ext (by change j.val = 0; omega)
      rw [hjeq]
      exact Nat.le_refl _
  | k + 2, _, hk => by
      obtain ⟨m₀, hm₀lt, hm₀min⟩ := exists_min_lt uid (k + 1) (by omega) (by omega)
      let x : Fin n := ⟨k + 1, hk⟩
      by_cases hle : uid m₀ ≤ uid x
      · refine ⟨m₀, by omega, ?_⟩
        intro j hj
        by_cases hjlt : j.val < k + 1
        · exact hm₀min j hjlt
        · have hjeq : j = x := Fin.ext (by change j.val = k + 1; omega)
          rw [hjeq]
          exact hle
      · refine ⟨x, by change k + 1 < k + 2; omega, ?_⟩
        intro j hj
        by_cases hjlt : j.val < k + 1
        · have h1 := hm₀min j hjlt
          omega
        · have hjeq : j = x := Fin.ext (by change j.val = k + 1; omega)
          rw [hjeq]
          exact Nat.le_refl _

/-- Every nonempty ring configuration has a process holding the minimum UID. -/
theorem exists_min_uid {n : Nat} [NeZero n] (cfg : RingConfig n) :
    ∃ m : Fin n, IsMinUid cfg m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨m, _, hmin⟩ := exists_min_lt cfg.uid n hn (Nat.le_refl n)
  exact ⟨m, fun j => hmin j j.isLt⟩

/-- The minimum-UID process is unique. -/
theorem min_uid_unique {n : Nat} [NeZero n] {cfg : RingConfig n} {m₁ m₂ : Fin n}
    (h₁ : IsMinUid cfg m₁) (h₂ : IsMinUid cfg m₂) : m₁ = m₂ := by
  have hle1 := h₁ m₂
  have hle2 := h₂ m₁
  exact cfg.uid_injective m₁ m₂ (by omega)

/-! ### Ring Navigation Helpers -/

private theorem advance_prev {n : Nat} [NeZero n] (j : Fin n) :
    advance (prev j) 1 = j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [prev, advance_add, show n - 1 + 1 = n by omega, advance_lap]

private theorem prev_eq_iff {n : Nat} [NeZero n] (i j : Fin n) (d : Nat) :
    prev j = advance i d ↔ j = advance i (d + 1) := by
  constructor
  · intro h
    have h1 := congrArg (fun x => advance x 1) h
    rw [advance_prev, advance_add] at h1
    exact h1
  · intro h
    rw [h, prev_forward]

private theorem advance_inj_lt {n : Nat} [NeZero n] (i : Fin n) {a b : Nat}
    (ha : a < n) (hb : b < n) (heq : advance i a = advance i b) : a = b := by
  by_cases hlt : a < b
  · exfalso
    have hstep : advance (advance i a) (b - a) = advance i a := by
      rw [advance_add, show a + (b - a) = b by omega, ← heq]
    exact before_lap_ne (advance i a) (by omega) (by omega) hstep
  · by_cases hgt : b < a
    · exfalso
      have hstep : advance (advance i b) (a - b) = advance i b := by
        rw [advance_add, show b + (a - b) = a by omega, heq]
      exact before_lap_ne (advance i b) (by omega) (by omega) hstep
    · omega

/-! ### Three-Phase State Invariants -/

/-- Process `j` has been visited by `m`'s token at clockwise offset `k ∈ {1, ..., d}`. -/
def Visited {n : Nat} [NeZero n] (m : Fin n) (d : Nat) (j : Fin n) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ d ∧ advance m k = j

/-- Exact global state shape at boundary `phaseStart cfg m + d` for `1 ≤ d < n`. -/
def InPhaseShape {n : Nat} [NeZero n] (cfg : RingConfig n) (m : Fin n) (d : Nat)
    (st : Fin n → LocalState) : Prop :=
  ∀ j : Fin n,
    (st j).elected = false ∧
    (st j).pending = (if j = advance m d then some (cfg.uid m) else none) ∧
    ((st j).active = false ↔ Visited m d j)

/-- Quiet post-election state for process `j` once `m`'s token has completed its lap. -/
def quietState {n : Nat} (m j : Fin n) : LocalState :=
  { active := false
    pending := none
    elected := if j = m then true else false }

/-- Phase 1: Every process stays in `initState` at all boundaries up to `phaseStart cfg m`. -/
theorem state_before_start {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) :
    ∀ {t : Nat}, t ≤ phaseStart cfg m → ∀ j : Fin n, state cfg t j = initState
  | 0, _, _ => rfl
  | t + 1, ht, j => by
      have hst : state cfg t j = initState :=
        state_before_start hm (by omega) j
      have hprevSt : state cfg t (prev j) = initState :=
        state_before_start hm (by omega) (prev j)
      have hle : phaseStart cfg m ≤ phaseStart cfg (prev j) :=
        phaseStart_le_of_min hm (prev j)
      have hne : t ≠ (cfg.uid (prev j) - 1) * n := by
        unfold phaseStart at ht hle
        omega
      rw [state_succ, hst]
      have hout : outSlot cfg t (prev j) = none := by
        unfold outSlot
        rw [hprevSt]
        unfold localSend initState
        exact ite_eq_right hne
      rw [hout]
      rfl

/-- No outgoing slot is occupied in any round strictly before `(uid m - 1) * n`. -/
theorem outSlot_before_start {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {r : Nat} (hr : r < phaseStart cfg m) (j : Fin n) :
    outSlot cfg r j = none := by
  have hst : state cfg r j = initState := state_before_start hm (by omega) j
  have hle : phaseStart cfg m ≤ phaseStart cfg j := phaseStart_le_of_min hm j
  have hne : r ≠ (cfg.uid j - 1) * n := by
    unfold phaseStart at hr hle
    omega
  unfold outSlot
  rw [hst]
  unfold localSend initState
  exact ite_eq_right hne

private theorem outSlot_at_start_eq {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) (j : Fin n) :
    outSlot cfg (phaseStart cfg m) j = if j = m then some (cfg.uid m) else none := by
  have hst : state cfg (phaseStart cfg m) j = initState :=
    state_before_start hm (Nat.le_refl _) j
  unfold outSlot
  rw [hst]
  unfold localSend initState
  by_cases hjm : j = m
  · rw [hjm, ite_eq_left rfl]
    exact ite_eq_left rfl
  · rw [ite_eq_right hjm]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have h1 := phaseEnd_le_phaseStart_of_ne_min hm hjm
    rw [phaseEnd_eq_phaseStart_add] at h1
    have hne : phaseStart cfg m ≠ (cfg.uid j - 1) * n := by
      unfold phaseStart at h1 ⊢
      omega
    exact ite_eq_right hne

private theorem outSlot_of_inPhaseShape {n : Nat} [NeZero n] {cfg : RingConfig n}
    {m : Fin n} (hm : IsMinUid cfg m) {d : Nat} (hd1 : 1 ≤ d) (hdlt : d < n)
    (hshape : InPhaseShape cfg m d (state cfg (phaseStart cfg m + d))) (j : Fin n) :
    outSlot cfg (phaseStart cfg m + d) j =
      if j = advance m d then some (cfg.uid m) else none := by
  have ⟨_, hpend, _⟩ := hshape j
  unfold outSlot localSend
  rw [hpend]
  by_cases hj : j = advance m d
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    have hne : phaseStart cfg m + d ≠ (cfg.uid j - 1) * n := by
      by_cases hjm : j = m
      · rw [hjm]
        unfold phaseStart
        omega
      · have h1 := phaseEnd_le_phaseStart_of_ne_min hm hjm
        rw [phaseEnd_eq_phaseStart_add] at h1
        unfold phaseStart at h1 ⊢
        omega
    cases (state cfg (phaseStart cfg m + d) j).active with
    | false => rfl
    | true => exact ite_eq_right hne

/-- Phase 2: Exact moving-token and visited-inactive state shape at interior phase boundaries
`phaseStart cfg m + d` for `1 ≤ d < n`. -/
theorem state_in_phase {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) :
    ∀ d, 1 ≤ d → d < n → InPhaseShape cfg m d (state cfg (phaseStart cfg m + d))
  | 0, hd1, _ => by omega
  | 1, _, hdlt => by
      intro j
      rw [state_succ, state_before_start hm (Nat.le_refl _) j,
          outSlot_at_start_eq hm (prev j)]
      have hprev : prev j = m ↔ j = advance m 1 := by
        have h := prev_eq_iff m j 0
        rw [advance_zero] at h
        exact h
      by_cases hj : j = advance m 1
      · have hp : prev j = m := hprev.mpr hj
        rw [ite_eq_left hp]
        have hjm : j ≠ m := by
          rw [hj]
          exact before_lap_ne m (by omega) hdlt
        have huid : cfg.uid m ≠ cfg.uid j := fun heq => hjm (cfg.uid_injective j m heq.symm)
        simp only [localStep, initState, ite_eq_right huid]
        refine ⟨True.intro, (ite_eq_left hj).symm, ?_⟩
        constructor
        · intro _
          exact ⟨1, by omega, by omega, hj.symm⟩
        · intro _
          trivial
      · have hp : prev j ≠ m := fun h => hj (hprev.mp h)
        rw [ite_eq_right hp]
        unfold localStep initState
        refine ⟨rfl, (ite_eq_right hj).symm, ?_⟩
        constructor
        · intro h
          cases h
        · intro ⟨k, hk1, hkd, hkadv⟩
          have hk : k = 1 := by omega
          rw [hk] at hkadv
          exact absurd hkadv.symm hj
  | d + 2, _, hdlt => by
      have ih : InPhaseShape cfg m (d + 1) (state cfg (phaseStart cfg m + (d + 1))) :=
        state_in_phase hm (d + 1) (by omega) (by omega)
      intro j
      have hstep : phaseStart cfg m + (d + 2) = (phaseStart cfg m + (d + 1)) + 1 := by omega
      rw [hstep, state_succ,
          outSlot_of_inPhaseShape hm (by omega) (by omega) ih (prev j)]
      have ⟨helec, _, hact⟩ := ih j
      have hprev : prev j = advance m (d + 1) ↔ j = advance m (d + 2) :=
        prev_eq_iff m j (d + 1)
      by_cases hj : j = advance m (d + 2)
      · have hp : prev j = advance m (d + 1) := hprev.mpr hj
        rw [ite_eq_left hp]
        have hjm : j ≠ m := by
          rw [hj]
          exact before_lap_ne m (by omega) hdlt
        have huid : cfg.uid m ≠ cfg.uid j := fun heq => hjm (cfg.uid_injective j m heq.symm)
        have hnotvis : ¬ Visited m (d + 1) j := by
          intro ⟨k, hk1, hkd, hkadv⟩
          have hklt : k < n := by omega
          have heqadv : advance m k = advance m (d + 2) := hkadv.trans hj
          have hk : k = d + 2 := advance_inj_lt m hklt hdlt heqadv
          omega
        have hactive : (state cfg (phaseStart cfg m + (d + 1)) j).active = true := by
          cases ha : (state cfg (phaseStart cfg m + (d + 1)) j).active with
          | true => rfl
          | false => exact absurd (hact.mp ha) hnotvis
        simp only [localStep, ite_eq_right huid, hactive]
        refine ⟨helec, (ite_eq_left hj).symm, ?_⟩
        constructor
        · intro _
          exact ⟨d + 2, by omega, by omega, hj.symm⟩
        · intro _
          trivial
      · have hp : prev j ≠ advance m (d + 1) := fun h => hj (hprev.mp h)
        rw [ite_eq_right hp]
        unfold localStep
        refine ⟨helec, (ite_eq_right hj).symm, ?_⟩
        constructor
        · intro hfalse
          obtain ⟨k, hk1, hkd, hkadv⟩ := hact.mp hfalse
          exact ⟨k, hk1, by omega, hkadv⟩
        · intro ⟨k, hk1, hkd, hkadv⟩
          have hkne : k ≠ d + 2 := by
            intro hkeq
            rw [hkeq] at hkadv
            exact hj hkadv.symm
          exact hact.mpr ⟨k, hk1, by omega, hkadv⟩

/-- During the `n` rounds of `m`'s dedicated phase, the unique occupied clockwise outgoing slot
at round `(uid m - 1) * n + d` (`d < n`) is `advance m d`, carrying `uid m`. -/
theorem outSlot_during_phase {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {d : Nat} (hd : d < n) (j : Fin n) :
    outSlot cfg (phaseStart cfg m + d) j =
      if j = advance m d then some (cfg.uid m) else none := by
  cases d with
  | zero =>
      rw [Nat.add_zero, advance_zero]
      exact outSlot_at_start_eq hm j
  | succ d' =>
      exact outSlot_of_inPhaseShape hm (by omega) hd (state_in_phase hm (d' + 1) (by omega) hd) j

private theorem state_at_phaseEnd {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) (j : Fin n) :
    state cfg (phaseEnd cfg m) j = quietState m j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hstep : phaseEnd cfg m = (phaseStart cfg m + (n - 1)) + 1 := by
    rw [phaseEnd_eq_phaseStart_add]
    omega
  rw [hstep, state_succ, outSlot_during_phase hm (by omega : n - 1 < n) (prev j)]
  have hprev : prev j = advance m (n - 1) ↔ j = m := by
    have h := prev_eq_iff m j (n - 1)
    rw [show n - 1 + 1 = n by omega, advance_lap] at h
    exact h
  by_cases hjm : j = m
  · have hp : prev j = advance m (n - 1) := hprev.mpr hjm
    rw [ite_eq_left hp, hjm]
    simp [localStep, quietState]
  · have hp : prev j ≠ advance m (n - 1) := fun h => hjm (hprev.mp h)
    rw [ite_eq_right hp]
    have hn2 : 2 ≤ n := by
      by_cases hlt : n < 2
      · exfalso
        have hjlt := j.isLt
        have hmlt := m.isLt
        exact hjm (Fin.ext (by omega))
      · omega
    have ⟨helec, _, hact⟩ :=
      state_in_phase hm (n - 1) (by omega) (by omega) j
    obtain ⟨k, hk0, hklt, hkadv⟩ := reaches_before_lap m j hjm
    have hactive : (state cfg (phaseStart cfg m + (n - 1)) j).active = false :=
      hact.mpr ⟨k, by omega, by omega, hkadv⟩
    unfold localStep quietState
    rw [helec, hactive, ite_eq_right hjm]

private theorem state_phaseEnd_add {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) :
    ∀ k (j : Fin n), state cfg (phaseEnd cfg m + k) j = quietState m j
  | 0, j => state_at_phaseEnd hm j
  | k + 1, j => by
      have hstep : phaseEnd cfg m + (k + 1) = (phaseEnd cfg m + k) + 1 := by omega
      rw [hstep, state_succ, state_phaseEnd_add hm k j]
      have hout : outSlot cfg (phaseEnd cfg m + k) (prev j) = none := by
        unfold outSlot
        rw [state_phaseEnd_add hm k (prev j)]
        rfl
      rw [hout]
      rfl

/-- Phase 3: At and after boundary `uid m * n`, every process is permanently quiet with
`active = false`, `pending = none`, and `elected = true` iff `j = m`. -/
theorem state_at_or_after_phaseEnd {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {t : Nat} (ht : phaseEnd cfg m ≤ t) (j : Fin n) :
    state cfg t j = quietState m j := by
  have heq : phaseEnd cfg m + (t - phaseEnd cfg m) = t := by omega
  rw [← heq]
  exact state_phaseEnd_add hm (t - phaseEnd cfg m) j

/-- No outgoing slot is occupied at or after round `uid m * n` (suppressing any
same-boundary next-phase candidate as well as all later phases). -/
theorem outSlot_at_or_after_phaseEnd {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {r : Nat} (hr : phaseEnd cfg m ≤ r) (j : Fin n) :
    outSlot cfg r j = none := by
  unfold outSlot
  rw [state_at_or_after_phaseEnd hm hr j]
  rfl

/-- Exact election characterization at every round boundary `t`: process `j`'s persistent
`elected` flag is `true` iff `uid m * n ≤ t` and `j = m`. -/
theorem elected_iff {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) (t : Nat) (j : Fin n) :
    (state cfg t j).elected = true ↔ cfg.uid m * n ≤ t ∧ j = m := by
  have hEnd : cfg.uid m * n = phaseStart cfg m + n := phaseEnd_eq_phaseStart_add cfg m
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases h1 : t ≤ phaseStart cfg m
  · rw [state_before_start hm h1 j]
    constructor
    · intro h
      cases h
    · intro ⟨hge, _⟩
      omega
  · by_cases h2 : t < phaseEnd cfg m
    · have hd1 : 1 ≤ t - phaseStart cfg m := by omega
      have hdlt : t - phaseStart cfg m < n := by
        unfold phaseEnd at h2
        omega
      have heq : phaseStart cfg m + (t - phaseStart cfg m) = t := by omega
      have ⟨helec, _, _⟩ := state_in_phase hm (t - phaseStart cfg m) hd1 hdlt j
      rw [heq] at helec
      rw [helec]
      constructor
      · intro h
        cases h
      · intro ⟨hge, _⟩
        unfold phaseEnd at h2
        omega
    · have hge : phaseEnd cfg m ≤ t := by omega
      rw [state_at_or_after_phaseEnd hm hge j]
      unfold quietState
      by_cases hjm : j = m
      · rw [ite_eq_left hjm]
        exact ⟨fun _ => ⟨hge, hjm⟩, fun _ => rfl⟩
      · rw [ite_eq_right hjm]
        constructor
        · intro h
          cases h
        · intro ⟨_, heq⟩
          exact absurd heq hjm

/-! ### Exact Occupied-Slot Message Counting -/

/-- Count of ring indices `j : Fin n` with `j.val < k` satisfying boolean predicate `p`. -/
def countLt {n : Nat} (p : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
      countLt p k (Nat.le_of_succ_le hk) +
        match p ⟨k, hk⟩ with
        | true => 1
        | false => 0

/-- Number of ring processes satisfying boolean predicate `p`. -/
def countRing {n : Nat} (p : Fin n → Bool) : Nat :=
  countLt p n (Nat.le_refl n)

/-- Number of occupied actual clockwise outgoing slots in round `r`. -/
def roundSends {n : Nat} [NeZero n] (cfg : RingConfig n) (r : Nat) : Nat :=
  countRing (fun j => (outSlot cfg r j).isSome)

/-- Exact total count of occupied actual clockwise outgoing slots across the finite prefix
of rounds `0, 1, ..., t - 1` (up to boundary `t`). -/
def prefixSends {n : Nat} [NeZero n] (cfg : RingConfig n) : Nat → Nat
  | 0 => 0
  | t + 1 => prefixSends cfg t + roundSends cfg t

private theorem countLt_eq_zero {n : Nat} (p : Fin n → Bool) :
    ∀ k (hk : k ≤ n), (∀ j : Fin n, j.val < k → p j = false) → countLt p k hk = 0
  | 0, _, _ => rfl
  | k + 1, hk, hall => by
      simp only [countLt]
      have h1 : countLt p k (Nat.le_of_succ_le hk) = 0 :=
        countLt_eq_zero p k (Nat.le_of_succ_le hk) (fun j hj => hall j (by omega))
      have h2 : p ⟨k, hk⟩ = false := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [h1, h2]
      rfl

private theorem countLt_eq_one {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    ∀ k (hk : k ≤ n), i.val < k → p i = true →
      (∀ j : Fin n, j.val < k → j ≠ i → p j = false) → countLt p k hk = 1
  | 0, _, hi, _, _ => by omega
  | k + 1, hk, hi, hpi, hother => by
      simp only [countLt]
      by_cases heq : i.val = k
      · have hieq : (⟨k, hk⟩ : Fin n) = i := Fin.ext heq.symm
        have hprev : countLt p k (Nat.le_of_succ_le hk) = 0 :=
          countLt_eq_zero p k (Nat.le_of_succ_le hk) fun j hj =>
            hother j (by omega) (fun hji => by have := congrArg Fin.val hji; omega)
        rw [hprev, hieq, hpi]
        rfl
      · have hlt : i.val < k := by omega
        have hne : (⟨k, hk⟩ : Fin n) ≠ i := fun h => heq (congrArg Fin.val h).symm
        have hprev : countLt p k (Nat.le_of_succ_le hk) = 1 :=
          countLt_eq_one p i k (Nat.le_of_succ_le hk) hlt hpi (fun j hj => hother j (by omega))
        have hlast : p ⟨k, hk⟩ = false := hother ⟨k, hk⟩ (Nat.lt_succ_self k) hne
        rw [hprev, hlast]
        rfl

theorem countRing_eq_zero {n : Nat} (p : Fin n → Bool)
    (hall : ∀ j : Fin n, p j = false) : countRing p = 0 :=
  countLt_eq_zero p n (Nat.le_refl n) (fun j _ => hall j)

theorem countRing_eq_one {n : Nat} (p : Fin n → Bool) (i : Fin n)
    (hi : p i = true) (hother : ∀ j : Fin n, j ≠ i → p j = false) : countRing p = 1 :=
  countLt_eq_one p i n (Nat.le_refl n) i.isLt hi (fun j _ hne => hother j hne)

theorem roundSends_before_start {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {r : Nat} (hr : r < phaseStart cfg m) :
    roundSends cfg r = 0 := by
  apply countRing_eq_zero
  intro j
  rw [outSlot_before_start hm hr j]
  rfl

theorem roundSends_during_phase {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {d : Nat} (hd : d < n) :
    roundSends cfg (phaseStart cfg m + d) = 1 := by
  apply countRing_eq_one _ (advance m d)
  · rw [outSlot_during_phase hm hd (advance m d), ite_eq_left rfl]
    rfl
  · intro j hne
    rw [outSlot_during_phase hm hd j, ite_eq_right hne]
    rfl

theorem roundSends_at_or_after_phaseEnd {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {r : Nat} (hr : phaseEnd cfg m ≤ r) :
    roundSends cfg r = 0 := by
  apply countRing_eq_zero
  intro j
  rw [outSlot_at_or_after_phaseEnd hm hr j]
  rfl

private theorem nat_min_eq_left {a b : Nat} (h : a ≤ b) : min a b = a := by
  change (if a ≤ b then a else b) = a
  exact ite_eq_left h

private theorem nat_min_eq_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  change (if a ≤ b then a else b) = b
  by_cases hle : a ≤ b
  · rw [ite_eq_left hle]
    omega
  · exact ite_eq_right hle

/-- Exact occupied outgoing-slot count across any finite prefix of `t` rounds. -/
theorem prefixSends_eq {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) (t : Nat) :
    prefixSends cfg t = min n (t - phaseStart cfg m) := by
  have hEnd : phaseEnd cfg m = phaseStart cfg m + n := phaseEnd_eq_phaseStart_add cfg m
  induction t with
  | zero =>
      have h0 : 0 - phaseStart cfg m = 0 := by omega
      rw [prefixSends, h0, nat_min_eq_right (by omega)]
  | succ t ih =>
      rw [prefixSends, ih]
      by_cases h1 : t < phaseStart cfg m
      · rw [roundSends_before_start hm h1]
        have ha : t - phaseStart cfg m = 0 := by omega
        have hb : t + 1 - phaseStart cfg m = 0 := by omega
        rw [ha, hb, nat_min_eq_right (by omega)]
      · by_cases h2 : t < phaseEnd cfg m
        · have hd : t - phaseStart cfg m < n := by omega
          have heq : phaseStart cfg m + (t - phaseStart cfg m) = t := by omega
          have hr : roundSends cfg t = 1 := by
            rw [← heq]
            exact roundSends_during_phase hm hd
          rw [hr, nat_min_eq_right (by omega), nat_min_eq_right (by omega)]
          omega
        · have hge : phaseEnd cfg m ≤ t := by omega
          rw [roundSends_at_or_after_phaseEnd hm hge,
              nat_min_eq_left (by omega), nat_min_eq_left (by omega)]
          rfl

/-- Once boundary `uid m * n` is reached, the exact total number of sends is `n`. -/
theorem prefixSends_after_phaseEnd {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {t : Nat} (ht : cfg.uid m * n ≤ t) :
    prefixSends cfg t = n := by
  rw [prefixSends_eq hm t]
  have hEnd : cfg.uid m * n = phaseStart cfg m + n := phaseEnd_eq_phaseStart_add cfg m
  exact nat_min_eq_left (by omega)

/-- Combined main theorem: some minimum-UID process `m` exists, no sends occur before
`(uid m - 1) * n` or at/after `uid m * n`, during those `n` rounds a unique advancing
clockwise outgoing slot holds `uid m`, the persistent `elected` flag holds iff
`uid m * n ≤ t ∧ j = m`, and the exact prefix and post-phase send counts equal
`min n (t - (uid m - 1) * n)` and `n` respectively. -/
theorem numeric_election_correct {n : Nat} [NeZero n] (cfg : RingConfig n) :
    ∃ m : Fin n,
      IsMinUid cfg m ∧
      (∀ r < (cfg.uid m - 1) * n, ∀ j : Fin n, outSlot cfg r j = none) ∧
      (∀ d < n, ∀ j : Fin n,
        outSlot cfg ((cfg.uid m - 1) * n + d) j =
          if j = advance m d then some (cfg.uid m) else none) ∧
      (∀ r, cfg.uid m * n ≤ r → ∀ j : Fin n, outSlot cfg r j = none) ∧
      (∀ t : Nat, ∀ j : Fin n,
        (state cfg t j).elected = true ↔ cfg.uid m * n ≤ t ∧ j = m) ∧
      (∀ t : Nat, prefixSends cfg t = min n (t - (cfg.uid m - 1) * n)) ∧
      (∀ t : Nat, cfg.uid m * n ≤ t → prefixSends cfg t = n) := by
  obtain ⟨m, hm⟩ := exists_min_uid cfg
  exact ⟨m, hm,
    fun _ hr j => outSlot_before_start hm hr j,
    fun _ hd j => outSlot_during_phase hm hd j,
    fun _ hr j => outSlot_at_or_after_phaseEnd hm hr j,
    fun t j => elected_iff hm t j,
    fun t => prefixSends_eq hm t,
    fun _ ht => prefixSends_after_phaseEnd hm ht⟩

end DistributedAlgorithms.NumericElection

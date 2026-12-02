import DistributedAlgorithms.MutualExclusion.BakerySafe

namespace DistributedAlgorithms.MutualExclusion.Bakery.Safe

variable {n : Nat}

/-! ### Indexed Stuttering Paths, Enabledness, and Weak Process-Step Fairness -/

/-- Indexed execution path with optional stutter steps (`none`), representing
both infinite executions and finite maximal executions. -/
structure Path (n : Nat) where
  state : Nat → State n
  act : Nat → Option (Action n)
  init : state 0 = initState n
  valid : ∀ k, match act k with
    | some a => Step (state k) a (state (k + 1))
    | none => state (k + 1) = state k

theorem Path.reachable (p : Path n) (k : Nat) : Reachable (p.state k) := by
  induction k with
  | zero => rw [p.init]; exact Reachable.init
  | succ k ih =>
    have hv := p.valid k
    cases hact : p.act k with
    | none =>
      rw [hact] at hv
      simpa [hv] using ih
    | some a =>
      rw [hact] at hv
      exact Reachable.step ih hv

theorem Path.inv (p : Path n) (k : Nat) : Inv (p.state k) :=
  reachable_inv (p.reachable k)

def Enabled (s : State n) (i : Fin n) : Prop :=
  ∃ a s', a.actor = i ∧ a.isProcessOp = true ∧ Step s a s'

theorem enabled_of_region {s : State n} (hreach : Reachable s) {i : Fin n}
    (hreg : s.region i = .trying ∨ s.region i = .exit) : Enabled s i := by
  have inv := reachable_inv hreach
  cases hp : s.pending i with
  | write a hw =>
    exact ⟨.endWrite i _ a hw, _, rfl, rfl, Step.endWrite s i _ a hw hp⟩
  | read a hr ov =>
    exact ⟨.endRead i _ a hr (s.reg _), _, rfl, rfl,
      Step.endRead s i _ a hr ov (s.reg _) hp (fun _ => rfl)⟩
  | idle =>
    have hsync := inv.regionSync i
    have hcur := inv.cursorValid i
    cases hpc : s.pc i with
    | rem =>
      rw [hsync, hpc] at hreg
      rcases hreg with h | h <;> cases h
    | setChoosing =>
      exact ⟨.beginWrite i (.choosing i) .writeChoosingTrue rfl, _, rfl, rfl,
        Step.beginWrite s i (.choosing i) .writeChoosingTrue rfl hp hpc⟩
    | scanNum k acc =>
      rw [hpc] at hcur
      exact ⟨.beginRead i (.number k) (.readScanNum k hcur) rfl, _, rfl, rfl,
        Step.beginRead s i (.number k) (.readScanNum k hcur) rfl hp ⟨acc, hpc⟩⟩
    | writeNum acc =>
      exact ⟨.beginWrite i (.number i) .writeNumber rfl, _, rfl, rfl,
        Step.beginWrite s i (.number i) .writeNumber rfl hp ⟨acc, hpc⟩⟩
    | clearChoosing t =>
      exact ⟨.beginWrite i (.choosing i) .writeChoosingFalse rfl, _, rfl, rfl,
        Step.beginWrite s i (.choosing i) .writeChoosingFalse rfl hp ⟨t, hpc⟩⟩
    | waitChoosing k t =>
      rw [hpc] at hcur
      exact ⟨.beginRead i (.choosing k) (.readWaitChoosing k hcur) rfl, _, rfl, rfl,
        Step.beginRead s i (.choosing k) (.readWaitChoosing k hcur) rfl hp ⟨t, hpc⟩⟩
    | waitNum k t =>
      rw [hpc] at hcur
      exact ⟨.beginRead i (.number k) (.readWaitNum k hcur) rfl, _, rfl, rfl,
        Step.beginRead s i (.number k) (.readWaitNum k hcur) rfl hp ⟨t, hpc⟩⟩
    | grant t =>
      exact ⟨.grant i, _, rfl, rfl, Step.grant s i t hp hpc⟩
    | critical t =>
      rw [hsync, hpc] at hreg
      rcases hreg with h | h <;> cases h
    | reset t =>
      exact ⟨.beginWrite i (.number i) .resetNumber rfl, _, rfl, rfl,
        Step.beginWrite s i (.number i) .resetNumber rfl hp ⟨t, hpc⟩⟩
    | done =>
      exact ⟨.done i, _, rfl, rfl, Step.done s i hp hpc⟩

/-- Weak process-step fairness: if process `i` is continuously enabled from some
point onward, it eventually executes an algorithm-controlled step. -/
def ProcessFair (p : Path n) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (p.state l) i) →
    ∃ l ≥ k, ∃ a, p.act l = some a ∧ a.actor = i ∧ a.isProcessOp = true

/-- Critical-region fairness from index `k₀`: every critical visit at or after `k₀`
is eventually released by its user. -/
def CritFairFrom (p : Path n) (k₀ : Nat) : Prop :=
  ∀ i k, k₀ ≤ k → (p.state k).region i = .critical →
    ∃ l ≥ k, (p.state l).region i ≠ .critical

/-- Every critical user eventually releases. -/
def CritFair (p : Path n) : Prop := CritFairFrom p 0

theorem fair_rank {p : Path n} (fair : ProcessFair p) (i : Fin n) (w : State n → Nat)
    (desc : Tail (fun k => w (p.state (k + 1)) ≤ w (p.state k)))
    (enabled : Tail (fun k => w (p.state k) ≠ 0 → Enabled (p.state k) i))
    (drop : Tail (fun k => ∀ a, p.act k = some a → a.actor = i → a.isProcessOp = true →
      w (p.state k) ≠ 0 → w (p.state (k + 1)) < w (p.state k))) :
    Tail (fun k => w (p.state k) = 0) := by
  obtain ⟨v, stable⟩ := rank_constant (fun k => w (p.state k)) desc
  by_cases zero : v = 0
  · simpa [zero] using stable
  obtain ⟨b, hb⟩ := (stable.and enabled).and drop
  obtain ⟨k, bk, a, he, hact, hop⟩ := fair i b (fun l bl =>
    (hb l bl).1.2 (by rw [(hb l bl).1.1]; exact zero))
  have hlt := (hb k bk).2 a he hact hop (by rw [(hb k bk).1.1]; exact zero)
  rw [(hb k bk).1.1, (hb (k + 1) (by omega)).1.1] at hlt
  omega

private theorem exists_transition {P : Nat → Prop} {k₀ l : Nat} (hkle : k₀ ≤ l)
    (h0 : P k₀) (hl : ¬ P l) :
    ∃ m, k₀ ≤ m ∧ m < l ∧ P m ∧ ¬ P (m + 1) := by
  induction l with
  | zero =>
    have : k₀ = 0 := by omega
    subst this
    exact (hl h0).elim
  | succ l ih =>
    by_cases hkl : k₀ ≤ l
    · by_cases hPl : P l
      · exact ⟨l, hkl, by omega, hPl, hl⟩
      · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ih hkl hPl
        exact ⟨m, hm1, by omega, hm3, hm4⟩
    · have : k₀ = l + 1 := by omega
      subst this
      exact (hl h0).elim

/-- Two-phase rank lifting a PC-level rank `r` across begin/end operation pairs. -/
private def pairRank (r : PC n → Nat) (s : State n) (i : Fin n) : Nat :=
  if r (s.pc i) = 0 then 0
  else if (s.pending i).isIdle then 2 * r (s.pc i)
  else 2 * r (s.pc i) - 1

private theorem pairRank_eq_zero_iff (r : PC n → Nat) (s : State n) (i : Fin n) :
    pairRank r s i = 0 ↔ r (s.pc i) = 0 := by
  unfold pairRank
  by_cases hr : r (s.pc i) = 0
  · simp [hr]
  · cases (s.pending i).isIdle <;> simp [hr]; omega

private theorem pairRank_other {r : PC n → Nat} {s s' : State n} {a : Action n} {i : Fin n}
    (hst : Step s a s') (hne : a.actor ≠ i) :
    pairRank r s' i = pairRank r s i := by
  have ⟨hpc, _, hidle, _, _⟩ := hst.other_unchanged hne
  simp [pairRank, hpc, hidle]

/-! ### Individual Exit Progress -/

private def exitPC : PC n → Nat
  | .reset _ => 2
  | .done => 1
  | _ => 0

private theorem exitPC_pos_iff (p : PC n) : exitPC p ≠ 0 ↔ p.region = .exit := by
  cases p <;> simp [exitPC, PC.region]

theorem individual_exit_progress {p : Path n} (fair : ProcessFair p) {i : Fin n} {k₀ : Nat}
    (hex : (p.state k₀).region i = .exit) :
    ∃ l ≥ k₀, p.act l = some (.done i) ∧ (p.state (l + 1)).region i = .remainder := by
  have hleaves : ∃ l ≥ k₀, (p.state l).region i ≠ .exit := by
    by_contra hstay
    have hall : ∀ k ≥ k₀, (p.state k).region i = .exit := fun k hk => by
      by_contra hne
      exact hstay ⟨k, hk, hne⟩
    have hzero : Tail (fun k => pairRank exitPC (p.state k) i = 0) := by
      apply fair_rank fair i (fun s => pairRank exitPC s i)
      · refine ⟨k₀, fun k hk => ?_⟩
        dsimp only
        have hv := p.valid k
        cases hact : p.act k with
        | none =>
          rw [hact] at hv; rw [hv]
        | some a =>
          rw [hact] at hv
          by_cases hactor : a.actor = i
          · have hreg : (p.state k).region i = .exit := hall k hk
            have hsync := (p.inv k).regionSync i
            rw [hreg] at hsync
            generalize hnext : p.state (k + 1) = sNext at *
            cases hv with
            | tryReq j _ hpc =>
              dsimp [Action.actor] at hactor; subst hactor
              rw [hpc] at hsync; cases hsync
            | grant j t _ hpc =>
              dsimp [Action.actor] at hactor; subst hactor
              rw [hpc] at hsync; cases hsync
            | exitReq j t _ hpc =>
              dsimp [Action.actor] at hactor; subst hactor
              rw [hpc] at hsync; cases hsync
            | done j hpend hpc =>
              dsimp [Action.actor] at hactor; subst hactor
              simp [pairRank, exitPC, hpc, hpend, Pending.isIdle]
            | beginWrite j x b hw hpend hready =>
              dsimp [Action.actor] at hactor; subst hactor
              cases b with
              | resetNumber =>
                rcases hready with ⟨t, hpc⟩
                simp [pairRank, exitPC, hpc, hpend, Pending.isIdle]
              | writeChoosingTrue => rw [hready] at hsync; cases hsync
              | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              | _ => simp [Access.writes] at hw
            | endWrite j x b hw hpend =>
              dsimp [Action.actor] at hactor; subst hactor
              have hready := (p.inv k).pendingValid j
              rw [hpend] at hready
              cases b with
              | resetNumber =>
                rcases hready with ⟨t, hpc⟩
                simp [pairRank, exitPC, hpc, hpend, Access.result, Pending.isIdle]
              | writeChoosingTrue => rw [hready] at hsync; cases hsync
              | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              | _ => simp [Access.writes] at hw
            | beginRead j x b hr _ hready =>
              dsimp [Action.actor] at hactor; subst hactor
              cases b <;> simp [Access.writes, Access.ready] at hr hready
              · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
            | endRead j x b hr ov v hpend _ =>
              dsimp [Action.actor] at hactor; subst hactor
              have hready := (p.inv k).pendingValid j
              rw [hpend] at hready
              cases b <;> simp [Access.writes, PendingValid, Access.ready] at hr hready
              · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
              · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          · rw [pairRank_other hv hactor]
      · exact ⟨k₀, fun k hk _ => enabled_of_region (p.reachable k) (.inr (hall k hk))⟩
      · refine ⟨k₀, fun k hk a hact hactor hop hne => ?_⟩
        have hv := p.valid k
        rw [hact] at hv
        have hreg : (p.state k).region i = .exit := hall k hk
        have hsync := (p.inv k).regionSync i
        rw [hreg] at hsync
        generalize hnext : p.state (k + 1) = sNext at *
        cases hv with
        | tryReq _ _ _ | exitReq _ _ _ _ => simp [Action.isProcessOp] at hop
        | grant j t _ hpc =>
          dsimp [Action.actor] at hactor; subst hactor
          rw [hpc] at hsync; cases hsync
        | done j hpend hpc =>
          dsimp [Action.actor] at hactor; subst hactor
          simp [pairRank, exitPC, hpc, hpend, Pending.isIdle]
        | beginWrite j x b hw hpend hready =>
          dsimp [Action.actor] at hactor; subst hactor
          cases b with
          | resetNumber =>
            rcases hready with ⟨t, hpc⟩
            simp [pairRank, exitPC, hpc, hpend, Pending.isIdle]
          | writeChoosingTrue => rw [hready] at hsync; cases hsync
          | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          | _ => simp [Access.writes] at hw
        | endWrite j x b hw hpend =>
          dsimp [Action.actor] at hactor; subst hactor
          have hready := (p.inv k).pendingValid j
          rw [hpend] at hready
          cases b with
          | resetNumber =>
            rcases hready with ⟨t, hpc⟩
            simp [pairRank, exitPC, hpc, hpend, Access.result, Pending.isIdle]
          | writeChoosingTrue => rw [hready] at hsync; cases hsync
          | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          | _ => simp [Access.writes] at hw
        | beginRead j x b hr _ hready =>
          dsimp [Action.actor] at hactor; subst hactor
          cases b <;> simp [Access.writes, Access.ready] at hr hready
          · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
        | endRead j x b hr ov v hpend _ =>
          dsimp [Action.actor] at hactor; subst hactor
          have hready := (p.inv k).pendingValid j
          rw [hpend] at hready
          cases b <;> simp [Access.writes, PendingValid, Access.ready] at hr hready
          · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
          · rcases hready with ⟨_, hpc⟩; rw [hpc] at hsync; cases hsync
    obtain ⟨b, hb⟩ := hzero
    let l := max k₀ b
    have hz : exitPC ((p.state l).pc i) = 0 :=
      (pairRank_eq_zero_iff exitPC (p.state l) i).mp (hb l (Nat.le_max_right k₀ b))
    have hreg : ((p.state l).pc i).region = .exit := by
      rw [← (p.inv l).regionSync i]
      exact hall l (Nat.le_max_left k₀ b)
    exact (exitPC_pos_iff _).mpr hreg hz
  obtain ⟨l, hkl, hne⟩ := hleaves
  obtain ⟨m, hkm, _, hm_ex, hm_next⟩ :=
    exists_transition (P := fun k => (p.state k).region i = .exit) hkl hex hne
  have hv := p.valid m
  cases hact : p.act m with
  | none =>
    rw [hact] at hv
    exact False.elim (hm_next (by rw [hv]; exact hm_ex))
  | some a =>
    rw [hact] at hv
    have hcyc := reachable_cyclic (p.reachable m) hv i
    cases a with
    | done j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i
      · subst hji
        simp at hcyc
        exact ⟨m, hkm, hact, hcyc.2⟩
      · simp [hji] at hcyc
        exact False.elim (hm_next (by rw [hcyc]; exact hm_ex))
    | tryReq j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i
      · subst hji; simp [hm_ex] at hcyc
      · simp [hji] at hcyc; exact False.elim (hm_next (by rw [hcyc]; exact hm_ex))
    | grant j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i
      · subst hji; simp [hm_ex] at hcyc
      · simp [hji] at hcyc; exact False.elim (hm_next (by rw [hcyc]; exact hm_ex))
    | exitReq j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i
      · subst hji; simp [hm_ex] at hcyc
      · simp [hji] at hcyc; exact False.elim (hm_next (by rw [hcyc]; exact hm_ex))
    | beginWrite _ _ _ _ | endWrite _ _ _ _ | beginRead _ _ _ _ | endRead _ _ _ _ _ =>
      dsimp [Cyclic] at hcyc
      exact False.elim (hm_next (by rw [hcyc]; exact hm_ex))

/-! ### Doorway Completion -/

private def doorwayPC : PC n → Nat
  | .setChoosing => n + 3
  | .scanNum k _ => n - k.val + 2
  | .writeNum _ => 2
  | .clearChoosing _ => 1
  | _ => 0

private theorem doorwayPC_pos_region {p : PC n} (h : doorwayPC p ≠ 0) : p.region = .trying := by
  cases p <;> simp [doorwayPC, PC.region] at h ⊢

private theorem doorwayPC_beginScan_lt (i : Fin n) : doorwayPC (beginScan i) < n + 3 := by
  unfold beginScan
  cases h : firstPeer i with
  | none => simp [doorwayPC]
  | some k => simp [doorwayPC]

private theorem doorwayPC_nextScan_lt (i k : Fin n) (acc : Nat) :
    doorwayPC (nextScan i k acc) < n - k.val + 2 := by
  have hklt : k.val < n := k.isLt
  unfold nextScan
  cases h : nextPeer i k with
  | none => simp [doorwayPC]
  | some k' =>
    have hgt := nextPeer_some_gt h
    have hk'lt : k'.val < n := k'.isLt
    simp [doorwayPC]
    omega

private theorem doorwayPC_beginWait (i : Fin n) (t : Nat) : doorwayPC (beginWait i t) = 0 := by
  unfold beginWait; cases firstPeer i <;> rfl

private theorem postDoorwayTrying_beginWait (i : Fin n) (t : Nat) :
    (beginWait i t).postDoorwayTrying := by
  unfold beginWait; cases firstPeer i <;> trivial

private theorem doorway_completes {p : Path n} (fair : ProcessFair p) {i : Fin n} {k₀ : Nat}
    (htry : (p.state k₀).region i = .trying) :
    ∃ l ≥ k₀, ((p.state l).pc i).postDoorwayTrying := by
  by_cases hpd : ((p.state k₀).pc i).postDoorwayTrying
  · exact ⟨k₀, le_rfl, hpd⟩
  have hdoor0 : doorwayPC ((p.state k₀).pc i) ≠ 0 := by
    have hsync := (p.inv k₀).regionSync i
    rw [htry] at hsync
    cases hpc : (p.state k₀).pc i <;> rw [hpc] at hsync hpd <;>
      simp [PC.region, PC.postDoorwayTrying, doorwayPC] at *
  have hleaves : ∃ l ≥ k₀, doorwayPC ((p.state l).pc i) = 0 := by
    by_contra hstay
    have hall : ∀ k ≥ k₀, doorwayPC ((p.state k).pc i) ≠ 0 := fun k hk h0 =>
      hstay ⟨k, hk, h0⟩
    have hzero : Tail (fun k => pairRank doorwayPC (p.state k) i = 0) := by
      apply fair_rank fair i (fun s => pairRank doorwayPC s i)
      · refine ⟨k₀, fun k hk => ?_⟩
        dsimp only
        have hv := p.valid k
        cases hact : p.act k with
        | none => rw [hact] at hv; rw [hv]
        | some a =>
          rw [hact] at hv
          by_cases hactor : a.actor = i
          · have hpos := hall k hk
            generalize hnext : p.state (k + 1) = sNext at *
            cases hv with
            | tryReq j _ hpc =>
              dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hpos; exact (hpos rfl).elim
            | grant j _ _ hpc =>
              dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hpos; exact (hpos rfl).elim
            | exitReq j _ _ hpc =>
              dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hpos; exact (hpos rfl).elim
            | done j _ hpc =>
              dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hpos; exact (hpos rfl).elim
            | beginWrite j x b hw hpend hready =>
              dsimp [Action.actor] at hactor; subst hactor
              simp [pairRank, hpos, hpend, Pending.isIdle]
            | beginRead j x b hr hpend hready =>
              dsimp [Action.actor] at hactor; subst hactor
              simp [pairRank, hpos, hpend, Pending.isIdle]
            | endWrite j x b hw hpend =>
              dsimp [Action.actor] at hactor; subst hactor
              have hready := (p.inv k).pendingValid j
              rw [hpend] at hready
              cases b with
              | writeChoosingTrue =>
                have hlt := doorwayPC_beginScan_lt j
                have hpc : (p.state k).pc j = .setChoosing := hready
                have hold : doorwayPC (.setChoosing : PC n) = n + 3 := rfl
                simp only [pairRank, hpc, hpend, Access.result, updateFn_same, updatePending_same,
                  Pending.isIdle, Bool.false_eq_true, ite_true, ite_false, hold]
                split <;> split <;> omega
              | writeNumber =>
                rcases hready with ⟨acc, hpc⟩
                simp [pairRank, hpc, hpend, Access.result, doorwayPC, Pending.isIdle]
              | writeChoosingFalse =>
                rcases hready with ⟨t, hpc⟩
                have hold : doorwayPC (PC.clearChoosing t : PC n) = 1 := rfl
                simp only [pairRank, hpc, hpend, Access.result, updateFn_same, updatePending_same,
                  Pending.isIdle, doorwayPC_beginWait, hold, ite_true]
                decide
              | resetNumber =>
                rcases hready with ⟨t, hpc⟩; rw [hpc] at hpos; exact (hpos rfl).elim
              | _ => simp [Access.writes] at hw
            | endRead j x b hr ov v hpend _ =>
              dsimp [Action.actor] at hactor; subst hactor
              have hready := (p.inv k).pendingValid j
              rw [hpend] at hready
              cases b with
              | readScanNum m ne =>
                rcases hready with ⟨acc, hpc⟩
                have hlt := doorwayPC_nextScan_lt j m (max acc v)
                have hold : doorwayPC (PC.scanNum m acc) = n - m.val + 2 := rfl
                simp only [pairRank, hpc, hpend, Access.result, updateFn_same, updatePending_same,
                  Pending.isIdle, Bool.false_eq_true, ite_true, ite_false, hold]
                split <;> split <;> omega
              | readWaitChoosing _ _ =>
                rcases hready with ⟨_, hpc⟩; rw [hpc] at hpos; exact (hpos rfl).elim
              | readWaitNum _ _ =>
                rcases hready with ⟨_, hpc⟩; rw [hpc] at hpos; exact (hpos rfl).elim
              | _ => simp [Access.writes] at hr
          · rw [pairRank_other hv hactor]
      · refine ⟨k₀, fun k hk _ => ?_⟩
        have hreg : (p.state k).region i = .trying := by
          rw [(p.inv k).regionSync i]
          exact doorwayPC_pos_region (hall k hk)
        exact enabled_of_region (p.reachable k) (.inl hreg)
      · refine ⟨k₀, fun k hk a hact hactor hop _ => ?_⟩
        have hv := p.valid k
        rw [hact] at hv
        have hpos := hall k hk
        generalize hnext : p.state (k + 1) = sNext at *
        cases hv with
        | tryReq _ _ _ | exitReq _ _ _ _ => simp [Action.isProcessOp] at hop
        | grant j _ _ hpc =>
          dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hpos; exact (hpos rfl).elim
        | done j _ hpc =>
          dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hpos; exact (hpos rfl).elim
        | beginWrite j x b hw hpend hready =>
          dsimp [Action.actor] at hactor; subst hactor
          unfold pairRank
          simp [hpos, hpend, Pending.isIdle]
          omega
        | beginRead j x b hr hpend hready =>
          dsimp [Action.actor] at hactor; subst hactor
          unfold pairRank
          simp [hpos, hpend, Pending.isIdle]
          omega
        | endWrite j x b hw hpend =>
          dsimp [Action.actor] at hactor; subst hactor
          have hready := (p.inv k).pendingValid j
          rw [hpend] at hready
          cases b with
          | writeChoosingTrue =>
            have hlt := doorwayPC_beginScan_lt j
            have hpc : (p.state k).pc j = .setChoosing := hready
            have hold : doorwayPC (.setChoosing : PC n) = n + 3 := rfl
            simp only [pairRank, hpc, hpend, Access.result, updateFn_same, updatePending_same,
              Pending.isIdle, Bool.false_eq_true, ite_true, ite_false, hold]
            split <;> split <;> omega
          | writeNumber =>
            rcases hready with ⟨acc, hpc⟩
            simp [pairRank, hpc, hpend, Access.result, doorwayPC, Pending.isIdle]
          | writeChoosingFalse =>
            rcases hready with ⟨t, hpc⟩
            have hold : doorwayPC (PC.clearChoosing t : PC n) = 1 := rfl
            simp only [pairRank, hpc, hpend, Access.result, updateFn_same, updatePending_same,
              Pending.isIdle, doorwayPC_beginWait, hold, ite_true]
            decide
          | resetNumber =>
            rcases hready with ⟨t, hpc⟩; rw [hpc] at hpos; exact (hpos rfl).elim
          | _ => simp [Access.writes] at hw
        | endRead j x b hr ov v hpend _ =>
          dsimp [Action.actor] at hactor; subst hactor
          have hready := (p.inv k).pendingValid j
          rw [hpend] at hready
          cases b with
          | readScanNum m ne =>
            rcases hready with ⟨acc, hpc⟩
            have hlt := doorwayPC_nextScan_lt j m (max acc v)
            have hold : doorwayPC (PC.scanNum m acc) = n - m.val + 2 := rfl
            simp only [pairRank, hpc, hpend, Access.result, updateFn_same, updatePending_same,
              Pending.isIdle, Bool.false_eq_true, ite_true, ite_false, hold]
            split <;> split <;> omega
          | readWaitChoosing _ _ =>
            rcases hready with ⟨_, hpc⟩; rw [hpc] at hpos; exact (hpos rfl).elim
          | readWaitNum _ _ =>
            rcases hready with ⟨_, hpc⟩; rw [hpc] at hpos; exact (hpos rfl).elim
          | _ => simp [Access.writes] at hr
    obtain ⟨b, hb⟩ := hzero
    let l := max k₀ b
    have hz := (pairRank_eq_zero_iff doorwayPC (p.state l) i).mp (hb l (Nat.le_max_right k₀ b))
    exact hall l (Nat.le_max_left k₀ b) hz
  obtain ⟨l, hkl, hl0⟩ := hleaves
  obtain ⟨m, hkm, _, hm_pos, hm_next⟩ :=
    exists_transition (P := fun k => doorwayPC ((p.state k).pc i) ≠ 0) hkl hdoor0 (fun h => h hl0)
  have hm_z : doorwayPC ((p.state (m + 1)).pc i) = 0 := by
    by_contra h; exact hm_next h
  have hv := p.valid m
  cases hact : p.act m with
  | none =>
    rw [hact] at hv
    exact False.elim (hm_pos (by rw [← hv]; exact hm_z))
  | some a =>
    rw [hact] at hv
    by_cases hactor : a.actor = i
    · generalize hnext : p.state (m + 1) = sNext at *
      cases hv with
      | tryReq j _ hpc =>
        dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hm_pos; exact (hm_pos rfl).elim
      | grant j _ _ hpc =>
        dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hm_pos; exact (hm_pos rfl).elim
      | exitReq j _ _ hpc =>
        dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hm_pos; exact (hm_pos rfl).elim
      | done j _ hpc =>
        dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hm_pos; exact (hm_pos rfl).elim
      | beginWrite j _ _ _ _ _ =>
        dsimp [Action.actor] at hactor; subst hactor; exact (hm_pos hm_z).elim
      | beginRead j _ _ _ _ _ =>
        dsimp [Action.actor] at hactor; subst hactor; exact (hm_pos hm_z).elim
      | endRead j x b hr ov v hpend _ =>
        dsimp [Action.actor] at hactor; subst hactor
        have hready := (p.inv m).pendingValid j
        rw [hpend] at hready
        cases b with
        | readScanNum k' ne =>
          rcases hready with ⟨acc, hpc⟩
          simp [hpc, Access.result] at hm_z
          unfold nextScan at hm_z
          cases e : nextPeer j k' <;> simp [e, doorwayPC] at hm_z
        | readWaitChoosing _ _ =>
          rcases hready with ⟨_, hpc⟩; rw [hpc] at hm_pos; exact (hm_pos rfl).elim
        | readWaitNum _ _ =>
          rcases hready with ⟨_, hpc⟩; rw [hpc] at hm_pos; exact (hm_pos rfl).elim
        | _ => simp [Access.writes] at hr
      | endWrite j x b hw hpend =>
        dsimp [Action.actor] at hactor; subst hactor
        have hready := (p.inv m).pendingValid j
        rw [hpend] at hready
        cases b with
        | writeChoosingFalse =>
          rcases hready with ⟨t, hpc⟩
          refine ⟨m + 1, by omega, ?_⟩
          rw [hnext]
          simpa [hpc, Access.result] using postDoorwayTrying_beginWait j t
        | writeChoosingTrue =>
          simp only [updateFn_same, Access.result] at hm_z
          unfold beginScan at hm_z
          cases e : firstPeer j <;> simp [e, doorwayPC] at hm_z
        | writeNumber =>
          rcases hready with ⟨acc, hpc⟩
          simp [hpc, Access.result, doorwayPC] at hm_z
        | resetNumber =>
          rcases hready with ⟨t, hpc⟩; rw [hpc] at hm_pos; exact (hm_pos rfl).elim
        | _ => simp [Access.writes] at hw
    · have ⟨hpc_eq, _, _, _, _⟩ := hv.other_unchanged hactor
      exact False.elim (hm_pos (by rw [← hpc_eq]; exact hm_z))

/-! ### Permanent Ticket Anchor and Finite-Critical Suffix -/

private theorem stay_trying_of_no_crit {p : Path n} {i : Fin n} {k₀ : Nat}
    (htry : (p.state k₀).region i = .trying)
    (hnocrit : ∀ k ≥ k₀, (p.state k).region i ≠ .critical) :
    ∀ k ≥ k₀, (p.state k).region i = .trying := by
  intro k hk
  induction k with
  | zero =>
    have : k₀ = 0 := by omega
    subst this; exact htry
  | succ k ih =>
    by_cases hkl : k₀ ≤ k
    · have hk_try := ih hkl
      have hv := p.valid k
      cases hact : p.act k with
      | none => rw [hact] at hv; rw [hv]; exact hk_try
      | some a =>
        rw [hact] at hv
        have hcyc := reachable_cyclic (p.reachable k) hv i
        cases a with
        | grant j =>
          dsimp [Cyclic] at hcyc
          by_cases hji : j = i
          · subst hji; simp at hcyc
            exact False.elim (hnocrit (k + 1) (by omega) hcyc.2)
          · simp [hji] at hcyc; rw [hcyc]; exact hk_try
        | tryReq j =>
          dsimp [Cyclic] at hcyc
          by_cases hji : j = i
          · subst hji; simp [hk_try] at hcyc
          · simp [hji] at hcyc; rw [hcyc]; exact hk_try
        | exitReq j =>
          dsimp [Cyclic] at hcyc
          by_cases hji : j = i
          · subst hji; simp [hk_try] at hcyc
          · simp [hji] at hcyc; rw [hcyc]; exact hk_try
        | done j =>
          dsimp [Cyclic] at hcyc
          by_cases hji : j = i
          · subst hji; simp [hk_try] at hcyc
          · simp [hji] at hcyc; rw [hcyc]; exact hk_try
        | beginWrite _ _ _ _ | endWrite _ _ _ _ | beginRead _ _ _ _ | endRead _ _ _ _ _ =>
          dsimp [Cyclic] at hcyc; rw [hcyc]; exact hk_try
    · have : k₀ = k + 1 := by omega
      subst this; exact htry

private theorem postDoorwayTrying_stays {p : Path n} {i : Fin n} {k₁ : Nat}
    (hpd : ((p.state k₁).pc i).postDoorwayTrying)
    (hnocrit : ∀ k ≥ k₁, (p.state k).region i ≠ .critical) :
    ∀ k ≥ k₁,
      ((p.state k).pc i).postDoorwayTrying ∧
      ((p.state k).pc i).ticket = ((p.state k₁).pc i).ticket := by
  intro k hk
  induction k with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact ⟨hpd, rfl⟩
  | succ k ih =>
    by_cases hkl : k₁ ≤ k
    · obtain ⟨hk_pd, hk_tk⟩ := ih hkl
      have hv := p.valid k
      cases hact : p.act k with
      | none => rw [hact] at hv; rw [hv]; exact ⟨hk_pd, hk_tk⟩
      | some a =>
        rw [hact] at hv
        by_cases hactor : a.actor = i
        · generalize hnext : p.state (k + 1) = sNext at *
          cases hv with
          | tryReq j _ hpc =>
            dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hk_pd; exact False.elim hk_pd
          | exitReq j _ _ hpc =>
            dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hk_pd; exact False.elim hk_pd
          | done j _ hpc =>
            dsimp [Action.actor] at hactor; subst hactor; rw [hpc] at hk_pd; exact False.elim hk_pd
          | grant j t _ hpc =>
            dsimp [Action.actor] at hactor; subst hactor
            exfalso
            have hcr : ({ p.state k with
              pc := updateFn (p.state k).pc j (.critical t)
              region := updateFn (p.state k).region j .critical }).region j = .critical := by simp
            exact hnocrit (k + 1) (by omega) (hnext.symm ▸ hcr)
          | beginWrite j x b hw _ hready =>
            dsimp [Action.actor] at hactor; subst hactor
            exfalso
            cases b with
            | writeChoosingTrue => rw [hready] at hk_pd; exact hk_pd
            | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hk_pd; exact hk_pd
            | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hk_pd; exact hk_pd
            | resetNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hk_pd; exact hk_pd
            | _ => simp [Access.writes] at hw
          | endWrite j x b hw hpend =>
            dsimp [Action.actor] at hactor; subst hactor
            exfalso
            have hready := (p.inv k).pendingValid j
            rw [hpend] at hready
            cases b with
            | writeChoosingTrue => rw [hready] at hk_pd; exact hk_pd
            | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hk_pd; exact hk_pd
            | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hk_pd; exact hk_pd
            | resetNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hk_pd; exact hk_pd
            | _ => simp [Access.writes] at hw
          | beginRead j _ _ _ _ _ =>
            dsimp [Action.actor] at hactor; subst hactor
            exact ⟨hk_pd, hk_tk⟩
          | endRead j x b hr ov v hpend _ =>
            dsimp [Action.actor] at hactor; subst hactor
            have hready := (p.inv k).pendingValid j
            rw [hpend] at hready
            cases b with
            | readScanNum _ _ =>
              rcases hready with ⟨_, hpc⟩; rw [hpc] at hk_pd; exact False.elim hk_pd
            | readWaitChoosing m ne =>
              rcases hready with ⟨t, hpc⟩
              rw [hpc] at hk_tk
              change t = _ at hk_tk
              cases v <;> simp [hpc, Access.result, PC.postDoorwayTrying, PC.ticket, hk_tk]
            | readWaitNum m ne =>
              rcases hready with ⟨t, hpc⟩
              rw [hpc] at hk_tk
              change t = _ at hk_tk
              by_cases hcond : v = 0 ∨ lexLt t j v m
              · simp [hpc, Access.result, hcond]
                refine ⟨?_, ?_⟩
                · unfold nextWait; cases nextPeer j m <;> trivial
                · exact hk_tk
              · simpa [hpc, Access.result, hcond, PC.postDoorwayTrying, PC.ticket.eq_3] using hk_tk
            | _ => simp [Access.writes] at hr
        · have ⟨hpc_eq, _, _, _, _⟩ := hv.other_unchanged hactor
          rw [hpc_eq]; exact ⟨hk_pd, hk_tk⟩
    · have : k₁ = k + 1 := by omega
      subst this; exact ⟨hpd, rfl⟩

/-- Every peer `j ≠ i₀` starting a doorway after `i₀` has stably published `T₀`
satisfies `AfterAnchor T₀ i₀` forever after and can never enter `critical`. -/
private def AfterAnchor (T₀ : Nat) (i₀ : Fin n) (s : State n) (j : Fin n) : Prop :=
  match s.pc j with
  | .scanNum k acc =>
      (i₀.val < k.val → T₀ ≤ acc) ∧
      (k = i₀ → T₀ ≤ acc ∨ (s.pending j).isOverlappedRead = false)
  | .writeNum acc => T₀ ≤ acc
  | .clearChoosing t | .waitChoosing _ t | .waitNum _ t | .grant t | .critical t => T₀ < t
  | _ => True

private theorem afterAnchor_step {s s' : State n} {a : Action n} {T₀ : Nat} {i₀ j : Fin n}
    (inv : Inv s) (hst : Step s a s')
    (hne : j ≠ i₀)
    (hi₀_pd : (s.pc i₀).postDoorwayTrying)
    (hi₀_tk : (s.pc i₀).ticket = T₀)
    (haa : AfterAnchor T₀ i₀ s j) :
    AfterAnchor T₀ i₀ s' j := by
  have hi₀_postD : (s.pc i₀).postDoorway := by
    cases hpc : s.pc i₀ <;> rw [hpc] at hi₀_pd <;> first | exact False.elim hi₀_pd | trivial
  have hwp_i₀ : writePending s (.number i₀) = false := by
    cases hwp : writePending s (.number i₀)
    · rfl
    · exfalso
      unfold writePending at hwp
      dsimp [Reg.owner] at hwp
      have hv := inv.pendingValid i₀
      cases hp : s.pending i₀ with
      | idle => simp [hp, Pending.isWriting] at hwp
      | read _ _ _ => simp [hp, Pending.isWriting] at hwp
      | write b hw =>
        rw [hp] at hwp hv
        cases b with
        | writeNumber => rcases hv with ⟨_, hpc⟩; rw [hpc] at hi₀_postD; exact hi₀_postD
        | resetNumber => rcases hv with ⟨_, hpc⟩; rw [hpc] at hi₀_postD; exact hi₀_postD
        | writeChoosingTrue => simp [Pending.isWriting] at hwp
        | writeChoosingFalse => simp [Pending.isWriting] at hwp
        | _ => simp [Access.writes] at hw
  cases hst with
  | tryReq m _ _ =>
    by_cases hjm : j = m
    · subst hjm; simp [AfterAnchor]
    · simp [AfterAnchor, hjm]; exact haa
  | grant m t _ hpc =>
    by_cases hjm : j = m
    · subst hjm; simp [AfterAnchor] at haa ⊢; rw [hpc] at haa; exact haa
    · simp [AfterAnchor, hjm]; exact haa
  | exitReq m t _ _ =>
    by_cases hjm : j = m
    · subst hjm; simp [AfterAnchor]
    · simp [AfterAnchor, hjm]; exact haa
  | done m _ _ =>
    by_cases hjm : j = m
    · subst hjm; simp [AfterAnchor]
    · simp [AfterAnchor, hjm]; exact haa
  | beginWrite m x b hw _ hready =>
    by_cases hjm : j = m
    · subst hjm
      cases hpc : s.pc j <;> simp [AfterAnchor, hpc] at haa ⊢
      · exfalso
        cases b <;> simp [Access.writes, Access.ready, hpc] at hw hready
      · exact haa
      · exact haa
      · exact haa
      · exact haa
      · exact haa
      · exact haa
    · have hown : x.owner = m := owner_of_writes b hw
      have hm_ne_i₀ : m ≠ i₀ := by
        intro eq; subst eq
        cases b with
        | writeChoosingTrue => rw [hready] at hi₀_postD; exact hi₀_postD
        | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hi₀_postD; exact hi₀_postD
        | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hi₀_postD; exact hi₀_postD
        | resetNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hi₀_postD; exact hi₀_postD
        | _ => simp [Access.writes] at hw
      cases hpc : s.pc j <;> simp [AfterAnchor, hpc] at haa ⊢
      · refine ⟨haa.1, fun hk => ?_⟩
        rename_i k acc
        subst k
        rcases haa.2 rfl with hle | hclean
        · exact .inl hle
        · right
          simp [hjm]
          cases hov : ((s.pending j).markOverlap x).isOverlappedRead
          · rfl
          · exfalso
            have hvj : PendingValid (.scanNum i₀ acc) (s.pending j) := by
              rw [← hpc]; exact inv.pendingValid j
            cases hpj : s.pending j with
            | idle => simp [hpj, Pending.markOverlap, Pending.isOverlappedRead] at hov
            | write _ _ => simp [hpj, Pending.markOverlap, Pending.isOverlappedRead] at hov
            | read c hrc ovc =>
              rw [hpj] at hov hvj hclean
              cases c with
              | readScanNum k' nek' =>
                rcases hvj with ⟨_, heq⟩
                cases heq
                cases ovc
                · by_cases hxeq : Reg.number i₀ = x
                  · have : i₀ = m := by rw [← hown, ← hxeq]; rfl
                    exact hm_ne_i₀ this.symm
                  · simp [Pending.markOverlap, Pending.isOverlappedRead, hxeq] at hov
                · simp [Pending.isOverlappedRead] at hclean
              | _ => simp [Access.writes, PendingValid, Access.ready] at hrc hvj
      · exact haa
      · exact haa
      · exact haa
      · exact haa
      · exact haa
      · exact haa
  | endWrite m x b hw hpend =>
    by_cases hjm : j = m
    · subst hjm
      have hready := inv.pendingValid j
      rw [hpend] at hready
      cases b with
      | writeChoosingTrue =>
        simp [AfterAnchor, Access.result]
        unfold beginScan
        cases h : firstPeer j with
        | none => exact False.elim (firstPeer_none_absurd h (Ne.symm hne))
        | some k =>
          refine ⟨fun hlt => ?_, fun _ => .inr rfl⟩
          have hle := firstPeer_some_le h (Ne.symm hne)
          omega
      | writeNumber =>
        rcases hready with ⟨acc, hpc⟩
        simp [AfterAnchor, hpc] at haa
        simp [AfterAnchor, hpc, Access.result]
        omega
      | writeChoosingFalse =>
        rcases hready with ⟨t, hpc⟩
        simp [AfterAnchor, hpc] at haa
        simp [AfterAnchor, hpc, Access.result]
        unfold beginWait; cases firstPeer j <;> exact haa
      | resetNumber =>
        simp [AfterAnchor, Access.result]
      | _ => simp [Access.writes] at hw
    · simp [AfterAnchor, hjm]; exact haa
  | beginRead m x b hr _ hready =>
    by_cases hjm : j = m
    · subst hjm
      cases b with
      | readScanNum k ne =>
        rcases hready with ⟨acc, hpc⟩
        simp [AfterAnchor, hpc] at haa ⊢
        refine ⟨haa.1, fun hk => ?_⟩
        subst hk
        right
        simp [Pending.isOverlappedRead, hwp_i₀]
      | readWaitChoosing k ne =>
        rcases hready with ⟨t, hpc⟩
        simp [AfterAnchor, hpc] at haa ⊢; exact haa
      | readWaitNum k ne =>
        rcases hready with ⟨t, hpc⟩
        simp [AfterAnchor, hpc] at haa ⊢; exact haa
      | _ => simp [Access.writes] at hr
    · simp [AfterAnchor, hjm]; exact haa
  | endRead m x b hr ov v hpend hclean =>
    by_cases hjm : j = m
    · subst hjm
      have hready := inv.pendingValid j
      rw [hpend] at hready
      cases b with
      | readScanNum k ne =>
        rcases hready with ⟨acc, hpc⟩
        simp [AfterAnchor, hpc] at haa
        simp [AfterAnchor, hpc, Access.result]
        have hle_acc : acc ≤ max acc v := Nat.le_max_left acc v
        have hle_v : v ≤ max acc v := Nat.le_max_right acc v
        by_cases hlt : k.val < i₀.val
        · unfold nextScan
          cases h : nextPeer j k with
          | none =>
            have hle := nextPeer_none_le h (Ne.symm hne)
            omega
          | some k' =>
            refine ⟨fun hlt' => ?_, fun _ => .inr rfl⟩
            have hle := findPeer_some_minimal h (Ne.symm hne) (by omega)
            omega
        · by_cases heq : k = i₀
          · have ht_max : T₀ ≤ max acc v := by
              rcases haa.2 heq with hacc | hcl
              · exact hacc.trans hle_acc
              · rw [hpend] at hcl
                cases ov
                · have hv : v = T₀ := by rw [hclean rfl, inv.numberSync k, heq, hi₀_tk]
                  rw [← hv]; exact hle_v
                · simp [Pending.isOverlappedRead] at hcl
            unfold nextScan
            cases nextPeer j k with
            | none => exact ht_max
            | some k' => exact ⟨fun _ => ht_max, fun _ => .inl ht_max⟩
          · have hgt : i₀.val < k.val := by
              have hvne : k.val ≠ i₀.val := fun eq => heq (Fin.ext eq)
              omega
            have ht_max : T₀ ≤ max acc v := (haa.1 hgt).trans hle_acc
            unfold nextScan
            cases nextPeer j k with
            | none => exact ht_max
            | some k' => exact ⟨fun _ => ht_max, fun _ => .inl ht_max⟩
      | readWaitChoosing k ne =>
        rcases hready with ⟨t, hpc⟩
        simp [AfterAnchor, hpc] at haa
        cases v <;> simp [AfterAnchor, hpc, Access.result, haa]
      | readWaitNum k ne =>
        rcases hready with ⟨t, hpc⟩
        simp [AfterAnchor, hpc] at haa
        by_cases hcond : v = 0 ∨ lexLt t j v k
        · simp [AfterAnchor, hpc, Access.result, hcond]
          unfold nextWait; cases nextPeer j k <;> exact haa
        · simp [AfterAnchor, hpc, Access.result, hcond, haa]
      | _ => simp [Access.writes] at hr
    · simp [AfterAnchor, hjm]; exact haa

private theorem afterAnchor_not_critical {s : State n} {T₀ : Nat} {i₀ j : Fin n}
    (inv : Inv s) (hne : j ≠ i₀)
    (hi₀_pd : (s.pc i₀).postDoorwayTrying)
    (hi₀_tk : (s.pc i₀).ticket = T₀)
    (haa : AfterAnchor T₀ i₀ s j) :
    s.region j ≠ .critical := by
  intro hcr
  obtain ⟨t, hpcj⟩ := pc_eq_critical_of_region inv hcr
  simp [AfterAnchor, hpcj] at haa
  have hcert : CertifiedOrOverlapWait s j i₀ := .inl (by rw [hpcj]; exact Ne.symm hne)
  have hpn : (s.pc i₀).postNumber := by
    cases hpc : s.pc i₀ <;> rw [hpc] at hi₀_pd <;> first | exact False.elim hi₀_pd | trivial
  have hlex := inv.certifiedInv j i₀ hcert hpn
  rw [hpcj, hi₀_tk] at hlex
  have hgt : T₀ < t := haa
  change lexLt t j T₀ i₀ at hlex
  unfold lexLt at hlex
  omega

private theorem exists_lexLt_min (ticket : Fin n → Nat) (S : Fin n → Prop)
    (hne : ∃ i, S i) :
    ∃ m, S m ∧ ∀ j, S j → j ≠ m → lexLt (ticket m) m (ticket j) j := by
  classical
  let key (i : Fin n) : Nat := ticket i * n + i.val
  have hex : ∃ v, ∃ i, S i ∧ key i = v := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨key i, i, hi, rfl⟩
  obtain ⟨m, hmS, hmk⟩ := Nat.find_spec hex
  refine ⟨m, hmS, fun j hjS hjm => ?_⟩
  have hle : key m ≤ key j := by
    rw [hmk]
    exact Nat.find_min' hex ⟨j, hjS, rfl⟩
  have hvalne : j.val ≠ m.val := fun eq => hjm (Fin.ext eq)
  dsimp [key] at hle
  unfold lexLt
  by_cases ht : ticket m < ticket j
  · exact .inl ht
  · by_cases heq : ticket m = ticket j
    · rw [heq] at hle
      exact .inr ⟨heq, by omega⟩
    · exfalso
      have hgt : ticket j + 1 ≤ ticket m := by omega
      have hmul : (ticket j + 1) * n ≤ ticket m * n := Nat.mul_le_mul_right n hgt
      have hjlt : j.val < n := j.isLt
      have hexp : (ticket j + 1) * n = ticket j * n + n := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ### Wait-Loop Rank on the Stabilized Suffix -/

private def waitPC : PC n → Nat
  | .waitChoosing k _ => 2 * (n - k.val) + 1
  | .waitNum k _ => 2 * (n - k.val)
  | .grant _ => 1
  | _ => 0

private def waitPhaseBonus {i : Fin n} : Pending i → Nat
  | .read _ _ true => 2
  | .idle => 1
  | .read _ _ false => 0
  | .write _ _ => 0

private def waitRank (s : State n) (m : Fin n) : Nat :=
  if waitPC (s.pc m) = 0 then 0
  else 3 * waitPC (s.pc m) + waitPhaseBonus (s.pending m)

private theorem waitPC_pos_of_postDoorwayTrying {p : PC n} (h : p.postDoorwayTrying) :
    0 < waitPC p := by
  cases p with
  | waitChoosing k _ => simp [waitPC]
  | waitNum k _ => have := k.isLt; simp [waitPC]
  | grant _ => simp [waitPC]
  | _ => exact False.elim h

private theorem waitPC_nextWait_lt (m k : Fin n) (t : Nat) :
    waitPC (nextWait m k t) < 2 * (n - k.val) := by
  have hklt : k.val < n := k.isLt
  unfold nextWait
  cases h : nextPeer m k with
  | none => simp [waitPC]; omega
  | some k' =>
    have hgt := nextPeer_some_gt h
    have hk'lt : k'.val < n := k'.isLt
    simp [waitPC]; omega

private theorem waitRank_eq_zero_iff (s : State n) (m : Fin n) :
    waitRank s m = 0 ↔ waitPC (s.pc m) = 0 := by
  unfold waitRank
  by_cases h : waitPC (s.pc m) = 0
  · simp [h]
  · simp [h]

/-! ### Individual Trying Progress and Ordinary Global Progress -/

/-- Individual trying progress from step `k₀`: under weak process-step fairness
and critical-region release from `k₀` onward, any trying process at `k₀` eventually
executes `grant` and enters `critical`. -/
theorem individual_trying_progress_from {p : Path n} (fair : ProcessFair p)
    {k₀ : Nat} (cfair : CritFairFrom p k₀) {i₀ : Fin n}
    (htry : (p.state k₀).region i₀ = .trying) :
    ∃ l ≥ k₀, p.act l = some (.grant i₀) ∧ (p.state (l + 1)).region i₀ = .critical := by
  have hcrit : ∃ l ≥ k₀, (p.state l).region i₀ = .critical := by
    by_contra hno_i₀
    have hnocrit_i₀ : ∀ k ≥ k₀, (p.state k).region i₀ ≠ .critical := fun k hk hc =>
      hno_i₀ ⟨k, hk, hc⟩
    have htry_all := stay_trying_of_no_crit htry hnocrit_i₀
    obtain ⟨k₁, hk₀₁, hi₀_pd⟩ := doorway_completes fair htry
    have hpd_all := postDoorwayTrying_stays hi₀_pd (fun k hk => hnocrit_i₀ k (hk₀₁.trans hk))
    let T₀ := ((p.state k₁).pc i₀).ticket
    -- Step 1: Every process eventually stops entering critical.
    have hno_crit_each : ∀ j : Fin n, Tail (fun k => (p.state k).region j ≠ .critical) := by
      intro j
      by_cases hji : j = i₀
      · subst hji
        exact ⟨k₀, hnocrit_i₀⟩
      · by_cases hev : ∃ k ≥ k₁, (p.state k).region j = .critical
        · obtain ⟨kc, hk₁c, hcr⟩ := hev
          obtain ⟨kl, hkcl, hncr⟩ := cfair j kc (hk₀₁.trans hk₁c) hcr
          obtain ⟨m, hcm, _, hm_cr, hm_ncr⟩ :=
            exists_transition (P := fun k => (p.state k).region j = .critical) hkcl hcr hncr
          have haa_m1 : AfterAnchor T₀ i₀ (p.state (m + 1)) j := by
            have hv := p.valid m
            cases hact : p.act m with
            | none =>
              rw [hact] at hv
              exact False.elim (hm_ncr (by rw [hv]; exact hm_cr))
            | some a =>
              rw [hact] at hv
              have hcyc := reachable_cyclic (p.reachable m) hv j
              cases a with
              | exitReq m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j
                  generalize hnext : p.state (m + 1) = sNext at *
                  cases hv with
                  | exitReq t _ _ => simp [AfterAnchor]
                · simp [hm'j] at hcyc
                  exact False.elim (hm_ncr (by rw [hcyc]; exact hm_cr))
              | tryReq m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j; simp [hm_cr] at hcyc
                · simp [hm'j] at hcyc; exact False.elim (hm_ncr (by rw [hcyc]; exact hm_cr))
              | grant m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j; simp [hm_cr] at hcyc
                · simp [hm'j] at hcyc; exact False.elim (hm_ncr (by rw [hcyc]; exact hm_cr))
              | done m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j; simp [hm_cr] at hcyc
                · simp [hm'j] at hcyc; exact False.elim (hm_ncr (by rw [hcyc]; exact hm_cr))
              | beginWrite _ _ _ _ | endWrite _ _ _ _ | beginRead _ _ _ _ | endRead _ _ _ _ _ =>
                dsimp [Cyclic] at hcyc
                exact False.elim (hm_ncr (by rw [hcyc]; exact hm_cr))
          have haa_all : ∀ k ≥ m + 1, AfterAnchor T₀ i₀ (p.state k) j := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hmk : m + 1 ≤ k
              · have hk_aa := ih hmk
                have hk₁k : k₁ ≤ k := by omega
                have hv := p.valid k
                cases hact : p.act k with
                | none => rw [hact] at hv; rw [hv]; exact hk_aa
                | some a =>
                  rw [hact] at hv
                  exact afterAnchor_step (p.inv k) hv hji (hpd_all k hk₁k).1 (hpd_all k hk₁k).2 hk_aa
              · have : k + 1 = m + 1 := by omega
                rw [this]; exact haa_m1
          refine ⟨m + 1, fun k hk => ?_⟩
          have hk₁k : k₁ ≤ k := by omega
          exact afterAnchor_not_critical (p.inv k) hji (hpd_all k hk₁k).1 (hpd_all k hk₁k).2 (haa_all k hk)
        · exact ⟨k₁, fun k hk hcr => hev ⟨k, hk, hcr⟩⟩
    obtain ⟨k₂', hk₂'⟩ := tail_all hno_crit_each
    let k₂ := max k₁ k₂'
    have hno_crit : ∀ k ≥ k₂, ∀ j : Fin n, (p.state k).region j ≠ .critical := fun k hk j =>
      hk₂' k ((Nat.le_max_right k₁ k₂').trans hk) j
    -- Step 2: Every exiting process finishes exiting and can never re-enter exit.
    have hno_exit_each : ∀ j : Fin n, Tail (fun k => (p.state k).region j ≠ .exit) := by
      intro j
      have hstay_no_exit : ∀ k_s ≥ k₂, (p.state k_s).region j ≠ .exit →
          ∀ k ≥ k_s, (p.state k).region j ≠ .exit := by
        intro k_s hk₂s hne_s k hk
        induction k with
        | zero =>
          have : k_s = 0 := by omega
          subst this; exact hne_s
        | succ k ih =>
          by_cases hsk : k_s ≤ k
          · have hne_k := ih hsk
            have hv := p.valid k
            cases hact : p.act k with
            | none => rw [hact] at hv; rw [hv]; exact hne_k
            | some a =>
              rw [hact] at hv
              have hcyc := reachable_cyclic (p.reachable k) hv j
              cases a with
              | exitReq m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j; simp at hcyc
                  exact False.elim (hno_crit k (by omega) _ hcyc.1)
                · simp [hm'j] at hcyc; rw [hcyc]; exact hne_k
              | tryReq m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j; simp at hcyc; rw [hcyc.2]; decide
                · simp [hm'j] at hcyc; rw [hcyc]; exact hne_k
              | grant m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j; simp at hcyc; rw [hcyc.2]; decide
                · simp [hm'j] at hcyc; rw [hcyc]; exact hne_k
              | done m' =>
                dsimp [Cyclic] at hcyc
                by_cases hm'j : m' = j
                · subst hm'j; simp at hcyc; rw [hcyc.2]; decide
                · simp [hm'j] at hcyc; rw [hcyc]; exact hne_k
              | beginWrite _ _ _ _ | endWrite _ _ _ _ | beginRead _ _ _ _ | endRead _ _ _ _ _ =>
                dsimp [Cyclic] at hcyc; rw [hcyc]; exact hne_k
          · have : k_s = k + 1 := by omega
            subst this; exact hne_s
      by_cases hex : (p.state k₂).region j = .exit
      · obtain ⟨l, hk₂l, _, hrem⟩ := individual_exit_progress fair hex
        exact ⟨l + 1, hstay_no_exit (l + 1) (by omega) (by rw [hrem]; decide)⟩
      · exact ⟨k₂, hstay_no_exit k₂ le_rfl hex⟩
    obtain ⟨k₃', hk₃'⟩ := tail_all hno_exit_each
    let k₃ := max k₂ k₃'
    have hrem_or_try : ∀ k ≥ k₃, ∀ j : Fin n,
        (p.state k).region j = .remainder ∨ (p.state k).region j = .trying := by
      intro k hk j
      have hnc := hno_crit k ((Nat.le_max_left k₂ k₃').trans hk) j
      have hne := hk₃' k ((Nat.le_max_right k₂ k₃').trans hk) j
      cases hr : (p.state k).region j
      · exact .inl rfl
      · exact .inr rfl
      · exact False.elim (hnc hr)
      · exact False.elim (hne hr)
    -- Step 3: Every process eventually stabilizes in either `.rem` or `postDoorwayTrying`.
    have hstab_each : ∀ j : Fin n,
        Tail (fun k => (p.state k).pc j = .rem ∨ ((p.state k).pc j).postDoorwayTrying) := by
      intro j
      by_cases hev_try : ∃ k ≥ k₃, (p.state k).region j = .trying
      · obtain ⟨kt, hk₃t, htry_j⟩ := hev_try
        obtain ⟨kp, hktp, hpd_j⟩ := doorway_completes fair htry_j
        have hpd_j_all := postDoorwayTrying_stays hpd_j (fun k hk => hno_crit k (by omega) j)
        exact ⟨kp, fun k hk => .inr (hpd_j_all k hk).1⟩
      · refine ⟨k₃, fun k hk => .inl ?_⟩
        have hrem_j : (p.state k).region j = .remainder := by
          rcases hrem_or_try k hk j with hr | ht
          · exact hr
          · exact False.elim (hev_try ⟨k, hk, ht⟩)
        have hsync := (p.inv k).regionSync j
        rw [hrem_j] at hsync
        cases hpc : (p.state k).pc j <;> simp [hpc, PC.region] at hsync ⊢
    obtain ⟨k₄', hk₄'⟩ := tail_all hstab_each
    let k₄ := max k₃ k₄'
    have hQ : ∀ k ≥ k₄, ∀ j : Fin n,
        (p.state k).pc j = .rem ∨ ((p.state k).pc j).postDoorwayTrying := fun k hk j =>
      hk₄' k ((Nat.le_max_right k₃ k₄').trans hk) j
    -- Step 4: On `k ≥ k₄`, no write is pending or begins, registers are constant,
    -- and every process remains in its k₄ category (`.rem` or `postDoorwayTrying`).
    have hno_write_pending : ∀ k ≥ k₄, ∀ x : Reg n, writePending (p.state k) x = false := by
      intro k hk x
      cases hwp : writePending (p.state k) x
      · rfl
      · exfalso
        unfold writePending at hwp
        have hv := (p.inv k).pendingValid x.owner
        cases hp : (p.state k).pending x.owner with
        | idle => simp [hp, Pending.isWriting] at hwp
        | read _ _ _ => simp [hp, Pending.isWriting] at hwp
        | write b hw =>
          rw [hp] at hv
          rcases hQ k hk x.owner with hrem | hpd
          · cases b <;> simp [Access.writes, PendingValid, Access.ready, hrem] at hw hv
          · cases b with
            | writeChoosingTrue => rw [hv] at hpd; exact hpd
            | writeNumber => rcases hv with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
            | writeChoosingFalse => rcases hv with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
            | resetNumber => rcases hv with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
            | _ => simp [Access.writes] at hw
    have hstep_read_only : ∀ k ≥ k₄, ∀ a, p.act k = some a →
        (∃ i x b hr, a = .beginRead i x b hr) ∨ (∃ i x b hr v, a = .endRead i x b hr v) := by
      intro k hk a hact
      have hv := p.valid k
      rw [hact] at hv
      generalize hnext : p.state (k + 1) = sNext at *
      cases hv with
      | beginRead i x b hr _ _ => exact .inl ⟨i, x, b, hr, rfl⟩
      | endRead i x b hr ov v _ _ => exact .inr ⟨i, x, b, hr, v, rfl⟩
      | tryReq i _ _ =>
        exfalso
        have hi := hQ (k + 1) (by omega) i
        simp [hnext, PC.postDoorwayTrying] at hi
      | grant i t _ _ =>
        exfalso
        have hi := hQ (k + 1) (by omega) i
        simp [hnext, PC.postDoorwayTrying] at hi
      | exitReq i t _ hpc =>
        exfalso
        have hi := hQ k hk i
        simp [hpc, PC.postDoorwayTrying] at hi
      | done i _ hpc =>
        exfalso
        have hi := hQ k hk i
        simp [hpc, PC.postDoorwayTrying] at hi
      | beginWrite i x b hw _ hready =>
        exfalso
        rcases hQ k hk i with hrem | hpd
        · cases b <;> simp [Access.writes, Access.ready, hrem] at hw hready
        · cases b with
          | writeChoosingTrue => rw [hready] at hpd; exact hpd
          | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
          | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
          | resetNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
          | _ => simp [Access.writes] at hw
      | endWrite i x b hw hpend =>
        exfalso
        have hready := (p.inv k).pendingValid i
        rw [hpend] at hready
        rcases hQ k hk i with hrem | hpd
        · cases b <;> simp [Access.writes, PendingValid, Access.ready, hrem] at hw hready
        · cases b with
          | writeChoosingTrue => rw [hready] at hpd; exact hpd
          | writeNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
          | writeChoosingFalse => rcases hready with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
          | resetNumber => rcases hready with ⟨_, hpc⟩; rw [hpc] at hpd; exact hpd
          | _ => simp [Access.writes] at hw
    have hreg_const : ∀ k ≥ k₄, (p.state k).reg = (p.state k₄).reg := by
      intro k hk
      induction k with
      | zero =>
        have eq : k₄ = 0 := by omega
        rw [eq]
      | succ k ih =>
        by_cases hk4 : k₄ ≤ k
        · have heq := ih hk4
          have hv := p.valid k
          cases hact : p.act k with
          | none => rw [hact] at hv; rw [hv]; exact heq
          | some a =>
            rw [hact] at hv
            rcases hstep_read_only k hk4 a hact with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
            · generalize hnext : p.state (k + 1) = sNext at *
              cases hv
              exact heq
            · generalize hnext : p.state (k + 1) = sNext at *
              cases hv
              exact heq
        · have eq : k₄ = k + 1 := by omega
          rw [eq]
    have hch_false : ∀ k ≥ k₄, ∀ j : Fin n, (p.state k).reg (.choosing j) = false := by
      intro k hk j
      rw [(p.inv k).choosingSync j]
      rcases hQ k hk j with hrem | hpd
      · rw [hrem]; rfl
      · cases hpc : (p.state k).pc j <;> rw [hpc] at hpd <;> first | exact False.elim hpd | rfl
    -- Step 5: Pick the minimum permanent ticket holder `m` at `k₄`.
    let S (j : Fin n) : Prop := ((p.state k₄).pc j).postDoorwayTrying
    have hSne : ∃ j, S j := ⟨i₀, (hpd_all k₄ (by omega)).1⟩
    obtain ⟨m, hmS, hmMin⟩ := exists_lexLt_min (fun j => ((p.state k₄).pc j).ticket) S hSne
    have hm_stays := postDoorwayTrying_stays hmS (fun k hk => hno_crit k (by omega) m)
    -- Step 6: Every owned read step strictly lowers the minimum contender's rank.
    have hdrop : ∀ k ≥ k₄, ∀ a, p.act k = some a → a.actor = m →
        waitRank (p.state (k + 1)) m < waitRank (p.state k) m := by
      intro k hk a ha actor
      have step := p.valid k
      rw [ha] at step
      rcases hstep_read_only k hk a ha with ⟨i, x, b, hr, rfl⟩ | ⟨i, x, b, hr, v, rfl⟩
      · change i = m at actor
        subst i
        have hpos := waitPC_pos_of_postDoorwayTrying (hm_stays k hk).1
        have clean := hno_write_pending k hk x
        generalize hnext : p.state (k + 1) = next at *
        cases step with
        | beginRead _ _ _ _ idle ready =>
          have hn : waitPC ((p.state k).pc m) ≠ 0 := Nat.ne_of_gt hpos
          simp [waitRank, idle, clean, hn, waitPhaseBonus]
      · change i = m at actor
        subst i
        have hp := (hm_stays k hk).1
        have ht := (hm_stays k hk).2
        generalize hnext : p.state (k + 1) = next at *
        cases step with
        | endRead _ _ _ _ ov _ pend clean =>
          have hready := (p.inv k).pendingValid m
          rw [pend] at hready
          cases b with
          | readScanNum peer ne =>
            obtain ⟨acc, hpc⟩ := hready
            rw [hpc] at hp
            exact hp.elim
          | readWaitChoosing peer ne =>
            obtain ⟨t, hpc⟩ := hready
            have hlt := peer.isLt
            have hbase : n - peer.val ≠ 0 := by omega
            cases ov
            · have hv : v = false := (clean rfl).trans (hch_false k hk peer)
              subst v
              simp [waitRank, hpc, pend, Access.result, waitPC, waitPhaseBonus, hbase]
              omega
            · cases v <;> simp [waitRank, hpc, pend, Access.result, waitPC, waitPhaseBonus, hbase]
          | readWaitNum peer ne =>
            obtain ⟨t, hpc⟩ := hready
            have hlt := peer.isLt
            have hbase : n - peer.val ≠ 0 := by omega
            have ht' : t = ((p.state k₄).pc m).ticket := by rw [hpc] at ht; exact ht
            have stepDown (ok : v = 0 ∨ lexLt t m v peer) :
                waitRank
                  { (p.state k) with
                    pc := updateFn (p.state k).pc m ((Access.readWaitNum peer ne).result ((p.state k).pc m) v).1
                    pending := updatePending (p.state k).pending m .idle } m <
                  waitRank (p.state k) m := by
              have hlt' := waitPC_nextWait_lt m peer t
              have hold : waitPC (PC.waitNum peer t) = 2 * (n - peer.val) := rfl
              simp only [waitRank, hpc, pend, Access.result, ite_eq_left ok,
                updateFn_same, updatePending_same, waitPhaseBonus, hold]
              split <;> split <;> cases ov <;> omega
            cases ov
            · apply stepDown
              have hv : v = ((p.state k₄).pc peer).ticket := by
                rw [clean rfl, hreg_const k hk, (p.inv k₄).numberSync peer]
              rw [hv, ht']
              rcases hQ k₄ le_rfl peer with hr | ht
              · left; rw [hr]; rfl
              · exact .inr (hmMin peer ht ne)
            · by_cases ok : v = 0 ∨ lexLt t m v peer
              · exact stepDown ok
              · simp [waitRank, hpc, pend, Access.result, ok, waitPC, waitPhaseBonus, hbase]
          | _ => simp [Access.writes] at hr
    have hzero : Tail (fun k => waitRank (p.state k) m = 0) := by
      apply fair_rank fair m (fun s => waitRank s m)
      · refine ⟨k₄, fun k hk => ?_⟩
        dsimp only
        have step := p.valid k
        cases ha : p.act k with
        | none => rw [ha] at step; rw [step]
        | some a =>
          rw [ha] at step
          by_cases actor : a.actor = m
          · exact (hdrop k hk a ha actor).le
          · have ⟨pc, _, idle, _, _⟩ := step.other_unchanged actor
            have eq : (p.state (k + 1)).pending m = (p.state k).pending m := by
              rcases hstep_read_only k hk a ha with ⟨i, x, b, hr, rfl⟩ | ⟨i, x, b, hr, v, rfl⟩
              · generalize hnext : p.state (k + 1) = next at *
                cases step
                exact updatePending_ne _ _ (Ne.symm actor)
              · generalize hnext : p.state (k + 1) = next at *
                cases step
                exact updatePending_ne _ _ (Ne.symm actor)
            simp [waitRank, pc, eq]
      · refine ⟨k₄, fun k hk _ => ?_⟩
        have hp := (hm_stays k hk).1
        have hr : (p.state k).region m = .trying := by
          rw [(p.inv k).regionSync m]
          cases e : (p.state k).pc m <;> rw [e] at hp <;> first | exact hp.elim | rfl
        exact enabled_of_region (p.reachable k) (.inl hr)
      · exact ⟨k₄, fun k hk a ha actor _ _ => hdrop k hk a ha actor⟩
    obtain ⟨b, hb⟩ := hzero
    let l := max k₄ b
    have hzw := (waitRank_eq_zero_iff (p.state l) m).mp (hb l (Nat.le_max_right k₄ b))
    have hpos := waitPC_pos_of_postDoorwayTrying (hm_stays l (Nat.le_max_left k₄ b)).1
    omega
  -- Extract the exact `grant i₀` step where `i₀` enters `critical`.
  obtain ⟨l, hkl, hlcr⟩ := hcrit
  obtain ⟨m, hkm, _, hm_ncr, hm_cr⟩ :=
    exists_transition (P := fun k => (p.state k).region i₀ ≠ .critical) hkl
      (by rw [htry]; decide) (fun h => h hlcr)
  have hm_eq : (p.state (m + 1)).region i₀ = .critical := by
    by_contra h; exact hm_cr h
  have hv := p.valid m
  cases hact : p.act m with
  | none =>
    rw [hact] at hv
    exact False.elim (hm_ncr (by rw [← hv]; exact hm_eq))
  | some a =>
    rw [hact] at hv
    have hcyc := reachable_cyclic (p.reachable m) hv i₀
    cases a with
    | grant j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i₀
      · subst hji; simp at hcyc; exact ⟨m, hkm, hact, hcyc.2⟩
      · simp [hji] at hcyc; exact False.elim (hm_ncr (by rw [← hcyc]; exact hm_eq))
    | tryReq j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i₀
      · subst hji; simp [hm_eq] at hcyc
      · simp [hji] at hcyc; exact False.elim (hm_ncr (by rw [← hcyc]; exact hm_eq))
    | exitReq j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i₀
      · subst hji; simp [hm_eq] at hcyc
      · simp [hji] at hcyc; exact False.elim (hm_ncr (by rw [← hcyc]; exact hm_eq))
    | done j =>
      dsimp [Cyclic] at hcyc
      by_cases hji : j = i₀
      · subst hji; simp [hm_eq] at hcyc
      · simp [hji] at hcyc; exact False.elim (hm_ncr (by rw [← hcyc]; exact hm_eq))
    | beginWrite _ _ _ _ | endWrite _ _ _ _ | beginRead _ _ _ _ | endRead _ _ _ _ _ =>
      dsimp [Cyclic] at hcyc
      exact False.elim (hm_ncr (by rw [← hcyc]; exact hm_eq))

/-- Individual trying progress: under weak process-step fairness and critical
user release, any trying process eventually enters `critical`. -/
theorem individual_trying_progress {p : Path n} (fair : ProcessFair p)
    (cfair : CritFair p) {i : Fin n} {k₀ : Nat}
    (htry : (p.state k₀).region i = .trying) :
    ∃ l ≥ k₀, p.act l = some (.grant i) ∧ (p.state (l + 1)).region i = .critical :=
  individual_trying_progress_from fair (fun j k _ h => cfair j k (Nat.zero_le _) h) htry

/-- Theorem 10.28 in the safe-register setting of Lynch §10.7 and
Exercise 10.24. The cyclic interface and mutual exclusion hold for every
reachable prefix. Weak process fairness suffices for exit. Entry is
individual when users return the resource, and some grant occurs from a
trying state with no critical user. -/
theorem theorem_10_28_safe (n : Nat) :
    (∀ (s : State n), Reachable s → ∀ i j, s.region i = .critical →
      s.region j = .critical → i = j) ∧
    (∀ (s t : State n) (a : Action n), Reachable s → Step s a t →
      ∀ i, Cyclic i (s.region i) a (t.region i)) ∧
    (∀ (p : Path n), ProcessFair p →
      (∀ k i, (p.state k).region i = .exit →
        ∃ l ≥ k, p.act l = some (.done i)) ∧
      (CritFair p → ∀ k i, (p.state k).region i = .trying →
        ∃ l ≥ k, p.act l = some (.grant i)) ∧
      (∀ k, (∃ i, (p.state k).region i = .trying) →
        (∀ i, (p.state k).region i ≠ .critical) →
        ∃ l ≥ k, ∃ i, p.act l = some (.grant i))) := by
  refine ⟨fun _ h _ _ hi hj => mutual_exclusion h hi hj,
    fun _ _ _ reach step => reachable_cyclic reach step, ?_⟩
  intro p fair
  refine ⟨?_, ?_, ?_⟩
  · intro k i h
    obtain ⟨l, hkl, done, _⟩ := individual_exit_progress fair h
    exact ⟨l, hkl, done⟩
  · intro returns k i h
    obtain ⟨l, hkl, grant, _⟩ := individual_trying_progress fair returns h
    exact ⟨l, hkl, grant⟩
  · intro k trying noCritical
    by_contra noGrant
    have noLaterCritical : ∀ l ≥ k, ∀ i, (p.state l).region i ≠ .critical := by
      intro l hkl
      induction hkl with
      | refl => exact noCritical
      | @step m hkm ih =>
        intro i hc
        have step := p.valid m
        cases hact : p.act m with
        | none =>
          rw [hact] at step
          exact ih i (step ▸ hc)
        | some a =>
          rw [hact] at step
          have cyclic := reachable_cyclic (p.reachable m) step i
          have noOld := ih i
          have isGrant : a = .grant i := by
            cases a <;> dsimp [Cyclic] at cyclic
            all_goals
              first
              | exact (noOld (cyclic.symm.trans hc)).elim
              | split at cyclic
                · first
                  | exact congrArg Action.grant ‹_ = _›
                  | exact (Region.noConfusion (cyclic.2.symm.trans hc))
                · exact (noOld (cyclic.symm.trans hc)).elim
          exact noGrant ⟨m, hkm, i, isGrant ▸ hact⟩
    obtain ⟨i, hi⟩ := trying
    have returns : CritFairFrom p k := fun j l hkl hc => (noLaterCritical l hkl j hc).elim
    obtain ⟨l, hkl, grant, _⟩ := individual_trying_progress_from fair returns hi
    exact noGrant ⟨l, hkl, i, grant⟩

end DistributedAlgorithms.MutualExclusion.Bakery.Safe

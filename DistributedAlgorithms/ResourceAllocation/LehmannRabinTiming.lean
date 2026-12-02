import DistributedAlgorithms.ResourceAllocation.LehmannRabin
import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds

/-!
# Deterministic Timed Proof Layer for Lehmann–Rabin (Lynch §11.4, pp. 354–367)

Formalizes the deterministic timed stage reductions and local probabilistic-promise
contracts for the Lehmann–Rabin randomized dining-philosophers algorithm on a ring
of size `n ≥ 3`:

* Timed hits across observed path boundaries (`HitsWithin`) and exact next-flip
  orientation promises (`NextFlipIs`, `FlipTarget`, `FlipPair`).
* Local-phase preservation, shared-fork framing, reachable-invariant transport,
  and exact single-step eliminators for every active program counter.
* Parametrized away-oriented neighbor invariant (`SafeAway`) across both fork
  orientations via `sideNeighbor`, `oppSide`, and `sideFork`.
* The five printed §11.4 reductions with exact bounds `3, 3, 2, 5, 1` times `ℓ`:
  1. Lemma 11.9 (`3ℓ`, deterministic): `T → C ∨ (T ∧ RT)`.
  2. Lemma 11.10 (`3ℓ`, deterministic): `T ∧ RT → C ∨ ((F ∨ L) ∧ RT)`.
  3. Lemma 11.11 + Exercise 11.11 (`2ℓ`, ≤ 2 distinct promises): `(F ∨ L) ∧ RT → C ∨ L ∨ G`.
  4. Lemma 11.12 + Claims 11.13–11.15 (`5ℓ`, 2 distinct promises): `G ∨ L → C ∨ L`.
  5. Lemma 11.8 (`1ℓ`, deterministic): `C ∨ L → C`.
* Timed stage contracts (`DeterministicStage`, `ProbabilisticStage`) and
  composed stopping-window theorems (`6ℓ`, `2ℓ`, `6ℓ`, total `14ℓ`).
-/

namespace DistributedAlgorithms.ResourceAllocation.LehmannRabin

open IOA
open SharedMemory.LocalReplay hiding closed
open MutualExclusion (Region Request Reply ports Label Machine Collection Config
  regionAt interaction closed processOp Owned Active Enabled locallyReady
  enabled_iff_local Reachable At Emits ProcessTasks FirstFrom ProcessTiming)
open RightLeftDP (closed_initial_iff closed_step_port_input_iff closed_step_port_output_iff
  closed_step_internal_iff closed_step_access_iff closed_step_user_iff
  closed_step_proc_ne closed_step_user_ne closed_step_region_ne
  ringPred ringSucc_ringPred ringPred_ringSucc
  ringPred_ne_self mem_dpNeeds_users_iff incident_user_eq_or)
open scoped NNReal

set_option allowUnsafeReducibility true in
attribute [local reducible] MutualExclusion.ports RestrictedSignature.toSignature

/-! ### 1. Timed Path Context, Timed Hits, and Exact Next-Flip Promises -/

/-- Legal supported execution with an admissible clock and active process deadlines. -/
structure TimedExec {n : Nat} {U : Collection (sig n)}
    (P : TaskPartition (closed (machine n) U))
    (r : Path (Config U) (Label (sig n)))
    (time : Nat → ℝ≥0) (ℓ : Duration) : Prop where
  legal : r.Legal (closed (machine n) U)
  timing : ProcessTiming P r time ℓ
  time_mono : Monotone time

/-- Initialized legal supported execution with an admissible clock and active deadlines. -/
structure TimedRun {n : Nat} {U : Collection (sig n)}
    (P : TaskPartition (closed (machine n) U))
    (r : Path (Config U) (Label (sig n)))
    (time : Nat → ℝ≥0) (ℓ : Duration) : Prop extends TimedExec P r time ℓ where
  init : (closed (machine n) U).initial (r.stateAt 0)

/-- A predicate `Q` is hit at some observed path boundary `m ≥ k` within time `B`. -/
def HitsWithin {n : Nat} {U : Collection (sig n)}
    (r : Path (Config U) (Label (sig n))) (time : Nat → ℝ≥0)
    (k : Nat) (B : ℝ≥0) (Q : Config U → Prop) : Prop :=
  ∃ m, k ≤ m ∧ Q (r.stateAt m) ∧ time m ≤ time k + B

section HitsWithinAPI

variable {n : Nat} {U : Collection (sig n)}
variable {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0}

theorem HitsWithin.of_now {k : Nat} {B : ℝ≥0} {Q : Config U → Prop}
    (hQ : Q (r.stateAt k)) : HitsWithin r time k B Q :=
  ⟨k, le_rfl, hQ, le_self_add⟩

theorem HitsWithin.mono_bound {k : Nat} {B₁ B₂ : ℝ≥0} {Q : Config U → Prop}
    (h : HitsWithin r time k B₁ Q) (hle : B₁ ≤ B₂) :
    HitsWithin r time k B₂ Q := by
  rcases h with ⟨m, hkm, hQ, htm⟩
  exact ⟨m, hkm, hQ, le_trans htm (add_le_add_right hle (time k))⟩

theorem HitsWithin.weaken {k : Nat} {B : ℝ≥0} {Q₁ Q₂ : Config U → Prop}
    (h : HitsWithin r time k B Q₁) (himp : ∀ s, Q₁ s → Q₂ s) :
    HitsWithin r time k B Q₂ := by
  rcases h with ⟨m, hkm, hQ, htm⟩
  exact ⟨m, hkm, himp _ hQ, htm⟩

theorem HitsWithin.trans {k : Nat} {B₁ B₂ : ℝ≥0} {P Q : Config U → Prop}
    (h₁ : HitsWithin r time k B₁ P)
    (h₂ : ∀ m, k ≤ m → P (r.stateAt m) → HitsWithin r time m B₂ Q) :
    HitsWithin r time k (B₁ + B₂) Q := by
  rcases h₁ with ⟨m₁, hkm₁, hP, htm₁⟩
  rcases h₂ m₁ hkm₁ hP with ⟨m₂, hm₁₂, hQ, htm₂⟩
  refine ⟨m₂, le_trans hkm₁ hm₁₂, hQ, ?_⟩
  calc
    time m₂ ≤ time m₁ + B₂ := htm₂
    _ ≤ (time k + B₁) + B₂ := add_le_add_left htm₁ B₂
    _ = time k + (B₁ + B₂) := add_assoc _ _ _

theorem HitsWithin.compose_or_early {k : Nat} {B₁ B₂ : ℝ≥0}
    {Early Mid Target : Config U → Prop}
    (h₁ : HitsWithin r time k B₁ (fun s => Early s ∨ Mid s))
    (h₂ : ∀ m, k ≤ m → Mid (r.stateAt m) →
      HitsWithin r time m B₂ (fun s => Early s ∨ Target s)) :
    HitsWithin r time k (B₁ + B₂) (fun s => Early s ∨ Target s) := by
  rcases h₁ with ⟨m₁, hkm₁, hEM, htm₁⟩
  rcases hEM with hE | hM
  · exact ⟨m₁, hkm₁, .inl hE,
      le_trans htm₁ (add_le_add_right le_self_add (time k))⟩
  · rcases h₂ m₁ hkm₁ hM with ⟨m₂, hm₁₂, hET, htm₂⟩
    refine ⟨m₂, le_trans hkm₁ hm₁₂, hET, ?_⟩
    calc
      time m₂ ≤ time m₁ + B₂ := htm₂
      _ ≤ (time k + B₁) + B₂ := add_le_add_left htm₁ B₂
      _ = time k + (B₁ + B₂) := add_assoc _ _ _

theorem HitsWithin.first_hit (hmono : Monotone time)
    {k : Nat} {B : ℝ≥0} {Q : Config U → Prop}
    (h : HitsWithin r time k B Q) :
    ∃ m, FirstFrom (fun u => Q (r.stateAt u)) k m ∧ time m ≤ time k + B := by
  classical
  rcases h with ⟨m₀, hkm₀, hQm₀, htm₀⟩
  have hex : ∃ d, Q (r.stateAt (k + d)) :=
    ⟨m₀ - k, by rwa [Nat.add_sub_cancel' hkm₀]⟩
  let d := Nat.find hex
  refine ⟨k + d, ⟨Nat.le_add_right k d, Nat.find_spec hex, ?_⟩, ?_⟩
  · intro u hku hukd
    have hlt : u - k < d := by omega
    have hnot : ¬ Q (r.stateAt (k + (u - k))) := Nat.find_min hex hlt
    rwa [Nat.add_sub_cancel' hku] at hnot
  · have hdle : d ≤ m₀ - k := Nat.find_min' hex (by rwa [Nat.add_sub_cancel' hkm₀])
    have hmle : k + d ≤ m₀ := by omega
    exact le_trans (hmono hmle) htm₀

end HitsWithinAPI

/-- Event `j` on path `r` is a `.flip` draw by philosopher `i`. -/
def FlipEventAt {n : Nat} {U : Collection (sig n)}
    (r : Path (Config U) (Label (sig n))) (j : Nat) (i : Fin n) : Prop :=
  ∃ t, r.events.get? j = some (⟨i, .internal .flip⟩, t)

/-- Event `j` on path `r` is a `.flip` draw by philosopher `i` choosing direction `d`. -/
def FlipDirAt {n : Nat} {U : Collection (sig n)}
    (r : Path (Config U) (Label (sig n))) (j : Nat) (i : Fin n) (d : ForkSide) : Prop :=
  ∃ t, r.events.get? j = some (⟨i, .internal .flip⟩, t) ∧ (t.1.proc i).first = d

/-- Exact next-orientation premise for philosopher `i` at observed boundary `k`:
`i`'s first `.flip` at or after `k`, if it ever takes one, chooses `d`. -/
def NextFlipIs {n : Nat} {U : Collection (sig n)}
    (r : Path (Config U) (Label (sig n))) (k : Nat) (i : Fin n) (d : ForkSide) : Prop :=
  ∀ j, FirstFrom (fun l => FlipEventAt r l i) k j → FlipDirAt r j i d

/-- At most two distinct process next-flip promises chosen from a configuration. -/
structure FlipTarget (n : Nat) where
  first : Fin n × ForkSide
  second : Option (Fin n × ForkSide)
  distinct : ∀ q, second = some q → first.1 ≠ q.1

/-- Continuation from boundary `k` honors every promise in `tgt`. -/
def HonorsFlipTarget {n : Nat} {U : Collection (sig n)}
    (r : Path (Config U) (Label (sig n))) (k : Nat) (tgt : FlipTarget n) : Prop :=
  NextFlipIs r k tgt.first.1 tgt.first.2 ∧
    ∀ q, tgt.second = some q → NextFlipIs r k q.1 q.2

/-- Uniform pair of two distinct process next-flip promises (for `1/4` fresh-bit estimates). -/
structure FlipPair (n : Nat) where
  p₁ : Fin n
  d₁ : ForkSide
  p₂ : Fin n
  d₂ : ForkSide
  distinct : p₁ ≠ p₂

/-- Continuation from boundary `k` honors both distinct promises in `pair`. -/
def HonorsFlipPair {n : Nat} {U : Collection (sig n)}
    (r : Path (Config U) (Label (sig n))) (k : Nat) (pair : FlipPair n) : Prop :=
  NextFlipIs r k pair.p₁ pair.d₁ ∧ NextFlipIs r k pair.p₂ pair.d₂

/-- Pad an optional second promise to a uniform distinct pair for `n ≥ 2`. -/
def FlipTarget.toPair {n : Nat} (hn : 2 ≤ n) (tgt : FlipTarget n) : FlipPair n :=
  match h : tgt.second with
  | some q => ⟨tgt.first.1, tgt.first.2, q.1, q.2, tgt.distinct q h⟩
  | none => ⟨tgt.first.1, tgt.first.2, sideNeighbor tgt.first.1 .right, .right,
      (sideNeighbor_ne_self hn tgt.first.1 .right).symm⟩

theorem honorsFlipTarget_of_pair {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} {k : Nat} {tgt : FlipTarget n}
    (h : HonorsFlipPair r k (tgt.toPair hn)) :
    HonorsFlipTarget r k tgt := by
  obtain ⟨first, second, neq⟩ := tgt
  cases second with
  | none =>
    exact ⟨h.1, fun _ hq => by cases hq⟩
  | some q =>
    refine ⟨h.1, fun q' hq' => ?_⟩
    cases hq'
    exact h.2

theorem NextFlipIs.step_of_not_flip {n : Nat} {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} {m : Nat} {i : Fin n} {d : ForkSide}
    (hnext : NextFlipIs r m i d) (hnf : ¬ FlipEventAt r m i) :
    NextFlipIs r (m + 1) i d := by
  intro j ⟨hmj, hfj, hmin⟩
  apply hnext j
  refine ⟨Nat.le_of_succ_le hmj, hfj, ?_⟩
  intro u hmu huj
  by_cases hum : u = m
  · subst hum; exact hnf
  · exact hmin u (by omega) huj

theorem NextFlipIs.carry {n : Nat} {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} {k m : Nat} {i : Fin n} {d : ForkSide}
    (hkm : k ≤ m) (hnext : NextFlipIs r k i d)
    (hno : ∀ u, k ≤ u → u < m → ¬ FlipEventAt r u i) :
    NextFlipIs r m i d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction t with
  | zero => exact hnext
  | succ t ih =>
    rw [← Nat.add_assoc]
    apply (ih (fun u hku hut => hno u hku (by omega))).step_of_not_flip
    exact hno (k + t) (Nat.le_add_right k t) (by omega)

theorem NextFlipIs.at_flip {n : Nat} {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} {m : Nat} {i : Fin n} {d : ForkSide}
    {t : Config U}
    (hnext : NextFlipIs r m i d)
    (he : r.events.get? m = some (⟨i, .internal .flip⟩, t)) :
    (t.1.proc i).first = d := by
  have hfirst : FirstFrom (fun l => FlipEventAt r l i) m m :=
    ⟨le_rfl, ⟨t, he⟩, fun _ h1 h2 => (Nat.not_lt.mpr h1 h2).elim⟩
  obtain ⟨t', he', hd⟩ := hnext m hfirst
  rw [he] at he'
  injection he' with hpair
  cases hpair
  exact hd

/-! ### 2. Reachable Invariants, Local/Fork Framing, and Single-Step Eliminators -/

section StepAndFrame

variable {n : Nat} {U : Collection (sig n)}

theorem procState_eq {p : ProcState} {pc : PC} {d : ForkSide}
    (h1 : p.pc = pc) (h2 : p.first = d) : p = ⟨pc, d⟩ := by
  cases p
  cases h1
  cases h2
  rfl

theorem processOp_eq_true_iff_isControlledOp {i : Fin n} (op : Op (ports (sig n)) i) :
    processOp op = true ↔ IsControlledOp op := by
  cases op with
  | port d _ => cases d <;> simp [processOp, IsControlledOp]
  | internal _ => simp [processOp, IsControlledOp]
  | access _ _ => simp [processOp, IsControlledOp]
  | user _ => simp [processOp, IsControlledOp]

theorem owned_iff_controlled {i : Fin n} {a : Label (sig n)} :
    Owned i a ↔ a.1 = i ∧ IsControlledOp a.2 := by
  rcases a with ⟨j, op⟩
  simp [Owned, processOp_eq_true_iff_isControlledOp]

theorem stateAt_succ_of_none {r : Path (Config U) (Label (sig n))} {k : Nat}
    (he : r.events.get? k = none) :
    r.stateAt (k + 1) = r.stateAt k := by
  simp [Path.stateAt, he]

theorem regionAgree_step {s t : Config U} {a : Label (sig n)}
    (hreg : ∀ j : Fin n, regionAt U s j = expectedRegion (s.1.proc j).pc)
    (hstep : (closed (machine n) U).step s a t) :
    ∀ j : Fin n, regionAt U t j = expectedRegion (t.1.proc j).pc := by
  intro j
  rcases a with ⟨i, op⟩
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        rcases closed_step_port_input_iff.mp hstep with ⟨hport, _, _, hsend, _⟩
        cases b with
        | tryEntry =>
          rcases U.sends hsend with ⟨hsrc, hdst⟩
          have hrem : (s.1.proc j).pc = .rem :=
            (expectedRegion_eq_remainder_iff _).mp ((hreg j).symm.trans hsrc)
          have hq : t.1.proc j = { s.1.proc j with pc := .flip } := by
            simpa [machine, portStep, hrem] using hport
          rw [hq]
          exact hdst
        | release =>
          rcases U.sends hsend with ⟨hsrc, hdst⟩
          have hcrit : (s.1.proc j).pc = .crit :=
            (expectedRegion_eq_critical_iff _).mp ((hreg j).symm.trans hsrc)
          have hq : t.1.proc j = { s.1.proc j with pc := .resetRight } := by
            simpa [machine, portStep, hcrit] using hport
          rw [hq]
          exact hdst
      | output =>
        rcases closed_step_port_output_iff.mp hstep with ⟨hport, _, _, hrecv, _⟩
        cases b with
        | grant =>
          rcases hport with ⟨_, hq⟩
          rw [hq]
          exact U.receives hrecv
        | done =>
          rcases hport with ⟨_, hq⟩
          rw [hq]
          exact U.receives hrecv
    | internal lop =>
      cases lop
      rcases closed_step_internal_iff.mp hstep with ⟨⟨hpc, hdir⟩, _, _, huj, _⟩
      have hrg : regionAt U t j = regionAt U s j := congrArg U.region huj
      rw [hrg, hreg j, hpc]
      rcases hdir with hq | hq <;> rw [hq] <;> rfl
    | access x acc =>
      rcases acc with ⟨_, ⟨side, _, fop⟩⟩
      rcases closed_step_access_iff.mp hstep with ⟨_, hout, _, _, huj, _⟩
      have hrg : regionAt U t j = regionAt U s j := congrArg U.region huj
      rw [hrg, hreg j]
      cases fop with
      | pollFirst =>
        rcases hout with ⟨hpc, _, hbranch⟩
        cases hv : s.1.heap x
        · simp [hv] at hbranch
          rw [hbranch.1, hpc]; rfl
        · simp [hv] at hbranch
          rw [hbranch.1]
      | checkSecond =>
        rcases hout with ⟨hpc, _, hbranch⟩
        cases hv : s.1.heap x <;> simp [hv] at hbranch <;> rw [hpc, hbranch.1] <;> rfl
      | dropFirst =>
        rcases hout with ⟨hpc, _, hq, _⟩
        rw [hpc, hq]; rfl
      | reset =>
        cases side with
        | right =>
          rcases hout with ⟨hpc, hq, _⟩
          rw [hpc, hq]; rfl
        | left =>
          rcases hout with ⟨hpc, hq, _⟩
          rw [hpc, hq]; rfl
    | user a' =>
      rcases closed_step_user_iff.mp hstep with ⟨hpj, _, _, hint, _⟩
      rw [hpj, ← hreg j]
      exact U.silent hint
  · rw [closed_step_region_ne hstep hji, closed_step_proc_ne hstep hji]
    exact hreg j

theorem fullInvariant_init {s : Config U}
    (hinit : (closed (machine n) U).initial s) :
    FullInvariant U s := by
  refine ⟨machineInvariant_init hinit, fun i => ?_⟩
  rcases closed_initial_iff.mp hinit with ⟨⟨hproc, _⟩, huser⟩
  rw [hproc i]
  exact U.remainder (huser i)

theorem fullInvariant_step (hn : 2 ≤ n) {s t : Config U} {a : Label (sig n)}
    (hinv : FullInvariant U s)
    (hstep : (closed (machine n) U).step s a t) :
    FullInvariant U t :=
  ⟨machineInvariant_step hn hinv.machineInv hstep, regionAgree_step hinv.regionAgree hstep⟩

theorem fullInvariant_ge (hn : 2 ≤ n) {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} (hkm : k ≤ m) (hinv : FullInvariant U (r.stateAt k)) :
    FullInvariant U (r.stateAt m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => exact hinv
  | succ d ih =>
    rw [← Nat.add_assoc]
    cases he : r.events.get? (k + d) with
    | none =>
      rw [stateAt_succ_of_none he]
      exact ih
    | some e =>
      rcases e with ⟨a, t⟩
      rw [Path.poststate he]
      exact fullInvariant_step hn ih (hlegal (k + d) a t he)

theorem TimedRun.fullInvariant_at {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}
    (hn : 2 ≤ n) (hrun : TimedRun P r time ℓ) (k : Nat) :
    FullInvariant U (r.stateAt k) :=
  fullInvariant_ge hn hrun.legal (Nat.zero_le k) (fullInvariant_init hrun.init)

/-- Local-phase framing: an active process without an owned action keeps its exact
local state across a boundary step. -/
theorem proc_eq_succ_of_not_owned {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {m : Nat} {i : Fin n}
    (hact : activePC ((r.stateAt m).1.proc i).pc)
    (hno : ¬ r.EventAt (Owned i) m) :
    (r.stateAt (m + 1)).1.proc i = (r.stateAt m).1.proc i := by
  cases he : r.events.get? m with
  | none =>
    rw [stateAt_succ_of_none he]
  | some e =>
    rcases e with ⟨a, t⟩
    rw [Path.poststate he]
    refine proc_eq_of_non_controlled_step hact (hlegal m a t he) ?_
    intro hctrl
    exact hno ⟨a, t, he, owned_iff_controlled.mpr hctrl⟩

theorem proc_eq_on_interval {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} {i : Fin n}
    (hact : activePC ((r.stateAt k).1.proc i).pc)
    (hno : ∀ u, k ≤ u → u < m → ¬ r.EventAt (Owned i) u) :
    ∀ u, k ≤ u → u ≤ m → (r.stateAt u).1.proc i = (r.stateAt k).1.proc i := by
  intro u hku hum
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hku
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' : (r.stateAt (k + d)).1.proc i = (r.stateAt k).1.proc i := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    have hact' : activePC ((r.stateAt (k + d)).1.proc i).pc := by rw [ih']; exact hact
    have hno' : ¬ r.EventAt (Owned i) (k + d) := hno (k + d) (Nat.le_add_right k d) (by omega)
    exact (proc_eq_succ_of_not_owned hlegal hact' hno').trans ih'

/-- Shared-fork framing: any step taken by a process other than `i` and
`sideNeighbor i side` leaves `sideFork i side` untouched. -/
theorem heap_eq_of_non_incident_step {s t : Config U} {a : Label (sig n)}
    {i : Fin n} {side : ForkSide}
    (hstep : (closed (machine n) U).step s a t)
    (hne₁ : a.1 ≠ i) (hne₂ : a.1 ≠ sideNeighbor i side) :
    t.1.heap (sideFork i side) = s.1.heap (sideFork i side) := by
  rcases a with ⟨j, op⟩
  simp only at hne₁ hne₂
  cases op with
  | port d _ =>
    cases d with
    | input => rw [(closed_step_port_input_iff.mp hstep).2.1]
    | output => rw [(closed_step_port_output_iff.mp hstep).2.1]
  | internal _ => rw [(closed_step_internal_iff.mp hstep).2.1]
  | user _ => rw [(closed_step_user_iff.mp hstep).2.1]
  | access x acc =>
    have hheap_ne := (closed_step_access_iff.mp hstep).2.2.1
    apply hheap_ne
    intro hfx
    have hmem : sideFork i side ∈ dpNeeds n j := by rw [hfx]; exact acc.1
    exact hne₂ (other_incident_eq_sideNeighbor hmem hne₁)

/-- Shared-fork framing over a path interval: when neither incident process takes an
owned step on `[k, m)`, the Boolean cell `sideFork i side` is unchanged. -/
theorem heap_sideFork_eq_on_interval {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} (hkm : k ≤ m) {i : Fin n} {side : ForkSide}
    (hno₁ : ∀ u, k ≤ u → u < m → ¬ r.EventAt (Owned i) u)
    (hno₂ : ∀ u, k ≤ u → u < m → ¬ r.EventAt (Owned (sideNeighbor i side)) u) :
    (r.stateAt m).1.heap (sideFork i side) = (r.stateAt k).1.heap (sideFork i side) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' := ih (Nat.le_add_right k d)
      (fun u h1 h2 => hno₁ u h1 (by omega))
      (fun u h1 h2 => hno₂ u h1 (by omega))
    rw [← Nat.add_assoc]
    cases he : r.events.get? (k + d) with
    | none =>
      rw [stateAt_succ_of_none he, ih']
    | some e =>
      rcases e with ⟨⟨j, op⟩, t⟩
      rw [Path.poststate he]
      have hstep := hlegal (k + d) ⟨j, op⟩ t he
      cases op with
      | port dir _ =>
        cases dir with
        | input => rw [(closed_step_port_input_iff.mp hstep).2.1, ih']
        | output => rw [(closed_step_port_output_iff.mp hstep).2.1, ih']
      | internal _ => rw [(closed_step_internal_iff.mp hstep).2.1, ih']
      | user _ => rw [(closed_step_user_iff.mp hstep).2.1, ih']
      | access x acc =>
        have hne₁ : j ≠ i := by
          intro hji
          exact hno₁ (k + d) (Nat.le_add_right k d) (by omega)
            ⟨⟨j, .access x acc⟩, t, he, hji, rfl⟩
        have hne₂ : j ≠ sideNeighbor i side := by
          intro hjn
          exact hno₂ (k + d) (Nat.le_add_right k d) (by omega)
            ⟨⟨j, .access x acc⟩, t, he, hjn, rfl⟩
        rw [heap_eq_of_non_incident_step hstep hne₁ hne₂, ih']

/-- First owned step of an active process `i` from boundary `k`, completing within `ℓ`
and preserving `i`'s local state up to the event. -/
theorem first_owned_within {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}
    (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n}
    (hinv : FullInvariant U (r.stateAt k))
    (hact : activePC ((r.stateAt k).1.proc i).pc) :
    ∃ e op t,
      FirstFrom (fun u => r.EventAt (Owned i) u) k e ∧
      time (e + 1) ≤ time k + ℓ.val ∧
      (∀ u, k ≤ u → u ≤ e → (r.stateAt u).1.proc i = (r.stateAt k).1.proc i) ∧
      r.events.get? e = some (⟨i, op⟩, t) ∧
      IsControlledOp op ∧
      (closed (machine n) U).step (r.stateAt e) ⟨i, op⟩ t ∧
      r.stateAt (e + 1) = t := by
  classical
  have hact_reg : Active (At r k i) := by
    change Active (regionAt U (r.stateAt k) i)
    rw [hinv.regionAgree i, active_expectedRegion_iff]
    exact hact
  obtain ⟨e₀, hke₀, hown₀, hte₀⟩ := hexec.timing.2 k i hact_reg
  have hex : ∃ d, r.EventAt (Owned i) (k + d) :=
    ⟨e₀ - k, by rwa [Nat.add_sub_cancel' hke₀]⟩
  let d := Nat.find hex
  have hfirst : FirstFrom (fun u => r.EventAt (Owned i) u) k (k + d) := by
    refine ⟨Nat.le_add_right k d, Nat.find_spec hex, ?_⟩
    intro u hku hukd
    have hnot : ¬ r.EventAt (Owned i) (k + (u - k)) := Nat.find_min hex (by omega)
    rwa [Nat.add_sub_cancel' hku] at hnot
  have hdle : d ≤ e₀ - k := Nat.find_min' hex (by rwa [Nat.add_sub_cancel' hke₀])
  have hele : k + d ≤ e₀ := by omega
  have htime : time (k + d + 1) ≤ time k + ℓ.val :=
    le_trans (hexec.time_mono (Nat.add_le_add_right hele 1)) hte₀
  have hstay := proc_eq_on_interval hexec.legal hact hfirst.2.2
  obtain ⟨⟨j, op⟩, t, he, hown⟩ := hfirst.2.1
  rcases owned_iff_controlled.mp hown with ⟨hji, hctrl⟩
  simp only at hji
  subst hji
  exact ⟨k + d, op, t, hfirst, htime, hstay, he, hctrl,
    hexec.legal (k + d) ⟨j, op⟩ t he, Path.poststate he⟩

/-- First owned step of either of two active processes `i` or `j` from boundary `k`,
completing within `ℓ` and preserving both local states up to the event. -/
theorem first_owned_either_within {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}
    (hexec : TimedExec P r time ℓ)
    {k : Nat} {i j : Fin n}
    (hinv : FullInvariant U (r.stateAt k))
    (hacti : activePC ((r.stateAt k).1.proc i).pc)
    (hactj : activePC ((r.stateAt k).1.proc j).pc) :
    ∃ e,
      FirstFrom (fun u => r.EventAt (Owned i) u ∨ r.EventAt (Owned j) u) k e ∧
      time (e + 1) ≤ time k + ℓ.val ∧
      (∀ u, k ≤ u → u ≤ e →
        (r.stateAt u).1.proc i = (r.stateAt k).1.proc i ∧
        (r.stateAt u).1.proc j = (r.stateAt k).1.proc j) := by
  classical
  have hacti_reg : Active (At r k i) := by
    change Active (regionAt U (r.stateAt k) i)
    rw [hinv.regionAgree i, active_expectedRegion_iff]
    exact hacti
  obtain ⟨e₀, hke₀, hown₀, hte₀⟩ := hexec.timing.2 k i hacti_reg
  have hex : ∃ d, r.EventAt (Owned i) (k + d) ∨ r.EventAt (Owned j) (k + d) :=
    ⟨e₀ - k, .inl (by rwa [Nat.add_sub_cancel' hke₀])⟩
  let d := Nat.find hex
  have hfirst : FirstFrom (fun u => r.EventAt (Owned i) u ∨ r.EventAt (Owned j) u) k (k + d) := by
    refine ⟨Nat.le_add_right k d, Nat.find_spec hex, ?_⟩
    intro u hku hukd
    have hnot : ¬ (r.EventAt (Owned i) (k + (u - k)) ∨ r.EventAt (Owned j) (k + (u - k))) :=
      Nat.find_min hex (by omega)
    rwa [Nat.add_sub_cancel' hku] at hnot
  have hdle : d ≤ e₀ - k := Nat.find_min' hex (.inl (by rwa [Nat.add_sub_cancel' hke₀]))
  have hele : k + d ≤ e₀ := by omega
  have htime : time (k + d + 1) ≤ time k + ℓ.val :=
    le_trans (hexec.time_mono (Nat.add_le_add_right hele 1)) hte₀
  have hstayi := proc_eq_on_interval hexec.legal hacti
    (fun u h1 h2 h => hfirst.2.2 u h1 h2 (.inl h))
  have hstayj := proc_eq_on_interval hexec.legal hactj
    (fun u h1 h2 h => hfirst.2.2 u h1 h2 (.inr h))
  exact ⟨k + d, hfirst, htime, fun u h1 h2 => ⟨hstayi u h1 h2, hstayj u h1 h2⟩⟩

theorem not_flip_of_pc_ne_flip {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {m : Nat} {i : Fin n} (hne : ((r.stateAt m).1.proc i).pc ≠ .flip) :
    ¬ FlipEventAt r m i := by
  rintro ⟨t, he⟩
  have hfl : ((r.stateAt m).1.proc i).pc = .flip :=
    (closed_step_internal_iff.mp (hlegal m _ t he)).1.1
  exact hne hfl

theorem not_flip_of_not_owned {r : Path (Config U) (Label (sig n))}
    {m : Nat} {i : Fin n} (hno : ¬ r.EventAt (Owned i) m) :
    ¬ FlipEventAt r m i := by
  rintro ⟨t, he⟩
  exact hno ⟨⟨i, .internal .flip⟩, t, he, owned_iff_controlled.mpr ⟨rfl, trivial⟩⟩

/-! #### Single-Step Controlled Eliminators by PC -/

theorem controlled_step_of_flip {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .flip) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    op = .internal .flip ∧
      (t.1.proc i = ⟨.wait, .right⟩ ∨ t.1.proc i = ⟨.wait, .left⟩) ∧
      t.1.heap = s.1.heap := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => have h := hport.1; rw [hpc] at h; cases h
      | done => have h := hport.1; rw [hpc] at h; cases h
  | internal lop =>
    cases lop
    rcases closed_step_internal_iff.mp hstep with ⟨⟨_, hdir⟩, hheap, _, _, _⟩
    exact ⟨rfl, hdir, hheap⟩
  | access x acc =>
    rcases acc with ⟨_, ⟨side, _, fop⟩⟩
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst => have h := hout.1; rw [hpc] at h; cases h
    | checkSecond => have h := hout.1; rw [hpc] at h; cases h
    | dropFirst => have h := hout.1; rw [hpc] at h; cases h
    | reset => cases side <;> (have h := hout.1; rw [hpc] at h; cases h)
  | user _ => exact hctrl.elim

theorem controlled_step_of_wait {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .wait) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    (s.1.heap (sideFork i (s.1.proc i).first) = false →
      t.1.proc i = { s.1.proc i with pc := .second } ∧
        t.1.heap (sideFork i (s.1.proc i).first) = true) ∧
    (s.1.heap (sideFork i (s.1.proc i).first) = true →
      t.1.proc i = s.1.proc i ∧ t.1.heap (sideFork i (s.1.proc i).first) = true) := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => have h := hport.1; rw [hpc] at h; cases h
      | done => have h := hport.1; rw [hpc] at h; cases h
  | internal lop =>
    cases lop
    have h := (closed_step_internal_iff.mp hstep).1.1; rw [hpc] at h; cases h
  | access x acc =>
    rcases acc with ⟨_, ⟨side, hx, fop⟩⟩
    subst hx
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst =>
      rcases hout with ⟨_, hfirst, hbranch⟩
      rw [hfirst]
      constructor
      · intro hfree; simpa [hfree] using hbranch
      · intro hbusy; simpa [hbusy] using hbranch
    | checkSecond => have h := hout.1; rw [hpc] at h; cases h
    | dropFirst => have h := hout.1; rw [hpc] at h; cases h
    | reset => cases side <;> (have h := hout.1; rw [hpc] at h; cases h)
  | user _ => exact hctrl.elim

theorem controlled_step_of_second {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .second) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    (s.1.heap (sideFork i (oppSide (s.1.proc i).first)) = false →
      t.1.proc i = { s.1.proc i with pc := .leaveTry }) ∧
    (s.1.heap (sideFork i (oppSide (s.1.proc i).first)) = true →
      t.1.proc i = { s.1.proc i with pc := .drop }) := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => have h := hport.1; rw [hpc] at h; cases h
      | done => have h := hport.1; rw [hpc] at h; cases h
  | internal lop =>
    cases lop
    have h := (closed_step_internal_iff.mp hstep).1.1; rw [hpc] at h; cases h
  | access x acc =>
    rcases acc with ⟨_, ⟨side, hx, fop⟩⟩
    subst hx
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst => have h := hout.1; rw [hpc] at h; cases h
    | checkSecond =>
      rcases hout with ⟨_, hside, hbranch⟩
      rw [hside]
      constructor
      · intro hfree; exact (show _ ∧ _ from by simpa [hfree] using hbranch).1
      · intro hbusy; exact (show _ ∧ _ from by simpa [hbusy] using hbranch).1
    | dropFirst => have h := hout.1; rw [hpc] at h; cases h
    | reset => cases side <;> (have h := hout.1; rw [hpc] at h; cases h)
  | user _ => exact hctrl.elim

theorem controlled_step_of_drop {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .drop) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    t.1.proc i = { s.1.proc i with pc := .flip } ∧
      t.1.heap (sideFork i (s.1.proc i).first) = false := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => have h := hport.1; rw [hpc] at h; cases h
      | done => have h := hport.1; rw [hpc] at h; cases h
  | internal lop =>
    cases lop
    have h := (closed_step_internal_iff.mp hstep).1.1; rw [hpc] at h; cases h
  | access x acc =>
    rcases acc with ⟨_, ⟨side, hx, fop⟩⟩
    subst hx
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst => have h := hout.1; rw [hpc] at h; cases h
    | checkSecond => have h := hout.1; rw [hpc] at h; cases h
    | dropFirst =>
      rcases hout with ⟨_, hfirst, hq, hw⟩
      rw [hfirst]
      exact ⟨hq, hw⟩
    | reset => cases side <;> (have h := hout.1; rw [hpc] at h; cases h)
  | user _ => exact hctrl.elim

theorem controlled_step_of_leaveTry {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .leaveTry) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    op = .port .output .grant ∧ t.1.proc i = { s.1.proc i with pc := .crit } := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => exact ⟨rfl, hport.2⟩
      | done => have h := hport.1; rw [hpc] at h; cases h
  | internal lop =>
    cases lop
    have h := (closed_step_internal_iff.mp hstep).1.1; rw [hpc] at h; cases h
  | access x acc =>
    rcases acc with ⟨_, ⟨side, _, fop⟩⟩
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst => have h := hout.1; rw [hpc] at h; cases h
    | checkSecond => have h := hout.1; rw [hpc] at h; cases h
    | dropFirst => have h := hout.1; rw [hpc] at h; cases h
    | reset => cases side <;> (have h := hout.1; rw [hpc] at h; cases h)
  | user _ => exact hctrl.elim

theorem controlled_step_of_resetRight {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .resetRight) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    t.1.proc i = { s.1.proc i with pc := .resetLeft } := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => have h := hport.1; rw [hpc] at h; cases h
      | done => have h := hport.1; rw [hpc] at h; cases h
  | internal lop =>
    cases lop
    have h := (closed_step_internal_iff.mp hstep).1.1; rw [hpc] at h; cases h
  | access x acc =>
    rcases acc with ⟨_, ⟨side, _, fop⟩⟩
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst => have h := hout.1; rw [hpc] at h; cases h
    | checkSecond => have h := hout.1; rw [hpc] at h; cases h
    | dropFirst => have h := hout.1; rw [hpc] at h; cases h
    | reset =>
      cases side with
      | right => exact hout.2.1
      | left => have h := hout.1; rw [hpc] at h; cases h
  | user _ => exact hctrl.elim

theorem controlled_step_of_resetLeft {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .resetLeft) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    t.1.proc i = { s.1.proc i with pc := .leaveExit } := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => have h := hport.1; rw [hpc] at h; cases h
      | done => have h := hport.1; rw [hpc] at h; cases h
  | internal lop =>
    cases lop
    have h := (closed_step_internal_iff.mp hstep).1.1; rw [hpc] at h; cases h
  | access x acc =>
    rcases acc with ⟨_, ⟨side, _, fop⟩⟩
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst => have h := hout.1; rw [hpc] at h; cases h
    | checkSecond => have h := hout.1; rw [hpc] at h; cases h
    | dropFirst => have h := hout.1; rw [hpc] at h; cases h
    | reset =>
      cases side with
      | right => have h := hout.1; rw [hpc] at h; cases h
      | left => exact hout.2.1
  | user _ => exact hctrl.elim

theorem controlled_step_of_leaveExit {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hpc : (s.1.proc i).pc = .leaveExit) (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    op = .port .output .done ∧ t.1.proc i = { s.1.proc i with pc := .rem } := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => have h := hport.1; rw [hpc] at h; cases h
      | done => exact ⟨rfl, hport.2⟩
  | internal lop =>
    cases lop
    have h := (closed_step_internal_iff.mp hstep).1.1; rw [hpc] at h; cases h
  | access x acc =>
    rcases acc with ⟨_, ⟨side, _, fop⟩⟩
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst => have h := hout.1; rw [hpc] at h; cases h
    | checkSecond => have h := hout.1; rw [hpc] at h; cases h
    | dropFirst => have h := hout.1; rw [hpc] at h; cases h
    | reset => cases side <;> (have h := hout.1; rw [hpc] at h; cases h)
  | user _ => exact hctrl.elim

end StepAndFrame

/-! ### 3. Configuration Milestones and the Parametrized `SafeAway` Invariant -/

/-- Some user is in the critical region `C`. -/
def InC {n : Nat} (U : Collection (sig n)) (s : Config U) : Prop :=
  ∃ i : Fin n, regionAt U s i = .critical

/-- Some user is in the trying region `T`. -/
def InT {n : Nat} (U : Collection (sig n)) (s : Config U) : Prop :=
  ∃ i : Fin n, regionAt U s i = .trying

/-- Every user is in `remainder` or `trying` (`RT`). -/
def AllRT {n : Nat} (U : Collection (sig n)) (s : Config U) : Prop :=
  ∀ i : Fin n, regionAt U s i = .remainder ∨ regionAt U s i = .trying

/-- Some philosopher is in `flip` (`F`). -/
def HasFlip {n : Nat} {U : Collection (sig n)} (s : Config U) : Prop :=
  ∃ i : Fin n, (s.1.proc i).pc = .flip

/-- Some philosopher is in `leaveTry` (`L`, holding both forks). -/
def HasLeaveTry {n : Nat} {U : Collection (sig n)} (s : Config U) : Prop :=
  ∃ i : Fin n, (s.1.proc i).pc = .leaveTry

/-- A neighbor `p` is eligible away from its `oppSide away` fork:
it is in `R`/`F`, or in `W`/`S`/`D` directed `away`. -/
def EligibleAway (p : ProcState) (away : ForkSide) : Prop :=
  p.pc = .rem ∨ p.pc = .flip ∨
    ((p.pc = .wait ∨ p.pc = .second ∨ p.pc = .drop) ∧ p.first = away)

/-- Good pair `(i, d)` (Lynch §11.4): `i` is in `W` or `S` with chosen first
direction `d`, and the neighbor sharing `i`'s second fork `sideFork i (oppSide d)`
is in `R`/`F` or in `W`/`S`/`D` directed away from that shared fork. -/
def GoodPairAt {n : Nat} {U : Collection (sig n)} (s : Config U)
    (i : Fin n) (d : ForkSide) : Prop :=
  ((s.1.proc i).pc = .wait ∨ (s.1.proc i).pc = .second) ∧
    (s.1.proc i).first = d ∧
    EligibleAway (s.1.proc (sideNeighbor i (oppSide d))) (oppSide d)

/-- Existence of a good pair in configuration `s`. -/
def GoodPair {n : Nat} {U : Collection (sig n)} (s : Config U) : Prop :=
  ∃ i d, GoodPairAt s i d

/-- Inductive path invariant for a neighbor `j` oriented `away` from its
`oppSide away` shared fork: while `j` is in `R`/`F`/`⟨D, away⟩` its unused next
flip points `away`; once in `⟨W, away⟩`/`⟨S, away⟩`, no further flip promise is
needed as long as the other incident process does not hold the shared fork. -/
def SafeAway {n : Nat} {U : Collection (sig n)}
    (r : Path (Config U) (Label (sig n))) (m : Nat) (j : Fin n) (away : ForkSide) : Prop :=
  let p := (r.stateAt m).1.proc j
  ((p.pc = .rem ∨ p.pc = .flip ∨ (p.pc = .drop ∧ p.first = away)) ∧ NextFlipIs r m j away) ∨
  ((p.pc = .wait ∨ p.pc = .second) ∧ p.first = away)

section MilestoneLemmas

variable {n : Nat} {U : Collection (sig n)}

theorem inC_iff_exists_crit {s : Config U} (hinv : FullInvariant U s) :
    InC U s ↔ ∃ i : Fin n, (s.1.proc i).pc = .crit := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (expectedRegion_eq_critical_iff _).mp ((hinv.regionAgree i).symm.trans hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (hinv.regionAgree i).trans ((expectedRegion_eq_critical_iff _).mpr hi)⟩

theorem inT_iff_exists_isTrying {s : Config U} (hinv : FullInvariant U s) :
    InT U s ↔ ∃ i : Fin n, isTrying (s.1.proc i) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (expectedRegion_eq_trying_iff _).mp ((hinv.regionAgree i).symm.trans hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (hinv.regionAgree i).trans ((expectedRegion_eq_trying_iff _).mpr hi)⟩

theorem not_isExiting_of_allRT {s : Config U} (hinv : FullInvariant U s)
    (hRT : AllRT U s) (i : Fin n) : ¬ isExiting (s.1.proc i) := by
  intro hex
  have hreg : regionAt U s i = .exit :=
    (hinv.regionAgree i).trans ((expectedRegion_eq_exit_iff _).mpr hex)
  rcases hRT i with h | h <;> rw [hreg] at h <;> cases h

theorem not_inC_of_allRT {s : Config U} (hRT : AllRT U s) : ¬ InC U s := by
  rintro ⟨i, hi⟩
  rcases hRT i with h | h <;> rw [hi] at h <;> cases h

theorem not_isExiting_step_of_not_inC {s t : Config U} {a : Label (sig n)} {j : Fin n}
    (hinv : FullInvariant U s)
    (hstep : (closed (machine n) U).step s a t)
    (hnoC : ¬ InC U s) (hnoE : ¬ isExiting (s.1.proc j)) :
    ¬ isExiting (t.1.proc j) := by
  rcases a with ⟨i, op⟩
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hport := (closed_step_port_input_iff.mp hstep).1
        cases b with
        | tryEntry =>
          by_cases hrem : (s.1.proc j).pc = .rem
          · have hq : t.1.proc j = { s.1.proc j with pc := .flip } := by
              simpa [machine, portStep, hrem] using hport
            simp [isExiting, hq]
          · have hq : t.1.proc j = s.1.proc j := by
              simpa [machine, portStep, hrem] using hport
            rw [hq]; exact hnoE
        | release =>
          have hncrit : (s.1.proc j).pc ≠ .crit := fun hcrit =>
            hnoC ((inC_iff_exists_crit hinv).mpr ⟨j, hcrit⟩)
          have hq : t.1.proc j = s.1.proc j := by
            simpa [machine, portStep, hncrit] using hport
          rw [hq]; exact hnoE
      | output =>
        have hport := (closed_step_port_output_iff.mp hstep).1
        cases b with
        | grant => simp [isExiting, hport.2]
        | done => simp [isExiting, hport.2]
    | internal lop =>
      cases lop
      rcases (closed_step_internal_iff.mp hstep).1.2 with hq | hq <;> simp [isExiting, hq]
    | access x acc =>
      rcases acc with ⟨_, ⟨side, _, fop⟩⟩
      have hout := (closed_step_access_iff.mp hstep).2.1
      cases fop with
      | pollFirst =>
        rcases hout with ⟨hpc, _, hbranch⟩
        cases hv : s.1.heap x
        · have hq : t.1.proc j = { s.1.proc j with pc := .second } := by
            exact (show _ ∧ _ from by simpa [hv] using hbranch).1
          simp [isExiting, hq]
        · have hq : t.1.proc j = s.1.proc j := by
            exact (show _ ∧ _ from by simpa [hv] using hbranch).1
          rw [hq]; exact hnoE
      | checkSecond =>
        rcases hout with ⟨_, _, hbranch⟩
        cases hv : s.1.heap x
        · have hq : t.1.proc j = { s.1.proc j with pc := .leaveTry } := by
            exact (show _ ∧ _ from by simpa [hv] using hbranch).1
          simp [isExiting, hq]
        · have hq : t.1.proc j = { s.1.proc j with pc := .drop } := by
            exact (show _ ∧ _ from by simpa [hv] using hbranch).1
          simp [isExiting, hq]
      | dropFirst =>
        rcases hout with ⟨_, _, hq, _⟩
        simp [isExiting, hq]
      | reset =>
        cases side with
        | right => exact (hnoE (.inl hout.1)).elim
        | left => exact (hnoE (.inr (.inl hout.1))).elim
    | user _ =>
      rw [(closed_step_user_iff.mp hstep).1]
      exact hnoE
  · rw [closed_step_proc_ne hstep hji]
    exact hnoE

theorem not_isExiting_of_no_inC (hn : 2 ≤ n) {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} (hkm : k ≤ m) {j : Fin n}
    (hinv : FullInvariant U (r.stateAt k))
    (hnoE : ¬ isExiting ((r.stateAt k).1.proc j))
    (hnoC : ∀ u, k ≤ u → u < m → ¬ InC U (r.stateAt u)) :
    ¬ isExiting ((r.stateAt m).1.proc j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact hnoE
  | succ d ih =>
    have ih' := ih (Nat.le_add_right k d) (fun u h1 h2 => hnoC u h1 (by omega))
    rw [← Nat.add_assoc]
    cases he : r.events.get? (k + d) with
    | none =>
      rw [stateAt_succ_of_none he]
      exact ih'
    | some e =>
      rcases e with ⟨a, t⟩
      rw [Path.poststate he]
      exact not_isExiting_step_of_not_inC
        (fullInvariant_ge hn hlegal (Nat.le_add_right k d) hinv)
        (hlegal (k + d) a t he)
        (hnoC (k + d) (Nat.le_add_right k d) (by omega))
        ih'

theorem allRT_of_no_inC (hn : 2 ≤ n) {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} (hkm : k ≤ m)
    (hinv : FullInvariant U (r.stateAt k))
    (hRT : AllRT U (r.stateAt k))
    (hnoC : ∀ u, k ≤ u → u ≤ m → ¬ InC U (r.stateAt u)) :
    AllRT U (r.stateAt m) := by
  intro j
  have hinv_m := fullInvariant_ge hn hlegal hkm hinv
  have hnoE : ¬ isExiting ((r.stateAt m).1.proc j) :=
    not_isExiting_of_no_inC hn hlegal hkm hinv
      (not_isExiting_of_allRT hinv hRT j)
      (fun u h1 h2 => hnoC u h1 (Nat.le_of_lt h2))
  cases hreg : regionAt U (r.stateAt m) j with
  | remainder => exact .inl rfl
  | trying => exact .inr rfl
  | critical => exact (hnoC m hkm le_rfl ⟨j, hreg⟩).elim
  | exit =>
    have hex : isExiting ((r.stateAt m).1.proc j) :=
      (expectedRegion_eq_exit_iff _).mp ((hinv_m.regionAgree j).symm.trans hreg)
    exact (hnoE hex).elim

theorem hitsWithin_with_allRT_of_no_inC (hn : 2 ≤ n)
    {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0}
    (hlegal : r.Legal (closed (machine n) U)) (hmono : Monotone time)
    {k : Nat} {B : ℝ≥0} {Q : Config U → Prop}
    (hinv : FullInvariant U (r.stateAt k))
    (hRT : AllRT U (r.stateAt k))
    (hhit : HitsWithin r time k B Q) :
    HitsWithin r time k B (fun s => InC U s ∨ (Q s ∧ AllRT U s)) := by
  classical
  rcases hhit with ⟨m, hkm, hQm, htm⟩
  by_cases hc : ∃ u, k ≤ u ∧ u ≤ m ∧ InC U (r.stateAt u)
  · rcases hc with ⟨u, hku, hum, hCu⟩
    exact ⟨u, hku, .inl hCu, le_trans (hmono hum) htm⟩
  · refine ⟨m, hkm, .inr ⟨hQm, ?_⟩, htm⟩
    exact allRT_of_no_inC hn hlegal hkm hinv hRT fun u hku hum hCu => hc ⟨u, hku, hum, hCu⟩

theorem isTrying_step_of_not_inC (hn : 2 ≤ n) {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hinv : FullInvariant U s)
    (hstep : (closed (machine n) U).step s a t)
    (htry : isTrying (s.1.proc i)) (hnoC : ¬ InC U t) :
    isTrying (t.1.proc i) := by
  by_cases hctrl : a.1 = i ∧ IsControlledOp a.2
  · rcases a with ⟨j, op⟩
    simp only at hctrl
    rcases hctrl with ⟨rfl, hop⟩
    rcases htry with hpc | hpc | hpc | hpc | hpc
    · rcases (controlled_step_of_flip hpc hop hstep).2.1 with hq | hq <;>
        exact .inr (.inl (by simp [hq]))
    · have hwait := controlled_step_of_wait hpc hop hstep
      cases hv : s.1.heap (sideFork j (s.1.proc j).first)
      · exact .inr (.inr (.inl (by simp [(hwait.1 hv).1])))
      · exact .inr (.inl (by rw [(hwait.2 hv).1, hpc]))
    · have hsec := controlled_step_of_second hpc hop hstep
      cases hv : s.1.heap (sideFork j (oppSide (s.1.proc j).first))
      · exact .inr (.inr (.inr (.inr (by simp [hsec.1 hv]))))
      · exact .inr (.inr (.inr (.inl (by simp [hsec.2 hv]))))
    · have hq := (controlled_step_of_drop hpc hop hstep).1
      exact .inl (by simp [hq])
    · have hq := (controlled_step_of_leaveTry hpc hop hstep).2
      have hinv_t := fullInvariant_step hn hinv hstep
      exact (hnoC ((inC_iff_exists_crit hinv_t).mpr ⟨j, by simp [hq]⟩)).elim
  · rw [proc_eq_of_non_controlled_step (activePC_of_isTrying htry) hstep hctrl]
    exact htry

theorem isTrying_of_no_inC (hn : 2 ≤ n) {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} (hkm : k ≤ m) {i : Fin n}
    (hinv : FullInvariant U (r.stateAt k))
    (htry : isTrying ((r.stateAt k).1.proc i))
    (hnoC : ∀ u, k ≤ u → u ≤ m → ¬ InC U (r.stateAt u)) :
    isTrying ((r.stateAt m).1.proc i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact htry
  | succ d ih =>
    have ih' := ih (Nat.le_add_right k d) (fun u h1 h2 => hnoC u h1 (by omega))
    rw [← Nat.add_assoc]
    cases he : r.events.get? (k + d) with
    | none =>
      rw [stateAt_succ_of_none he]
      exact ih'
    | some e =>
      rcases e with ⟨a, t⟩
      have hnoC' : ¬ InC U t := by
        rw [← Path.poststate he]
        exact hnoC (k + d + 1) (by omega) le_rfl
      rw [Path.poststate he]
      exact isTrying_step_of_not_inC hn
        (fullInvariant_ge hn hlegal (Nat.le_add_right k d) hinv)
        (hlegal (k + d) a t he) ih' hnoC'

/-! #### Parametrized `SafeAway` Preservation -/

theorem SafeAway.of_eligible {r : Path (Config U) (Label (sig n))}
    {k : Nat} {j : Fin n} {away : ForkSide}
    (helig : EligibleAway ((r.stateAt k).1.proc j) away)
    (hnext : NextFlipIs r k j away) :
    SafeAway r k j away := by
  rcases helig with h | h | ⟨h | h | h, hfirst⟩
  · exact .inl ⟨.inl h, hnext⟩
  · exact .inl ⟨.inr (.inl h), hnext⟩
  · exact .inr ⟨.inl h, hfirst⟩
  · exact .inr ⟨.inr h, hfirst⟩
  · exact .inl ⟨.inr (.inr ⟨h, hfirst⟩), hnext⟩

theorem SafeAway.eligible {r : Path (Config U) (Label (sig n))}
    {m : Nat} {j : Fin n} {away : ForkSide}
    (hsafe : SafeAway r m j away) :
    EligibleAway ((r.stateAt m).1.proc j) away := by
  rcases hsafe with ⟨h | h | ⟨h, hf⟩, _⟩ | ⟨h | h, hf⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨.inr (.inr h), hf⟩)
  · exact .inr (.inr ⟨.inl h, hf⟩)
  · exact .inr (.inr ⟨.inr (.inl h), hf⟩)

theorem SafeAway.not_holds_shared {r : Path (Config U) (Label (sig n))}
    {m : Nat} {j : Fin n} {away : ForkSide}
    (hsafe : SafeAway r m j away) :
    ¬ HoldsSide (r.stateAt m) j (oppSide away) := by
  rcases hsafe with ⟨h | h | ⟨h, hf⟩, _⟩ | ⟨h | h, hf⟩
  · simp [HoldsSide, holdsSide, h]
  · simp [HoldsSide, holdsSide, h]
  · simp [HoldsSide, holdsSide, h, hf, (oppSide_ne_self away).symm]
  · simp [HoldsSide, holdsSide, h]
  · simp [HoldsSide, holdsSide, h, hf, (oppSide_ne_self away).symm]

/-- One-step preservation of `SafeAway`: as long as the opposite incident neighbor
does not hold the shared fork, `j` either acquires it as its second fork (hitting
`HasLeaveTry`) or maintains `SafeAway`. -/
theorem SafeAway.step (hn : 2 ≤ n) {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {m : Nat} {j : Fin n} {away : ForkSide}
    (hinv : FullInvariant U (r.stateAt m))
    (hsafe : SafeAway r m j away)
    (hother : ¬ HoldsSide (r.stateAt m) (sideNeighbor j (oppSide away)) away) :
    HasLeaveTry (r.stateAt (m + 1)) ∨ SafeAway r (m + 1) j away := by
  cases he : r.events.get? m with
  | none =>
    have hnf : ¬ FlipEventAt r m j := by rintro ⟨t, ht⟩; rw [he] at ht; cases ht
    right
    rcases hsafe with ⟨hpc, hnext⟩ | hws
    · exact .inl ⟨by simpa [stateAt_succ_of_none he] using hpc, hnext.step_of_not_flip hnf⟩
    · exact .inr (by simpa [stateAt_succ_of_none he] using hws)
  | some e =>
    rcases e with ⟨⟨i, op⟩, t⟩
    have hstep := hlegal m ⟨i, op⟩ t he
    by_cases hij : i = j
    · subst hij
      rcases hsafe with ⟨hrem | hfl | ⟨hdr, hf⟩, hnext⟩ | ⟨hw | hsec, hf⟩
      · -- `j` in `.rem`
        have hnf : ¬ FlipEventAt r m i := not_flip_of_pc_ne_flip hlegal (by rw [hrem]; decide)
        have hnext' := hnext.step_of_not_flip hnf
        right
        cases op with
        | port d b =>
          cases d with
          | input =>
            have hport := (closed_step_port_input_iff.mp hstep).1
            cases b with
            | tryEntry =>
              have hq : t.1.proc i = { (r.stateAt m).1.proc i with pc := .flip } := by
                simpa [machine, portStep, hrem] using hport
              exact .inl ⟨.inr (.inl (by rw [Path.poststate he, hq])), hnext'⟩
            | release =>
              have hne : ((r.stateAt m).1.proc i).pc ≠ .crit := by rw [hrem]; decide
              have hq : t.1.proc i = (r.stateAt m).1.proc i := by
                simpa [machine, portStep, hne] using hport
              exact .inl ⟨.inl (by rw [Path.poststate he, hq, hrem]), hnext'⟩
          | output => exact (no_controlled_step_of_inactive (.inl hrem) (by trivial) hstep).elim
        | internal _ => exact (no_controlled_step_of_inactive (.inl hrem) (by trivial) hstep).elim
        | access _ _ => exact (no_controlled_step_of_inactive (.inl hrem) (by trivial) hstep).elim
        | user _ =>
          have hq := (closed_step_user_iff.mp hstep).1
          exact .inl ⟨.inl (by rw [Path.poststate he, hq, hrem]), hnext'⟩
      · -- `j` in `.flip`: consumes `NextFlipIs` on its flip and enters `⟨.wait, away⟩`
        right
        by_cases hctrl : IsControlledOp op
        · rcases controlled_step_of_flip hfl hctrl hstep with ⟨rfl, hdir_or, _⟩
          have hd : (t.1.proc i).first = away := hnext.at_flip he
          have hpc : (t.1.proc i).pc = .wait := by
            rcases hdir_or with hq | hq <;> simp [hq]
          exact .inr ⟨.inl (by rw [Path.poststate he, hpc]), by rw [Path.poststate he, hd]⟩
        · have hnf : ¬ FlipEventAt r m i := by
            rintro ⟨t', ht'⟩
            rw [he] at ht'; injection ht' with hpair
            have hop : op = .internal .flip := by
              have h1 := congrArg Prod.fst hpair
              exact eq_of_heq (Sigma.mk.inj h1).2
            subst hop; exact hctrl trivial
          have hq : t.1.proc i = (r.stateAt m).1.proc i :=
            proc_eq_of_non_controlled_step (by rw [hfl]; simp [activePC]) hstep (fun h => hctrl h.2)
          exact .inl ⟨.inr (.inl (by rw [Path.poststate he, hq, hfl])), hnext.step_of_not_flip hnf⟩
      · -- `j` in `⟨.drop, away⟩`
        have hnf : ¬ FlipEventAt r m i := not_flip_of_pc_ne_flip hlegal (by rw [hdr]; decide)
        have hnext' := hnext.step_of_not_flip hnf
        right
        by_cases hctrl : IsControlledOp op
        · have hq := (controlled_step_of_drop hdr hctrl hstep).1
          exact .inl ⟨.inr (.inl (by rw [Path.poststate he, hq])), hnext'⟩
        · have hq : t.1.proc i = (r.stateAt m).1.proc i :=
            proc_eq_of_non_controlled_step (by rw [hdr]; simp [activePC]) hstep (fun h => hctrl h.2)
          exact .inl ⟨.inr (.inr ⟨by rw [Path.poststate he, hq, hdr],
            by rw [Path.poststate he, hq, hf]⟩), hnext'⟩
      · -- `j` in `⟨.wait, away⟩`
        right
        by_cases hctrl : IsControlledOp op
        · have hwait := controlled_step_of_wait hw hctrl hstep
          cases hv : (r.stateAt m).1.heap (sideFork i ((r.stateAt m).1.proc i).first)
          · have hq := (hwait.1 hv).1
            exact .inr ⟨.inr (by rw [Path.poststate he, hq]), by rw [Path.poststate he, hq, hf]⟩
          · have hq := (hwait.2 hv).1
            exact .inr ⟨.inl (by rw [Path.poststate he, hq, hw]), by rw [Path.poststate he, hq, hf]⟩
        · have hq : t.1.proc i = (r.stateAt m).1.proc i :=
            proc_eq_of_non_controlled_step (by rw [hw]; simp [activePC]) hstep (fun h => hctrl h.2)
          exact .inr ⟨.inl (by rw [Path.poststate he, hq, hw]), by rw [Path.poststate he, hq, hf]⟩
      · -- `j` in `⟨.second, away⟩`: shared fork is free, so controlled step hits `.leaveTry`
        by_cases hctrl : IsControlledOp op
        · have hsec_step := controlled_step_of_second hsec hctrl hstep
          have hfree : (r.stateAt m).1.heap (sideFork i (oppSide away)) = false := by
            rw [hinv.machineInv.heap_free_iff_neither_incident_holds hn i (oppSide away)]
            refine ⟨?_, ?_⟩
            · simp [HoldsSide, holdsSide, hsec, hf, (oppSide_ne_self away).symm]
            · simpa [oppSide_oppSide] using hother
          have hq : t.1.proc i = { (r.stateAt m).1.proc i with pc := .leaveTry } :=
            hsec_step.1 (by rwa [hf])
          left
          exact ⟨i, by rw [Path.poststate he, hq]⟩
        · right
          have hq : t.1.proc i = (r.stateAt m).1.proc i :=
            proc_eq_of_non_controlled_step (by rw [hsec]; simp [activePC]) hstep (fun h => hctrl h.2)
          exact .inr ⟨.inr (by rw [Path.poststate he, hq, hsec]), by rw [Path.poststate he, hq, hf]⟩
    · -- Another process `i ≠ j` acts: `j` is untouched and did not flip
      have hnf : ¬ FlipEventAt r m j := by
        rintro ⟨t', ht'⟩
        rw [he] at ht'; injection ht' with hpair
        have h1 := congrArg (fun p => p.1.1) hpair
        exact hij h1
      have hproc : (r.stateAt (m + 1)).1.proc j = (r.stateAt m).1.proc j := by
        rw [Path.poststate he]
        exact closed_step_proc_ne hstep (Ne.symm hij)
      right
      rcases hsafe with ⟨hpc, hnext⟩ | hws
      · exact .inl ⟨by simpa [hproc] using hpc, hnext.step_of_not_flip hnf⟩
      · exact .inr (by simpa [hproc] using hws)

/-- Interval preservation of `SafeAway` for `sideNeighbor i s` directed `s`:
while `i` never holds `sideFork i s` on `[k, m)`, either `HasLeaveTry` occurs on
`[k, m]` or `SafeAway` holds at `m`. -/
theorem SafeAway.interval (hn : 2 ≤ n) {r : Path (Config U) (Label (sig n))}
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} (hkm : k ≤ m)
    (hinv : FullInvariant U (r.stateAt k))
    {i : Fin n} {s : ForkSide}
    (hsafe : SafeAway r k (sideNeighbor i s) s)
    (hno : ∀ u, k ≤ u → u < m → ¬ HoldsSide (r.stateAt u) i s) :
    (∃ u, k ≤ u ∧ u ≤ m ∧ HasLeaveTry (r.stateAt u)) ∨
      SafeAway r m (sideNeighbor i s) s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact .inr hsafe
  | succ d ih =>
    rcases ih (Nat.le_add_right k d) (fun u h1 h2 => hno u h1 (by omega)) with
      ⟨u, hku, hud, hlt⟩ | hsafe_d
    · exact .inl ⟨u, hku, by omega, hlt⟩
    · rw [← Nat.add_assoc]
      have hother : ¬ HoldsSide (r.stateAt (k + d))
          (sideNeighbor (sideNeighbor i s) (oppSide s)) s := by
        rw [sideNeighbor_oppSide]
        exact hno (k + d) (Nat.le_add_right k d) (by omega)
      rcases hsafe_d.step hn hlegal
        (fullInvariant_ge hn hlegal (Nat.le_add_right k d) hinv) hother with hlt | hsafe'
      · exact .inl ⟨k + d + 1, by omega, le_rfl, hlt⟩
      · exact .inr hsafe'

end MilestoneLemmas

/-! ### 4. Stage 1 — Lemma 11.9 (`3 * ℓ`, Deterministic) -/

section Stage1

variable {n : Nat} {U : Collection (sig n)}
variable {P : TaskPartition (closed (machine n) U)}
variable {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}

private theorem exit_finish_aux (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ) (j : Fin n) :
    ∀ c k, FullInvariant U (r.stateAt k) →
      isExiting ((r.stateAt k).1.proc j) →
      exitStepsRemaining ((r.stateAt k).1.proc j).pc ≤ c →
      ∃ m, k ≤ m ∧ ((r.stateAt m).1.proc j).pc = .rem ∧
        time m ≤ time k + (c : ℝ≥0) * ℓ.val := by
  intro c
  induction c with
  | zero =>
    intro k _ hex hle
    have hpos := exitStepsRemaining_pos hex
    omega
  | succ c ih =>
    intro k hinv hex hle
    obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
      first_owned_within hexec hinv (activePC_of_isExiting hex)
    have hke : k ≤ e := hfirst.1
    have hproc_e : (r.stateAt e).1.proc j = (r.stateAt k).1.proc j :=
      hstay e hfirst.1 le_rfl
    have hex_e : isExiting ((r.stateAt e).1.proc j) := by rw [hproc_e]; exact hex
    rcases exit_controlled_step hex_e hctrl hstep with rfl | ⟨hex', hdec⟩
    · have hq : t.1.proc j = { (r.stateAt e).1.proc j with pc := .rem } :=
        (portStep_done_iff _ _).mp (closed_step_port_output_iff.mp hstep).1 |>.2
      refine ⟨e + 1, by omega, by rw [hpost, hq], ?_⟩
      have h1le : (1 : ℝ≥0) ≤ ((c + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos c
      calc
        time (e + 1) ≤ time k + ℓ.val := hte
        _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
        _ ≤ time k + ((c + 1 : Nat) : ℝ≥0) * ℓ.val :=
          add_le_add_right (mul_le_mul_of_nonneg_right h1le zero_le) _
    · have hinv' : FullInvariant U (r.stateAt (e + 1)) :=
        fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
      have hex'' : isExiting ((r.stateAt (e + 1)).1.proc j) := by rw [hpost]; exact hex'
      have hle' : exitStepsRemaining ((r.stateAt (e + 1)).1.proc j).pc ≤ c := by
        rw [hpost]; rw [hproc_e] at hdec; omega
      obtain ⟨m, hem, hrem, htm⟩ := ih (e + 1) hinv' hex'' hle'
      refine ⟨m, by omega, hrem, ?_⟩
      calc
        time m ≤ time (e + 1) + (c : ℝ≥0) * ℓ.val := htm
        _ ≤ (time k + ℓ.val) + (c : ℝ≥0) * ℓ.val := add_le_add_left hte _
        _ = time k + ((c + 1 : Nat) : ℝ≥0) * ℓ.val := by push_cast; ring

theorem exit_steps_le_three (pc : PC) : exitStepsRemaining pc ≤ 3 := by
  cases pc <;> decide

private theorem exists_max_fin {m : Nat} (k : Nat) (f : Fin m → Nat) :
    ∃ M, k ≤ M ∧ (∀ j, f j ≤ M) ∧ (M = k ∨ ∃ j, M = f j) := by
  induction m with
  | zero => exact ⟨k, le_rfl, fun j => Fin.elim0 j, .inl rfl⟩
  | succ m ih =>
    obtain ⟨M₀, hkM₀, hle, hmem⟩ := ih (fun j : Fin m => f j.castSucc)
    by_cases h : f (Fin.last m) ≤ M₀
    · refine ⟨M₀, hkM₀, fun j => Fin.lastCases h (fun j' => hle j') j, ?_⟩
      rcases hmem with rfl | ⟨j', rfl⟩
      · exact .inl rfl
      · exact .inr ⟨j'.castSucc, rfl⟩
    · have hlt : M₀ ≤ f (Fin.last m) := Nat.le_of_not_ge h
      refine ⟨f (Fin.last m), le_trans hkM₀ hlt,
        fun j => Fin.lastCases le_rfl (fun j' => le_trans (hle j') hlt) j,
        .inr ⟨Fin.last m, rfl⟩⟩

/-- **Stage 1 (Lynch Lemma 11.9, bound `3ℓ`, deterministic)**:
From any reachable `T` boundary, within `3ℓ` the run either enters `C` or reaches
a `T`-state in which every user is in `remainder` or `trying`. -/
theorem lemma_11_9 (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} (hinv : FullInvariant U (r.stateAt k))
    (hT : InT U (r.stateAt k)) :
    HitsWithin r time k (3 * ℓ.val) (fun s => InC U s ∨ (InT U s ∧ AllRT U s)) := by
  classical
  have hex_each : ∀ j : Fin n,
      ∃ m, k ≤ m ∧ time m ≤ time k + 3 * ℓ.val ∧
        (isExiting ((r.stateAt k).1.proc j) → ((r.stateAt m).1.proc j).pc = .rem) := by
    intro j
    by_cases hex : isExiting ((r.stateAt k).1.proc j)
    · obtain ⟨m, hkm, hrem, htm⟩ :=
        exit_finish_aux hn hexec j 3 k hinv hex (exit_steps_le_three _)
      exact ⟨m, hkm, by simpa using htm, fun _ => hrem⟩
    · exact ⟨k, le_rfl, le_self_add, fun h => (hex h).elim⟩
  let f : Fin n → Nat := fun j => Classical.choose (hex_each j)
  have hf : ∀ j, k ≤ f j ∧ time (f j) ≤ time k + 3 * ℓ.val ∧
      (isExiting ((r.stateAt k).1.proc j) → ((r.stateAt (f j)).1.proc j).pc = .rem) :=
    fun j => Classical.choose_spec (hex_each j)
  obtain ⟨M, hkM, hleM, hmemM⟩ := exists_max_fin k f
  have htM : time M ≤ time k + 3 * ℓ.val := by
    rcases hmemM with rfl | ⟨j, rfl⟩
    · exact le_self_add
    · exact (hf j).2.1
  by_cases hc : ∃ u, k ≤ u ∧ u ≤ M ∧ InC U (r.stateAt u)
  · rcases hc with ⟨u, hku, huM, hCu⟩
    exact ⟨u, hku, .inl hCu, le_trans (hexec.time_mono huM) htM⟩
  · have hnoC : ∀ u, k ≤ u → u ≤ M → ¬ InC U (r.stateAt u) :=
      fun u h1 h2 hC => hc ⟨u, h1, h2, hC⟩
    have hinvM := fullInvariant_ge hn hexec.legal hkM hinv
    obtain ⟨i₀, htry₀⟩ := (inT_iff_exists_isTrying hinv).mp hT
    have hTM : InT U (r.stateAt M) :=
      (inT_iff_exists_isTrying hinvM).mpr
        ⟨i₀, isTrying_of_no_inC hn hexec.legal hkM hinv htry₀ hnoC⟩
    have hRTM : AllRT U (r.stateAt M) := by
      intro j
      have hnoEM : ¬ isExiting ((r.stateAt M).1.proc j) := by
        by_cases hex : isExiting ((r.stateAt k).1.proc j)
        · have hrem : ((r.stateAt (f j)).1.proc j).pc = .rem := (hf j).2.2 hex
          have hnoE_fj : ¬ isExiting ((r.stateAt (f j)).1.proc j) := by
            simp [isExiting, hrem]
          exact not_isExiting_of_no_inC hn hexec.legal (hleM j)
            (fullInvariant_ge hn hexec.legal (hf j).1 hinv) hnoE_fj
            (fun u h1 h2 => hnoC u (le_trans (hf j).1 h1) (Nat.le_of_lt h2))
        · exact not_isExiting_of_no_inC hn hexec.legal hkM hinv hex
            (fun u h1 h2 => hnoC u h1 (Nat.le_of_lt h2))
      cases hreg : regionAt U (r.stateAt M) j with
      | remainder => exact .inl rfl
      | trying => exact .inr rfl
      | critical => exact (hnoC M hkM le_rfl ⟨j, hreg⟩).elim
      | exit =>
        have hexM : isExiting ((r.stateAt M).1.proc j) :=
          (expectedRegion_eq_exit_iff _).mp ((hinvM.regionAgree j).symm.trans hreg)
        exact (hnoEM hexM).elim
    exact ⟨M, hkM, .inr ⟨hTM, hRTM⟩, htM⟩

end Stage1

/-! ### 5. Stage 2 — Lemma 11.10 (`3 * ℓ`, Deterministic) -/

section Stage2

variable {n : Nat} {U : Collection (sig n)}
variable {P : TaskPartition (closed (machine n) U)}
variable {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}

theorem drop_reaches_flip_within (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n}
    (hinv : FullInvariant U (r.stateAt k))
    (hdr : ((r.stateAt k).1.proc i).pc = .drop) :
    HitsWithin r time k (1 * ℓ.val) HasFlip := by
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hdr]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  have hproc_e := hstay e hfirst.1 le_rfl
  have hdr_e : ((r.stateAt e).1.proc i).pc = .drop := by rw [hproc_e, hdr]
  have hq := (controlled_step_of_drop hdr_e hctrl hstep).1
  refine ⟨e + 1, by omega, ⟨i, by rw [hpost, hq]⟩, ?_⟩
  simpa [one_mul] using hte

theorem second_reaches_flip_or_leaveTry_within (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n}
    (hinv : FullInvariant U (r.stateAt k))
    (hsec : ((r.stateAt k).1.proc i).pc = .second) :
    HitsWithin r time k (2 * ℓ.val) (fun s => HasFlip s ∨ HasLeaveTry s) := by
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hsec]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  have hproc_e := hstay e hfirst.1 le_rfl
  have hsec_e : ((r.stateAt e).1.proc i).pc = .second := by rw [hproc_e, hsec]
  have hstep_sec := controlled_step_of_second hsec_e hctrl hstep
  cases hv : (r.stateAt e).1.heap (sideFork i (oppSide ((r.stateAt e).1.proc i).first)) with
  | false =>
    have hq := hstep_sec.1 hv
    refine ⟨e + 1, by omega, .inr ⟨i, by rw [hpost, hq]⟩, ?_⟩
    calc
      time (e + 1) ≤ time k + ℓ.val := hte
      _ ≤ time k + 2 * ℓ.val := by
        have h12 : (1 : ℝ≥0) ≤ 2 := by norm_num
        simpa [one_mul] using add_le_add_right (mul_le_mul_of_nonneg_right h12 zero_le) (time k)
  | true =>
    have hq := hstep_sec.2 hv
    have hdr : ((r.stateAt (e + 1)).1.proc i).pc = .drop := by rw [hpost, hq]
    have hinv' := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
    obtain ⟨m, hem, hfl, htm⟩ := drop_reaches_flip_within hexec hinv' hdr
    refine ⟨m, by omega, .inl hfl, ?_⟩
    calc
      time m ≤ time (e + 1) + 1 * ℓ.val := htm
      _ ≤ (time k + ℓ.val) + 1 * ℓ.val := add_le_add_left hte _
      _ = time k + 2 * ℓ.val := by ring

private def AllRW (s : Config U) : Prop :=
  ∀ j : Fin n, (s.1.proc j).pc = .rem ∨ (s.1.proc j).pc = .wait

private theorem heap_all_false_of_allRW {s : Config U}
    (hinv : MachineInvariant s) (hRW : AllRW s) (f : Fin n) :
    s.1.heap f = false := by
  rw [hinv.heap_eq_false_iff_no_holder]
  intro j hj
  have hnone : HoldsNone s j := (holdsNone_iff _).mpr (by
    rcases hRW j with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h)))
  rcases hj with ⟨hr, _⟩ | ⟨hl, _⟩
  · exact hnone.1 hr
  · exact hnone.2 hl

/-- **Stage 2 (Lynch Lemma 11.10, bound `3ℓ`, deterministic, preserving `AllRT` unless `C`)**:
From any reachable `T ∧ RT` boundary, within `3ℓ` the run either hits `C` or
reaches an `RT`-state in which some philosopher is in `flip` or `leaveTry`. -/
theorem lemma_11_10_with_allRT (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} (hinv : FullInvariant U (r.stateAt k))
    (hT : InT U (r.stateAt k)) (hRT : AllRT U (r.stateAt k)) :
    HitsWithin r time k (3 * ℓ.val)
      (fun s => InC U s ∨ ((HasFlip s ∨ HasLeaveTry s) ∧ AllRT U s)) := by
  classical
  apply hitsWithin_with_allRT_of_no_inC hn hexec.legal hexec.time_mono hinv hRT
  by_cases hfl : HasFlip (r.stateAt k) ∨ HasLeaveTry (r.stateAt k)
  · exact HitsWithin.of_now hfl
  · by_cases hsd : ∃ i : Fin n,
        ((r.stateAt k).1.proc i).pc = .second ∨ ((r.stateAt k).1.proc i).pc = .drop
    · rcases hsd with ⟨i, hsec | hdr⟩
      · exact (second_reaches_flip_or_leaveTry_within hn hexec hinv hsec).mono_bound (by
          have h23 : (2 : ℝ≥0) ≤ 3 := by norm_num
          exact mul_le_mul_of_nonneg_right h23 zero_le)
      · exact ((drop_reaches_flip_within hexec hinv hdr).weaken (fun _ => .inl)).mono_bound (by
          have h13 : (1 : ℝ≥0) ≤ 3 := by norm_num
          exact mul_le_mul_of_nonneg_right h13 zero_le)
    · -- Every philosopher at `k` is in `.rem` or `.wait`, and some `i₀` is in `.wait`
      have hRW_k : AllRW (r.stateAt k) := by
        intro j
        rcases hRT j with hrem | htry
        · exact .inl ((expectedRegion_eq_remainder_iff _).mp
            ((hinv.regionAgree j).symm.trans hrem))
        · have ht := (expectedRegion_eq_trying_iff _).mp
            ((hinv.regionAgree j).symm.trans htry)
          rcases ht with h | h | h | h | h
          · exact (hfl (.inl ⟨j, h⟩)).elim
          · exact .inr h
          · exact (hsd ⟨j, .inl h⟩).elim
          · exact (hsd ⟨j, .inr h⟩).elim
          · exact (hfl (.inr ⟨j, h⟩)).elim
      obtain ⟨i₀, htry₀⟩ := (inT_iff_exists_isTrying hinv).mp hT
      have hwait₀ : ((r.stateAt k).1.proc i₀).pc = .wait := by
        rcases hRW_k i₀ with hrem | hw
        · rcases htry₀ with h | h | h | h | h <;> rw [hrem] at h <;> cases h
        · exact hw
      obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
        first_owned_within hexec hinv (by rw [hwait₀]; simp [activePC])
      have hke : k ≤ e := hfirst.1
      -- `AllRW` cannot hold across all of `[k, e + 1]`
      have hbreaks : ∃ d, ¬ AllRW (r.stateAt (k + d + 1)) := by
        by_contra hall
        have hRW_e : AllRW (r.stateAt e) := by
          by_cases hek : e = k
          · rw [hek]; exact hRW_k
          · have hlt : k < e := Nat.lt_of_le_of_ne hfirst.1 (Ne.symm hek)
            have hnot : ¬ ¬ AllRW (r.stateAt (k + (e - k - 1) + 1)) :=
              fun h => hall ⟨e - k - 1, h⟩
            have heq : k + (e - k - 1) + 1 = e := by omega
            rw [heq] at hnot
            exact Classical.not_not.mp hnot
        have hinv_e := fullInvariant_ge hn hexec.legal hfirst.1 hinv
        have hproc_e := hstay e hfirst.1 le_rfl
        have hw_e : ((r.stateAt e).1.proc i₀).pc = .wait := by rw [hproc_e, hwait₀]
        have hfree := heap_all_false_of_allRW hinv_e.machineInv hRW_e
          (sideFork i₀ ((r.stateAt e).1.proc i₀).first)
        have hq := ((controlled_step_of_wait hw_e hctrl hstep).1 hfree).1
        have hsec_e1 : ((r.stateAt (e + 1)).1.proc i₀).pc = .second := by rw [hpost, hq]
        have hRW_e1 : AllRW (r.stateAt (e + 1)) := by
          have hnot : ¬ ¬ AllRW (r.stateAt (k + (e - k) + 1)) := fun h => hall ⟨e - k, h⟩
          have heq : k + (e - k) + 1 = e + 1 := by omega
          rw [heq] at hnot
          exact Classical.not_not.mp hnot
        rcases hRW_e1 i₀ with h | h <;> rw [hsec_e1] at h <;> cases h
      let d := Nat.find hbreaks
      let m₁ := k + d
      have hnotRW : ¬ AllRW (r.stateAt (m₁ + 1)) := Nat.find_spec hbreaks
      have hRW_m1 : AllRW (r.stateAt m₁) := by
        cases hd : d with
        | zero => simpa [m₁, hd] using hRW_k
        | succ d' =>
          have hmin : ¬ ¬ AllRW (r.stateAt (k + d' + 1)) :=
            Nat.find_min hbreaks (by omega)
          have hRW' : AllRW (r.stateAt (k + d' + 1)) := Classical.not_not.mp hmin
          simpa [m₁, hd, Nat.add_assoc] using hRW'
      -- `m₁ ≤ e` since `AllRW` fails at or before `e + 1`
      have hm1_le_e : m₁ ≤ e := by
        by_contra hgt
        have hlt : e < m₁ := Nat.lt_of_not_ge hgt
        have hd_gt : e - k < d := by omega
        have hRW_e1 : AllRW (r.stateAt (e + 1)) := by
          have hnot := Nat.find_min hbreaks hd_gt
          have heq : k + (e - k) + 1 = e + 1 := by omega
          rw [heq] at hnot
          exact Classical.not_not.mp hnot
        have hRW_e : AllRW (r.stateAt e) := by
          by_cases hek : e = k
          · rw [hek]; exact hRW_k
          · have hlt' : e - k - 1 < d := by omega
            have hnot := Nat.find_min hbreaks hlt'
            have heq : k + (e - k - 1) + 1 = e := by omega
            rw [heq] at hnot
            exact Classical.not_not.mp hnot
        have hinv_e := fullInvariant_ge hn hexec.legal hfirst.1 hinv
        have hproc_e := hstay e hfirst.1 le_rfl
        have hw_e : ((r.stateAt e).1.proc i₀).pc = .wait := by rw [hproc_e, hwait₀]
        have hfree := heap_all_false_of_allRW hinv_e.machineInv hRW_e
          (sideFork i₀ ((r.stateAt e).1.proc i₀).first)
        have hq := ((controlled_step_of_wait hw_e hctrl hstep).1 hfree).1
        have hsec_e1 : ((r.stateAt (e + 1)).1.proc i₀).pc = .second := by rw [hpost, hq]
        rcases hRW_e1 i₀ with h | h <;> rw [hsec_e1] at h <;> cases h
      have htm1 : time (m₁ + 1) ≤ time k + ℓ.val :=
        le_trans (hexec.time_mono (Nat.add_le_add_right hm1_le_e 1)) hte
      -- Inspect the single step at `m₁` that breaks `AllRW`
      cases he1 : r.events.get? m₁ with
      | none =>
        rw [stateAt_succ_of_none he1] at hnotRW
        exact (hnotRW hRW_m1).elim
      | some ev =>
        rcases ev with ⟨⟨j, op1⟩, t1⟩
        have hstep1 := hexec.legal m₁ ⟨j, op1⟩ t1 he1
        have hpost1 : r.stateAt (m₁ + 1) = t1 := Path.poststate he1
        have hinv_m1 := fullInvariant_ge hn hexec.legal (Nat.le_add_right k d) hinv
        have hinv_m1' := fullInvariant_ge hn hexec.legal (by omega : k ≤ m₁ + 1) hinv
        -- Only `j` can have changed PC to break `AllRW`
        have hj_breaks : ¬ ((t1.1.proc j).pc = .rem ∨ (t1.1.proc j).pc = .wait) := by
          intro hok
          apply hnotRW
          intro p
          rw [hpost1]
          by_cases hpj : p = j
          · subst hpj; exact hok
          · rw [closed_step_proc_ne hstep1 hpj]; exact hRW_m1 p
        rcases hRW_m1 j with hrem_j | hw_j
        · -- `j` leaves `.rem` via `.tryEntry` → `.flip`
          cases op1 with
          | port dir b =>
            cases dir with
            | input =>
              have hport := (closed_step_port_input_iff.mp hstep1).1
              cases b with
              | tryEntry =>
                have hq : t1.1.proc j = { (r.stateAt m₁).1.proc j with pc := .flip } := by
                  simpa [machine, portStep, hrem_j] using hport
                refine ⟨m₁ + 1, by omega, .inl ⟨j, by rw [hpost1, hq]⟩, ?_⟩
                have h13 : (1 : ℝ≥0) ≤ 3 := by norm_num
                calc
                  time (m₁ + 1) ≤ time k + ℓ.val := htm1
                  _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
                  _ ≤ time k + 3 * ℓ.val :=
                    add_le_add_right (mul_le_mul_of_nonneg_right h13 zero_le) _
              | release =>
                have hne : ((r.stateAt m₁).1.proc j).pc ≠ .crit := by rw [hrem_j]; decide
                have hq : t1.1.proc j = (r.stateAt m₁).1.proc j := by
                  simpa [machine, portStep, hne] using hport
                exact (hj_breaks (.inl (by rw [hq, hrem_j]))).elim
            | output => exact (no_controlled_step_of_inactive (.inl hrem_j) (by trivial) hstep1).elim
          | internal _ => exact (no_controlled_step_of_inactive (.inl hrem_j) (by trivial) hstep1).elim
          | access _ _ => exact (no_controlled_step_of_inactive (.inl hrem_j) (by trivial) hstep1).elim
          | user _ =>
            have hq := (closed_step_user_iff.mp hstep1).1
            exact (hj_breaks (.inl (by rw [hq, hrem_j]))).elim
        · -- `j` leaves `.wait` via `pollFirst` on a free fork → `.second`, then 2 more steps
          by_cases hctrl1 : IsControlledOp op1
          · have hfree1 := heap_all_false_of_allRW hinv_m1.machineInv hRW_m1
              (sideFork j ((r.stateAt m₁).1.proc j).first)
            have hq := ((controlled_step_of_wait hw_j hctrl1 hstep1).1 hfree1).1
            have hsec_j : ((r.stateAt (m₁ + 1)).1.proc j).pc = .second := by rw [hpost1, hq]
            obtain ⟨m₂, hm₁₂, hhit2, htm₂⟩ :=
              second_reaches_flip_or_leaveTry_within hn hexec hinv_m1' hsec_j
            refine ⟨m₂, by omega, hhit2, ?_⟩
            calc
              time m₂ ≤ time (m₁ + 1) + 2 * ℓ.val := htm₂
              _ ≤ (time k + ℓ.val) + 2 * ℓ.val := add_le_add_left htm1 _
              _ = time k + 3 * ℓ.val := by ring
          · have hq := proc_eq_of_non_controlled_step (by rw [hw_j]; simp [activePC])
              hstep1 (fun h => hctrl1 h.2)
            exact (hj_breaks (.inr (by rw [hq, hw_j]))).elim

/-- **Stage 2 corollary (Lynch Lemma 11.10, bound `3ℓ`)**:
Drops the `AllRT` conjunct from the postcondition. -/
theorem lemma_11_10 (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} (hinv : FullInvariant U (r.stateAt k))
    (hT : InT U (r.stateAt k)) (hRT : AllRT U (r.stateAt k)) :
    HitsWithin r time k (3 * ℓ.val) (fun s => InC U s ∨ HasFlip s ∨ HasLeaveTry s) :=
  (lemma_11_10_with_allRT hn hexec hinv hT hRT).weaken fun _ h => by
    rcases h with hC | ⟨hFL, _⟩
    · exact .inl hC
    · exact .inr hFL

end Stage2

/-! ### 6. Stage 3 — Lemma 11.11 & Exercise 11.11 (`2 * ℓ`, ≤ 2 Promises) -/

section Stage3

variable {n : Nat} {U : Collection (sig n)}
variable {P : TaskPartition (closed (machine n) U)}
variable {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}

/-- Parametrized favorable-neighbor flip step (`1 * ℓ`):
if `i` is in `.flip`, its `oppSide d`-neighbor satisfies `SafeAway`, and `i`'s next
flip chooses `d`, then within `ℓ` either `HasLeaveTry` or `GoodPairAt · i d` holds. -/
theorem flip_with_eligible_neighbor (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hfl : ((r.stateAt k).1.proc i).pc = .flip)
    (hsafe : SafeAway r k (sideNeighbor i (oppSide d)) (oppSide d))
    (hnext : NextFlipIs r k i d) :
    HitsWithin r time k (1 * ℓ.val) (fun s => HasLeaveTry s ∨ GoodPairAt s i d) := by
  obtain ⟨e, op, t, hfirst, hte, hstay, he, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hfl]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  have hno_hold : ∀ u, k ≤ u → u < e → ¬ HoldsSide (r.stateAt u) i (oppSide d) := by
    intro u hku hue
    have hpu := hstay u hku (Nat.le_of_lt hue)
    simp [HoldsSide, holdsSide, hpu, hfl]
  rcases hsafe.interval hn hexec.legal hfirst.1 hinv hno_hold with
    ⟨u, hku, hue, hlt⟩ | hsafe_e
  · refine ⟨u, hku, .inl hlt, ?_⟩
    calc
      time u ≤ time (e + 1) := hexec.time_mono (by omega)
      _ ≤ time k + ℓ.val := hte
      _ = time k + 1 * ℓ.val := by rw [one_mul]
  · have hproc_e := hstay e hfirst.1 le_rfl
    have hfl_e : ((r.stateAt e).1.proc i).pc = .flip := by rw [hproc_e, hfl]
    rcases controlled_step_of_flip hfl_e hctrl hstep with ⟨rfl, hdir_or, _⟩
    have hnext_e : NextFlipIs r e i d :=
      hnext.carry hfirst.1 (fun u h1 h2 => not_flip_of_not_owned (hfirst.2.2 u h1 h2))
    have hd : (t.1.proc i).first = d := hnext_e.at_flip he
    have hw : (t.1.proc i).pc = .wait := by
      rcases hdir_or with hq | hq <;> simp [hq]
    have hne : sideNeighbor i (oppSide d) ≠ i := sideNeighbor_ne_self hn i (oppSide d)
    have hproc_nbr : (r.stateAt (e + 1)).1.proc (sideNeighbor i (oppSide d)) =
        (r.stateAt e).1.proc (sideNeighbor i (oppSide d)) := by
      rw [hpost]; exact closed_step_proc_ne hstep hne
    have helig : EligibleAway ((r.stateAt (e + 1)).1.proc (sideNeighbor i (oppSide d))) (oppSide d) := by
      rw [hproc_nbr]; exact hsafe_e.eligible
    refine ⟨e + 1, by omega, .inr ⟨.inl (by rw [hpost, hw]), by rw [hpost, hd], helig⟩, ?_⟩
    simpa [one_mul] using hte

/-- Parametrized drop + flip lemma (`2 * ℓ`):
if `i` is in `⟨.drop, d⟩`, its `oppSide d`-neighbor satisfies `SafeAway`, and `i`'s
next flip chooses `d`, then within `2ℓ` either `HasLeaveTry` or `GoodPairAt · i d`
holds. -/
theorem drop_with_eligible_neighbor (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hdr : ((r.stateAt k).1.proc i).pc = .drop)
    (hf : ((r.stateAt k).1.proc i).first = d)
    (hsafe : SafeAway r k (sideNeighbor i (oppSide d)) (oppSide d))
    (hnext : NextFlipIs r k i d) :
    HitsWithin r time k (2 * ℓ.val) (fun s => HasLeaveTry s ∨ GoodPairAt s i d) := by
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hdr]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  have hno_hold : ∀ u, k ≤ u → u < e + 1 → ¬ HoldsSide (r.stateAt u) i (oppSide d) := by
    intro u hku hue
    have hpu := hstay u hku (Nat.lt_succ_iff.mp hue)
    simp [HoldsSide, holdsSide, hpu, hdr, hf, (oppSide_ne_self d).symm]
  rcases hsafe.interval hn hexec.legal (by omega : k ≤ e + 1) hinv hno_hold with
    ⟨u, hku, hue, hlt⟩ | hsafe_e1
  · refine ⟨u, hku, .inl hlt, ?_⟩
    have h12 : (1 : ℝ≥0) ≤ 2 := by norm_num
    calc
      time u ≤ time (e + 1) := hexec.time_mono hue
      _ ≤ time k + ℓ.val := hte
      _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
      _ ≤ time k + 2 * ℓ.val :=
        add_le_add_right (mul_le_mul_of_nonneg_right h12 zero_le) _
  · have hproc_e := hstay e hfirst.1 le_rfl
    have hdr_e : ((r.stateAt e).1.proc i).pc = .drop := by rw [hproc_e, hdr]
    have hq := (controlled_step_of_drop hdr_e hctrl hstep).1
    have hfl_e1 : ((r.stateAt (e + 1)).1.proc i).pc = .flip := by rw [hpost, hq]
    have hnext_e1 : NextFlipIs r (e + 1) i d :=
      hnext.carry (by omega) fun u hku hue =>
        not_flip_of_pc_ne_flip hexec.legal (by
          have hpu := hstay u hku (Nat.lt_succ_iff.mp hue)
          rw [hpu, hdr]; decide)
    have hinv_e1 := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
    obtain ⟨m, hem, hhit, htm⟩ :=
      flip_with_eligible_neighbor hn hexec hinv_e1 hfl_e1 hsafe_e1 hnext_e1
    refine ⟨m, by omega, hhit, ?_⟩
    calc
      time m ≤ time (e + 1) + 1 * ℓ.val := htm
      _ ≤ (time k + ℓ.val) + 1 * ℓ.val := add_le_add_left hte _
      _ = time k + 2 * ℓ.val := by ring

/-! #### Cyclic Ring Scan (Lynch Exercise 11.11) -/

theorem ringSucc_iterate_val (i : Fin n) (m : Nat) :
    (ringSucc^[m] i).val = (i.val + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change ((ringSucc^[m] i).val + 1) % n = (i.val + (m + 1)) % n
    rw [ih]
    have hmod : ((i.val + m) % n + 1) % n = (i.val + m + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← Nat.add_assoc]
    exact hmod

theorem ringSucc_iterate_n (i : Fin n) : ringSucc^[n] i = i := by
  apply Fin.ext
  rw [ringSucc_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Directed `W`/`S`/`D` predicate used in the cyclic ring scan. -/
def IsWSDDir (s : Config U) (p : Fin n) (dir : ForkSide) : Prop :=
  ((s.1.proc p).pc = .wait ∨ (s.1.proc p).pc = .second ∨ (s.1.proc p).pc = .drop) ∧
    (s.1.proc p).first = dir

/-- **Lynch Exercise 11.11 (Cyclic Ring Scan)**:
In an `RT` configuration with no `C` and no `L`, if philosopher `i₀` is in `.flip`
and its left neighbor `ringSucc i₀` is not eligible away from their shared fork,
scanning around the ring locates a directed `W`/`S`/`D` philosopher `i` (with
`first = .right`) whose left neighbor `sideNeighbor i .left` is eligible away. -/
theorem ring_scan_wsd_eligible (hn : 3 ≤ n) {s : Config U}
    (hinv : FullInvariant U s) (hRT : AllRT U s) (hnoL : ¬ HasLeaveTry s)
    {i₀ : Fin n} (hfl : (s.1.proc i₀).pc = .flip)
    (hunfav : ¬ EligibleAway (s.1.proc (sideNeighbor i₀ .left)) .left) :
    ∃ i : Fin n, IsWSDDir s i .right ∧
      EligibleAway (s.1.proc (sideNeighbor i .left)) .left := by
  classical
  have hdichot : ∀ p : Fin n,
      EligibleAway (s.1.proc p) .left ∨ IsWSDDir s p .right := by
    intro p
    rcases hRT p with hrem | htry
    · exact .inl (.inl ((expectedRegion_eq_remainder_iff _).mp
        ((hinv.regionAgree p).symm.trans hrem)))
    · have ht := (expectedRegion_eq_trying_iff _).mp ((hinv.regionAgree p).symm.trans htry)
      rcases ht with h | h | h | h | h
      · exact .inl (.inr (.inl h))
      · cases hf : (s.1.proc p).first
        · exact .inr ⟨.inl h, hf⟩
        · exact .inl (.inr (.inr ⟨.inl h, hf⟩))
      · cases hf : (s.1.proc p).first
        · exact .inr ⟨.inr (.inl h), hf⟩
        · exact .inl (.inr (.inr ⟨.inr (.inl h), hf⟩))
      · cases hf : (s.1.proc p).first
        · exact .inr ⟨.inr (.inr h), hf⟩
        · exact .inl (.inr (.inr ⟨.inr (.inr h), hf⟩))
      · exact (hnoL ⟨p, h⟩).elim
  have hwsd1 : IsWSDDir s (ringSucc i₀) .right := by
    rcases hdichot (ringSucc i₀) with helig | hwsd
    · exact (hunfav helig).elim
    · exact hwsd
  have hnot_i0 : ¬ IsWSDDir s i₀ .right := by
    rintro ⟨h | h | h, _⟩ <;> rw [hfl] at h <;> cases h
  have hex : ∃ m, ¬ IsWSDDir s (ringSucc^[m + 1] i₀) .right := by
    refine ⟨n - 1, ?_⟩
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, ringSucc_iterate_n]
    exact hnot_i0
  let m := Nat.find hex
  have hspec : ¬ IsWSDDir s (ringSucc^[m + 1] i₀) .right := Nat.find_spec hex
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have h1 : ¬ IsWSDDir s (ringSucc i₀) .right := by simpa [hm0] using hspec
    exact h1 hwsd1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne_zero
  have hwsd_m : IsWSDDir s (ringSucc^[m] i₀) .right := by
    by_contra hno
    have hmin := Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one)
    have hpred : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    rw [hpred] at hmin
    exact hmin hno
  have hnot_succ : ¬ IsWSDDir s (ringSucc (ringSucc^[m] i₀)) .right := by
    simpa [Function.iterate_succ_apply'] using hspec
  refine ⟨ringSucc^[m] i₀, hwsd_m, ?_⟩
  rcases hdichot (ringSucc (ringSucc^[m] i₀)) with helig | hwsd
  · exact helig
  · exact (hnot_succ hwsd).elim

/-- Auxiliary state predicate: some `.flip` philosopher has an eligible left neighbor. -/
def HasEligibleFlipRight (s : Config U) : Prop :=
  ∃ i : Fin n, (s.1.proc i).pc = .flip ∧
    EligibleAway (s.1.proc (sideNeighbor i .left)) .left

/-- Auxiliary state predicate: some `⟨.drop, .right⟩` philosopher has an eligible left neighbor. -/
def HasEligibleDropRight (s : Config U) : Prop :=
  ∃ i : Fin n, (s.1.proc i).pc = .drop ∧ (s.1.proc i).first = .right ∧
    EligibleAway (s.1.proc (sideNeighbor i .left)) .left

/-- Pure state-dependent selection of at most two distinct next-flip promises for Stage 3. -/
noncomputable def stage3Target (hn : 3 ≤ n) (s : Config U) : FlipTarget n := by
  classical
  exact
    if hfl : HasEligibleFlipRight s then
      let i := Classical.choose hfl
      ⟨(i, .right), some (sideNeighbor i .left, .left), by
        intro q hq; cases hq; exact (sideNeighbor_ne_self (by omega) i .left).symm⟩
    else if hdr : HasEligibleDropRight s then
      let i := Classical.choose hdr
      ⟨(i, .right), some (sideNeighbor i .left, .left), by
        intro q hq; cases hq; exact (sideNeighbor_ne_self (by omega) i .left).symm⟩
    else
      ⟨(⟨0, by omega⟩, .right), none, by intro _ h; cases h⟩

/-- Uniform two-process promise pair for Stage 3 (`1/4` fresh-bit contract). -/
noncomputable def stage3Pair (hn : 3 ≤ n) (s : Config U) : FlipPair n :=
  (stage3Target hn s).toPair (by omega)

/-- **Stage 3 (Lynch Lemma 11.11, bound `2ℓ`, ≤ 2 distinct promises)**:
From any reachable `(F ∨ L) ∧ RT` boundary whose continuation honors
`stage3Target hn (r.stateAt k)`, within `2ℓ` the run hits `C`, `L`, or `GoodPair`. -/
theorem lemma_11_11 (hn : 3 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} (hinv : FullInvariant U (r.stateAt k))
    (hFL : HasFlip (r.stateAt k) ∨ HasLeaveTry (r.stateAt k))
    (hRT : AllRT U (r.stateAt k))
    (hhon : HonorsFlipTarget r k (stage3Target hn (r.stateAt k))) :
    HitsWithin r time k (2 * ℓ.val)
      (fun s => InC U s ∨ HasLeaveTry s ∨ GoodPair s) := by
  classical
  by_cases hearly : InC U (r.stateAt k) ∨ HasLeaveTry (r.stateAt k) ∨ GoodPair (r.stateAt k)
  · exact HitsWithin.of_now hearly
  · have hnoL : ¬ HasLeaveTry (r.stateAt k) := fun h => hearly (.inr (.inl h))
    have hnoG : ¬ GoodPair (r.stateAt k) := fun h => hearly (.inr (.inr h))
    have hhasF : HasFlip (r.stateAt k) := by
      rcases hFL with h | h
      · exact h
      · exact (hnoL h).elim
    by_cases hfl : HasEligibleFlipRight (r.stateAt k)
    · have hhon' := hhon
      simp only [stage3Target, dite_eq_left hfl, HonorsFlipTarget] at hhon'
      let i := Classical.choose hfl
      have hi : ((r.stateAt k).1.proc i).pc = .flip ∧
          EligibleAway ((r.stateAt k).1.proc (sideNeighbor i .left)) .left :=
        Classical.choose_spec hfl
      have hnext_i : NextFlipIs r k i .right := hhon'.1
      have hnext_j : NextFlipIs r k (sideNeighbor i .left) .left := hhon'.2 _ rfl
      have hsafe : SafeAway r k (sideNeighbor i (oppSide .right)) (oppSide .right) :=
        SafeAway.of_eligible hi.2 hnext_j
      have hhit := flip_with_eligible_neighbor (by omega) hexec hinv hi.1 hsafe hnext_i
      refine (hhit.weaken fun s hs => ?_).mono_bound (by
        have h12 : (1 : ℝ≥0) ≤ 2 := by norm_num
        exact mul_le_mul_of_nonneg_right h12 zero_le)
      rcases hs with hlt | hgp
      · exact .inr (.inl hlt)
      · exact .inr (.inr ⟨i, .right, hgp⟩)
    · obtain ⟨i₀, hi₀⟩ := hhasF
      have hunfav : ¬ EligibleAway ((r.stateAt k).1.proc (sideNeighbor i₀ .left)) .left :=
        fun helig => hfl ⟨i₀, hi₀, helig⟩
      obtain ⟨j, ⟨hw | hs | hd, hf⟩, helig_j⟩ :=
        ring_scan_wsd_eligible hn hinv hRT hnoL hi₀ hunfav
      · exact (hnoG ⟨j, .right, .inl hw, hf, helig_j⟩).elim
      · exact (hnoG ⟨j, .right, .inr hs, hf, helig_j⟩).elim
      · have hdr : HasEligibleDropRight (r.stateAt k) := ⟨j, hd, hf, helig_j⟩
        have hhon' := hhon
        simp only [stage3Target, dite_eq_right hfl, dite_eq_left hdr, HonorsFlipTarget] at hhon'
        let i := Classical.choose hdr
        have hi : ((r.stateAt k).1.proc i).pc = .drop ∧
            ((r.stateAt k).1.proc i).first = .right ∧
            EligibleAway ((r.stateAt k).1.proc (sideNeighbor i .left)) .left :=
          Classical.choose_spec hdr
        have hnext_i : NextFlipIs r k i .right := hhon'.1
        have hnext_n : NextFlipIs r k (sideNeighbor i .left) .left := hhon'.2 _ rfl
        have hsafe : SafeAway r k (sideNeighbor i (oppSide .right)) (oppSide .right) :=
          SafeAway.of_eligible hi.2.2 hnext_n
        have hhit := drop_with_eligible_neighbor (by omega) hexec hinv hi.1 hi.2.1 hsafe hnext_i
        exact hhit.weaken fun s hs => by
          rcases hs with hlt | hgp
          · exact .inr (.inl hlt)
          · exact .inr (.inr ⟨i, .right, hgp⟩)

end Stage3

/-! ### 7. Stage 4 — Lemma 11.12 & Claims 11.13–11.15 (`5 * ℓ`, 2 Distinct Promises) -/

section Stage4

variable {n : Nat} {U : Collection (sig n)}
variable {P : TaskPartition (closed (machine n) U)}
variable {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}

/-- Target of Lemma 11.12 (wait phase): `C`, `L`, or focal user `i` holding its
first fork in `⟨.second, d⟩`. -/
def GoalWait (U : Collection (sig n)) (i : Fin n) (d : ForkSide) (s : Config U) : Prop :=
  InC U s ∨ HasLeaveTry s ∨ ((s.1.proc i).pc = .second ∧ (s.1.proc i).first = d)

theorem wait_persists_unless_goalWait {k m : Nat} {i : Fin n} {d : ForkSide}
    (hlegal : r.Legal (closed (machine n) U))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hno : ∀ u, k ≤ u → u ≤ m → ¬ GoalWait U i d (r.stateAt u)) :
    ∀ u, k ≤ u → u ≤ m → (r.stateAt u).1.proc i = ⟨.wait, d⟩ := by
  intro u hku hum
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hku
  induction t with
  | zero => exact hwait
  | succ t ih =>
    have ih' := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    cases he : r.events.get? (k + t) with
    | none =>
      rw [stateAt_succ_of_none he, ih']
    | some ev =>
      rcases ev with ⟨a, s'⟩
      have hstep := hlegal (k + t) a s' he
      rw [Path.poststate he]
      by_cases hctrl : a.1 = i ∧ IsControlledOp a.2
      · rcases a with ⟨j, op⟩
        simp only at hctrl
        rcases hctrl with ⟨rfl, hop⟩
        have hw : ((r.stateAt (k + t)).1.proc j).pc = .wait := by rw [ih']
        have hwait_step := controlled_step_of_wait hw hop hstep
        cases hv : (r.stateAt (k + t)).1.heap (sideFork j ((r.stateAt (k + t)).1.proc j).first)
        · have hq := (hwait_step.1 hv).1
          have hgoal : GoalWait U j d (r.stateAt (k + t + 1)) :=
            .inr (.inr ⟨by rw [Path.poststate he, hq], by rw [Path.poststate he, hq, ih']⟩)
          exact (hno (k + t + 1) (by omega) hum hgoal).elim
        · rw [(hwait_step.2 hv).1, ih']
      · rw [proc_eq_of_non_controlled_step (by rw [ih']; simp [activePC]) hstep hctrl, ih']

/-- Extension of `SafeAway` allowing `.leaveExit` (which also holds no fork and
transitions directly to `.rem` without flipping). -/
private def SafeAwayOrLeaveExit (r : Path (Config U) (Label (sig n)))
    (m : Nat) (j : Fin n) (away : ForkSide) : Prop :=
  (((r.stateAt m).1.proc j).pc = .leaveExit ∧ NextFlipIs r m j away) ∨
    SafeAway r m j away

private theorem SafeAwayOrLeaveExit.not_holds_shared
    {m : Nat} {j : Fin n} {away : ForkSide}
    (h : SafeAwayOrLeaveExit r m j away) :
    ¬ HoldsSide (r.stateAt m) j (oppSide away) := by
  rcases h with ⟨hle, _⟩ | hsafe
  · simp [HoldsSide, holdsSide, hle]
  · exact hsafe.not_holds_shared

private theorem SafeAwayOrLeaveExit.step (hn : 2 ≤ n)
    (hlegal : r.Legal (closed (machine n) U))
    {m : Nat} {j : Fin n} {away : ForkSide}
    (hinv : FullInvariant U (r.stateAt m))
    (hsafe : SafeAwayOrLeaveExit r m j away)
    (hother : ¬ HoldsSide (r.stateAt m) (sideNeighbor j (oppSide away)) away) :
    HasLeaveTry (r.stateAt (m + 1)) ∨ SafeAwayOrLeaveExit r (m + 1) j away := by
  rcases hsafe with ⟨hle, hnext⟩ | hsafe
  · right
    have hnf : ¬ FlipEventAt r m j := not_flip_of_pc_ne_flip hlegal (by rw [hle]; decide)
    have hnext' := hnext.step_of_not_flip hnf
    cases he : r.events.get? m with
    | none =>
      exact .inl ⟨by rw [stateAt_succ_of_none he, hle], hnext'⟩
    | some ev =>
      rcases ev with ⟨⟨i, op⟩, t⟩
      have hstep := hlegal m ⟨i, op⟩ t he
      by_cases hij : i = j
      · subst hij
        by_cases hctrl : IsControlledOp op
        · have hq := (controlled_step_of_leaveExit hle hctrl hstep).2
          exact .inr (.inl ⟨.inl (by rw [Path.poststate he, hq]), hnext'⟩)
        · have hq := proc_eq_of_non_controlled_step (by rw [hle]; simp [activePC])
            hstep (fun h => hctrl h.2)
          exact .inl ⟨by rw [Path.poststate he, hq, hle], hnext'⟩
      · have hq := closed_step_proc_ne hstep (Ne.symm hij)
        exact .inl ⟨by rw [Path.poststate he, hq, hle], hnext'⟩
  · rcases hsafe.step hn hlegal hinv hother with hlt | hsafe'
    · exact .inl hlt
    · exact .inr (.inr hsafe')

private theorem SafeAwayOrLeaveExit.interval (hn : 2 ≤ n)
    (hlegal : r.Legal (closed (machine n) U))
    {k m : Nat} (hkm : k ≤ m)
    (hinv : FullInvariant U (r.stateAt k))
    {i : Fin n} {s : ForkSide}
    (hsafe : SafeAwayOrLeaveExit r k (sideNeighbor i s) s)
    (hno : ∀ u, k ≤ u → u < m → ¬ HoldsSide (r.stateAt u) i s) :
    (∃ u, k ≤ u ∧ u ≤ m ∧ HasLeaveTry (r.stateAt u)) ∨
      SafeAwayOrLeaveExit r m (sideNeighbor i s) s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact .inr hsafe
  | succ d ih =>
    rcases ih (Nat.le_add_right k d) (fun u h1 h2 => hno u h1 (by omega)) with
      ⟨u, hku, hud, hlt⟩ | hsafe_d
    · exact .inl ⟨u, hku, by omega, hlt⟩
    · rw [← Nat.add_assoc]
      have hother : ¬ HoldsSide (r.stateAt (k + d))
          (sideNeighbor (sideNeighbor i s) (oppSide s)) s := by
        rw [sideNeighbor_oppSide]
        exact hno (k + d) (Nat.le_add_right k d) (by omega)
      rcases hsafe_d.step hn hlegal
        (fullInvariant_ge hn hlegal (Nat.le_add_right k d) hinv) hother with hlt | hsafe'
      · exact .inl ⟨k + d + 1, by omega, le_rfl, hlt⟩
      · exact .inr hsafe'

/-- Rank 1 (`1 * ℓ`): `i` waits on `d`, and `j₁ = sideNeighbor i d` is safely
oriented away from their shared fork (or in `.leaveExit`) with `NextFlipIs r k j₁ d`. -/
private theorem claim_11_13_rank1 (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hsafe : SafeAwayOrLeaveExit r k (sideNeighbor i d) d) :
    HitsWithin r time k (1 * ℓ.val) (GoalWait U i d) := by
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hwait]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  have hno_hold : ∀ u, k ≤ u → u < e → ¬ HoldsSide (r.stateAt u) i d := by
    intro u hku hue
    have hpu := hstay u hku (Nat.le_of_lt hue)
    simp [HoldsSide, holdsSide, hpu, hwait]
  rcases hsafe.interval hn hexec.legal hfirst.1 hinv hno_hold with
    ⟨u, hku, hue, hlt⟩ | hsafe_e
  · refine ⟨u, hku, .inr (.inl hlt), ?_⟩
    calc
      time u ≤ time (e + 1) := hexec.time_mono (by omega)
      _ ≤ time k + ℓ.val := hte
      _ = time k + 1 * ℓ.val := by rw [one_mul]
  · have hinv_e := fullInvariant_ge hn hexec.legal hfirst.1 hinv
    have hproc_e := hstay e hfirst.1 le_rfl
    have hfree : (r.stateAt e).1.heap (sideFork i d) = false := by
      rw [hinv_e.machineInv.heap_free_iff_neither_incident_holds hn i d]
      exact ⟨by simp [HoldsSide, holdsSide, hproc_e, hwait], hsafe_e.not_holds_shared⟩
    have hw_e : ((r.stateAt e).1.proc i).pc = .wait := by rw [hproc_e, hwait]
    have hfirst_e : ((r.stateAt e).1.proc i).first = d := by rw [hproc_e, hwait]
    have hq := ((controlled_step_of_wait hw_e hctrl hstep).1 (by rwa [hfirst_e])).1
    refine ⟨e + 1, by omega,
      .inr (.inr ⟨by rw [hpost, hq], by rw [hpost, hq, hfirst_e]⟩), ?_⟩
    simpa [one_mul] using hte

/-- Rank 2 (`2 * ℓ`): `j₁` is in `⟨.drop, oppSide d⟩` with `NextFlipIs r k j₁ d`. -/
private theorem claim_11_13_drop (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hdr : ((r.stateAt k).1.proc (sideNeighbor i d)).pc = .drop)
    (hnext : NextFlipIs r k (sideNeighbor i d) d) :
    HitsWithin r time k (2 * ℓ.val) (GoalWait U i d) := by
  classical
  let j := sideNeighbor i d
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hdr]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  by_cases hhit : ∃ u, k ≤ u ∧ u ≤ e + 1 ∧ GoalWait U i d (r.stateAt u)
  · rcases hhit with ⟨u, hku, hue, hgoal⟩
    have h12 : (1 : ℝ≥0) ≤ 2 := by norm_num
    refine ⟨u, hku, hgoal, ?_⟩
    calc
      time u ≤ time (e + 1) := hexec.time_mono hue
      _ ≤ time k + ℓ.val := hte
      _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
      _ ≤ time k + 2 * ℓ.val :=
        add_le_add_right (mul_le_mul_of_nonneg_right h12 zero_le) _
  · have hwait_e1 : (r.stateAt (e + 1)).1.proc i = ⟨.wait, d⟩ :=
      wait_persists_unless_goalWait hexec.legal hwait
        (fun u h1 h2 h => hhit ⟨u, h1, h2, h⟩) (e + 1) (by omega) le_rfl
    have hproc_e := hstay e hfirst.1 le_rfl
    have hdr_e : ((r.stateAt e).1.proc j).pc = .drop := by rw [hproc_e, hdr]
    have hq := (controlled_step_of_drop hdr_e hctrl hstep).1
    have hfl_e1 : ((r.stateAt (e + 1)).1.proc j).pc = .flip := by rw [hpost, hq]
    have hnext_e1 : NextFlipIs r (e + 1) j d :=
      hnext.carry (by omega) fun u hku hue =>
        not_flip_of_pc_ne_flip hexec.legal (by
          have hpu := hstay u hku (Nat.lt_succ_iff.mp hue)
          rw [hpu, hdr]; decide)
    have hinv_e1 := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
    obtain ⟨m, hem, hgoal, htm⟩ :=
      claim_11_13_rank1 hn hexec hinv_e1 hwait_e1 (.inr (.inl ⟨.inr (.inl hfl_e1), hnext_e1⟩))
    refine ⟨m, by omega, hgoal, ?_⟩
    calc
      time m ≤ time (e + 1) + 1 * ℓ.val := htm
      _ ≤ (time k + ℓ.val) + 1 * ℓ.val := add_le_add_left hte _
      _ = time k + 2 * ℓ.val := by ring

/-- Rank 2 exit helper (`2 * ℓ`): `j₁` is in `.resetLeft` with `NextFlipIs r k j₁ d`. -/
private theorem claim_11_13_resetLeft (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hrl : ((r.stateAt k).1.proc (sideNeighbor i d)).pc = .resetLeft)
    (hnext : NextFlipIs r k (sideNeighbor i d) d) :
    HitsWithin r time k (2 * ℓ.val) (GoalWait U i d) := by
  classical
  let j := sideNeighbor i d
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hrl]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  by_cases hhit : ∃ u, k ≤ u ∧ u ≤ e + 1 ∧ GoalWait U i d (r.stateAt u)
  · rcases hhit with ⟨u, hku, hue, hgoal⟩
    have h12 : (1 : ℝ≥0) ≤ 2 := by norm_num
    refine ⟨u, hku, hgoal, ?_⟩
    calc
      time u ≤ time (e + 1) := hexec.time_mono hue
      _ ≤ time k + ℓ.val := hte
      _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
      _ ≤ time k + 2 * ℓ.val :=
        add_le_add_right (mul_le_mul_of_nonneg_right h12 zero_le) _
  · have hwait_e1 : (r.stateAt (e + 1)).1.proc i = ⟨.wait, d⟩ :=
      wait_persists_unless_goalWait hexec.legal hwait
        (fun u h1 h2 h => hhit ⟨u, h1, h2, h⟩) (e + 1) (by omega) le_rfl
    have hproc_e := hstay e hfirst.1 le_rfl
    have hrl_e : ((r.stateAt e).1.proc j).pc = .resetLeft := by rw [hproc_e, hrl]
    have hq := controlled_step_of_resetLeft hrl_e hctrl hstep
    have hle_e1 : ((r.stateAt (e + 1)).1.proc j).pc = .leaveExit := by rw [hpost, hq]
    have hnext_e1 : NextFlipIs r (e + 1) j d :=
      hnext.carry (by omega) fun u hku hue =>
        not_flip_of_pc_ne_flip hexec.legal (by
          have hpu := hstay u hku (Nat.lt_succ_iff.mp hue)
          rw [hpu, hrl]; decide)
    have hinv_e1 := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
    obtain ⟨m, hem, hgoal, htm⟩ :=
      claim_11_13_rank1 hn hexec hinv_e1 hwait_e1 (.inl ⟨hle_e1, hnext_e1⟩)
    refine ⟨m, by omega, hgoal, ?_⟩
    calc
      time m ≤ time (e + 1) + 1 * ℓ.val := htm
      _ ≤ (time k + ℓ.val) + 1 * ℓ.val := add_le_add_left hte _
      _ = time k + 2 * ℓ.val := by ring

/-- Rank 3 exit helper (`3 * ℓ`): `j₁` is in `.resetRight` with `NextFlipIs r k j₁ d`. -/
private theorem claim_11_13_resetRight (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hrr : ((r.stateAt k).1.proc (sideNeighbor i d)).pc = .resetRight)
    (hnext : NextFlipIs r k (sideNeighbor i d) d) :
    HitsWithin r time k (3 * ℓ.val) (GoalWait U i d) := by
  classical
  let j := sideNeighbor i d
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hrr]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  by_cases hhit : ∃ u, k ≤ u ∧ u ≤ e + 1 ∧ GoalWait U i d (r.stateAt u)
  · rcases hhit with ⟨u, hku, hue, hgoal⟩
    have h13 : (1 : ℝ≥0) ≤ 3 := by norm_num
    refine ⟨u, hku, hgoal, ?_⟩
    calc
      time u ≤ time (e + 1) := hexec.time_mono hue
      _ ≤ time k + ℓ.val := hte
      _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
      _ ≤ time k + 3 * ℓ.val :=
        add_le_add_right (mul_le_mul_of_nonneg_right h13 zero_le) _
  · have hwait_e1 : (r.stateAt (e + 1)).1.proc i = ⟨.wait, d⟩ :=
      wait_persists_unless_goalWait hexec.legal hwait
        (fun u h1 h2 h => hhit ⟨u, h1, h2, h⟩) (e + 1) (by omega) le_rfl
    have hproc_e := hstay e hfirst.1 le_rfl
    have hrr_e : ((r.stateAt e).1.proc j).pc = .resetRight := by rw [hproc_e, hrr]
    have hq := controlled_step_of_resetRight hrr_e hctrl hstep
    have hrl_e1 : ((r.stateAt (e + 1)).1.proc j).pc = .resetLeft := by rw [hpost, hq]
    have hnext_e1 : NextFlipIs r (e + 1) j d :=
      hnext.carry (by omega) fun u hku hue =>
        not_flip_of_pc_ne_flip hexec.legal (by
          have hpu := hstay u hku (Nat.lt_succ_iff.mp hue)
          rw [hpu, hrr]; decide)
    have hinv_e1 := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
    obtain ⟨m, hem, hgoal, htm⟩ :=
      claim_11_13_resetLeft hn hexec hinv_e1 hwait_e1 hrl_e1 hnext_e1
    refine ⟨m, by omega, hgoal, ?_⟩
    calc
      time m ≤ time (e + 1) + 2 * ℓ.val := htm
      _ ≤ (time k + ℓ.val) + 2 * ℓ.val := add_le_add_left hte _
      _ = time k + 3 * ℓ.val := by ring

/-- Rank 3 (`3 * ℓ`): `j₁` is in `⟨.second, oppSide d⟩` with `NextFlipIs r k j₁ d`. -/
private theorem claim_11_13_second (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hsec : ((r.stateAt k).1.proc (sideNeighbor i d)).pc = .second)
    (hnext : NextFlipIs r k (sideNeighbor i d) d) :
    HitsWithin r time k (3 * ℓ.val) (GoalWait U i d) := by
  classical
  let j := sideNeighbor i d
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hsec]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  by_cases hhit : ∃ u, k ≤ u ∧ u ≤ e + 1 ∧ GoalWait U i d (r.stateAt u)
  · rcases hhit with ⟨u, hku, hue, hgoal⟩
    have h13 : (1 : ℝ≥0) ≤ 3 := by norm_num
    refine ⟨u, hku, hgoal, ?_⟩
    calc
      time u ≤ time (e + 1) := hexec.time_mono hue
      _ ≤ time k + ℓ.val := hte
      _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
      _ ≤ time k + 3 * ℓ.val :=
        add_le_add_right (mul_le_mul_of_nonneg_right h13 zero_le) _
  · have hwait_e1 : (r.stateAt (e + 1)).1.proc i = ⟨.wait, d⟩ :=
      wait_persists_unless_goalWait hexec.legal hwait
        (fun u h1 h2 h => hhit ⟨u, h1, h2, h⟩) (e + 1) (by omega) le_rfl
    have hproc_e := hstay e hfirst.1 le_rfl
    have hsec_e : ((r.stateAt e).1.proc j).pc = .second := by rw [hproc_e, hsec]
    have hsec_step := controlled_step_of_second hsec_e hctrl hstep
    cases hv : (r.stateAt e).1.heap (sideFork j (oppSide ((r.stateAt e).1.proc j).first)) with
    | false =>
      have hq := hsec_step.1 hv
      have hlt : HasLeaveTry (r.stateAt (e + 1)) := ⟨j, by rw [hpost, hq]⟩
      exact (hhit ⟨e + 1, by omega, le_rfl, .inr (.inl hlt)⟩).elim
    | true =>
      have hq := hsec_step.2 hv
      have hdr_e1 : ((r.stateAt (e + 1)).1.proc j).pc = .drop := by rw [hpost, hq]
      have hnext_e1 : NextFlipIs r (e + 1) j d :=
        hnext.carry (by omega) fun u hku hue =>
          not_flip_of_pc_ne_flip hexec.legal (by
            have hpu := hstay u hku (Nat.lt_succ_iff.mp hue)
            rw [hpu, hsec]; decide)
      have hinv_e1 := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
      obtain ⟨m, hem, hgoal, htm⟩ :=
        claim_11_13_drop hn hexec hinv_e1 hwait_e1 hdr_e1 hnext_e1
      refine ⟨m, by omega, hgoal, ?_⟩
      calc
        time m ≤ time (e + 1) + 2 * ℓ.val := htm
        _ ≤ (time k + ℓ.val) + 2 * ℓ.val := add_le_add_left hte _
        _ = time k + 3 * ℓ.val := by ring

/-- Rank 4 (`4 * ℓ`): `i` and `j₁` both wait on their currently free shared fork
`sideFork i d`, racing for it within `ℓ`; if `j₁` wins it enters `.second`, which
reduces to Rank 3 (`+ 3ℓ`). -/
private theorem claim_11_13_wait (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hwait_j : (r.stateAt k).1.proc (sideNeighbor i d) = ⟨.wait, oppSide d⟩)
    (hnext : NextFlipIs r k (sideNeighbor i d) d) :
    HitsWithin r time k (4 * ℓ.val) (GoalWait U i d) := by
  let j := sideNeighbor i d
  obtain ⟨e, hfirst, hte, hstay⟩ :=
    first_owned_either_within hexec hinv (by rw [hwait]; simp [activePC])
      (by rw [hwait_j]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  have hpi_e : (r.stateAt e).1.proc i = ⟨.wait, d⟩ := by
    rw [(hstay e hfirst.1 le_rfl).1, hwait]
  have hpj_e : (r.stateAt e).1.proc j = ⟨.wait, oppSide d⟩ := by
    rw [(hstay e hfirst.1 le_rfl).2, hwait_j]
  have hinv_e := fullInvariant_ge hn hexec.legal hfirst.1 hinv
  have hfree_e : (r.stateAt e).1.heap (sideFork i d) = false := by
    rw [hinv_e.machineInv.heap_free_iff_neither_incident_holds hn i d]
    exact ⟨by simp [HoldsSide, holdsSide, hpi_e], by simp [HoldsSide, holdsSide, show (r.stateAt e).1.proc (sideNeighbor i d) = _ from hpj_e]⟩
  rcases hfirst.2.1 with howni | hownj
  · -- `i` wins the shared fork within `ℓ`
    obtain ⟨⟨i', op⟩, t, he, hown⟩ := howni
    rcases owned_iff_controlled.mp hown with ⟨hi', hctrl⟩
    simp only at hi'; subst hi'
    have hstep := hexec.legal e ⟨i', op⟩ t he
    have hpost := Path.poststate he
    have hq := ((controlled_step_of_wait (by rw [hpi_e]) hctrl hstep).1
      (by rw [hpi_e]; exact hfree_e)).1
    have h14 : (1 : ℝ≥0) ≤ 4 := by norm_num
    refine ⟨e + 1, by omega,
      .inr (.inr ⟨by rw [hpost, hq], by rw [hpost, hq, hpi_e]⟩), ?_⟩
    calc
      time (e + 1) ≤ time k + ℓ.val := hte
      _ = time k + (1 : ℝ≥0) * ℓ.val := by rw [one_mul]
      _ ≤ time k + 4 * ℓ.val :=
        add_le_add_right (mul_le_mul_of_nonneg_right h14 zero_le) _
  · -- `j` wins the shared fork and moves to `.second`, reducing to Rank 3
    obtain ⟨⟨j', op⟩, t, he, hown⟩ := hownj
    rcases owned_iff_controlled.mp hown with ⟨hj', hctrl⟩
    simp only at hj'; subst hj'
    have hstep := hexec.legal e ⟨sideNeighbor i d, op⟩ t he
    have hpost := Path.poststate he
    have hfree_j : (r.stateAt e).1.heap (sideFork (sideNeighbor i d) (oppSide d)) = false := by
      rw [sideFork_neighbor i d]
      exact hfree_e
    have hq := ((controlled_step_of_wait (by rw [hpj_e]) hctrl hstep).1
      (by rw [show (r.stateAt e).1.proc (sideNeighbor i d) = _ from hpj_e]; exact hfree_j)).1
    have hsec_e1 : ((r.stateAt (e + 1)).1.proc (sideNeighbor i d)).pc = .second := by rw [hpost, hq]
    have hne : i ≠ sideNeighbor i d := (sideNeighbor_ne_self hn i d).symm
    have hwait_e1 : (r.stateAt (e + 1)).1.proc i = ⟨.wait, d⟩ := by
      rw [hpost, closed_step_proc_ne hstep hne, hpi_e]
    have hnext_e1 : NextFlipIs r (e + 1) (sideNeighbor i d) d :=
      hnext.carry (by omega) fun u hku hue =>
        not_flip_of_pc_ne_flip hexec.legal (by
          have hpu := (hstay u hku (Nat.lt_succ_iff.mp hue)).2
          rw [hpu, hwait_j]
          simp)
    have hinv_e1 := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
    obtain ⟨m, hem, hgoal, htm⟩ :=
      claim_11_13_second hn hexec hinv_e1 hwait_e1 hsec_e1 hnext_e1
    refine ⟨m, by omega, hgoal, ?_⟩
    calc
      time m ≤ time (e + 1) + 3 * ℓ.val := htm
      _ ≤ (time k + ℓ.val) + 3 * ℓ.val := add_le_add_left hte _
      _ = time k + 4 * ℓ.val := by ring

/-- **Lynch Claim 11.13 (bound `4ℓ`, parametrized by `d`)**:
If `i` is waiting in direction `d` and `sideNeighbor i d` honors the away next-flip
direction `d`, then within `4ℓ` either `C`, `L`, or `i` holding its first fork in
`⟨.second, d⟩` is reached. -/
theorem claim_11_13 (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩)
    (hnext : NextFlipIs r k (sideNeighbor i d) d) :
    HitsWithin r time k (4 * ℓ.val) (GoalWait U i d) := by
  have h14 : (1 : ℝ≥0) * ℓ.val ≤ 4 * ℓ.val :=
    mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have h24 : (2 : ℝ≥0) * ℓ.val ≤ 4 * ℓ.val :=
    mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have h34 : (3 : ℝ≥0) * ℓ.val ≤ 4 * ℓ.val :=
    mul_le_mul_of_nonneg_right (by norm_num) zero_le
  cases hpc : ((r.stateAt k).1.proc (sideNeighbor i d)).pc with
  | crit =>
    exact HitsWithin.of_now (.inl ((inC_iff_exists_crit hinv).mpr ⟨sideNeighbor i d, hpc⟩))
  | leaveTry =>
    exact HitsWithin.of_now (.inr (.inl ⟨sideNeighbor i d, hpc⟩))
  | rem =>
    exact (claim_11_13_rank1 hn hexec hinv hwait
      (.inr (.inl ⟨.inl hpc, hnext⟩))).mono_bound h14
  | flip =>
    exact (claim_11_13_rank1 hn hexec hinv hwait
      (.inr (.inl ⟨.inr (.inl hpc), hnext⟩))).mono_bound h14
  | leaveExit =>
    exact (claim_11_13_rank1 hn hexec hinv hwait (.inl ⟨hpc, hnext⟩)).mono_bound h14
  | resetLeft =>
    exact (claim_11_13_resetLeft hn hexec hinv hwait hpc hnext).mono_bound h24
  | resetRight =>
    exact (claim_11_13_resetRight hn hexec hinv hwait hpc hnext).mono_bound h34
  | drop =>
    exact (claim_11_13_drop hn hexec hinv hwait hpc hnext).mono_bound h24
  | second =>
    by_cases hdir : ((r.stateAt k).1.proc (sideNeighbor i d)).first = d
    · exact (claim_11_13_rank1 hn hexec hinv hwait
        (.inr (.inr ⟨.inr hpc, hdir⟩))).mono_bound h14
    · exact (claim_11_13_second hn hexec hinv hwait hpc hnext).mono_bound h34
  | wait =>
    by_cases hdir : ((r.stateAt k).1.proc (sideNeighbor i d)).first = d
    · exact (claim_11_13_rank1 hn hexec hinv hwait
        (.inr (.inr ⟨.inl hpc, hdir⟩))).mono_bound h14
    · have hopp : ((r.stateAt k).1.proc (sideNeighbor i d)).first = oppSide d := by
        cases hf : ((r.stateAt k).1.proc (sideNeighbor i d)).first <;> cases d <;>
          simp_all [oppSide]
      exact claim_11_13_wait hn hexec hinv hwait (procState_eq hpc hopp) hnext

/-- **Lynch Claim 11.14 (bound `1ℓ`, parametrized by `d`)**:
If `i` is in `⟨.second, d⟩` and its second-fork neighbor `sideNeighbor i (oppSide d)`
satisfies `SafeAway` away from their shared fork, then within `ℓ` some philosopher
reaches `leaveTry`. -/
theorem claim_11_14 (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hsec : (r.stateAt k).1.proc i = ⟨.second, d⟩)
    (hsafe : SafeAway r k (sideNeighbor i (oppSide d)) (oppSide d)) :
    HitsWithin r time k (1 * ℓ.val) HasLeaveTry := by
  obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
    first_owned_within hexec hinv (by rw [hsec]; simp [activePC])
  have hke : k ≤ e := hfirst.1
  have hno_hold : ∀ u, k ≤ u → u < e → ¬ HoldsSide (r.stateAt u) i (oppSide d) := by
    intro u hku hue
    have hpu := hstay u hku (Nat.le_of_lt hue)
    simp [HoldsSide, holdsSide, hpu, hsec, (oppSide_ne_self d).symm]
  rcases hsafe.interval hn hexec.legal hfirst.1 hinv hno_hold with
    ⟨u, hku, hue, hlt⟩ | hsafe_e
  · refine ⟨u, hku, hlt, ?_⟩
    calc
      time u ≤ time (e + 1) := hexec.time_mono (by omega)
      _ ≤ time k + ℓ.val := hte
      _ = time k + 1 * ℓ.val := by rw [one_mul]
  · have hinv_e := fullInvariant_ge hn hexec.legal hfirst.1 hinv
    have hproc_e := hstay e hfirst.1 le_rfl
    have hfree : (r.stateAt e).1.heap (sideFork i (oppSide d)) = false := by
      rw [hinv_e.machineInv.heap_free_iff_neither_incident_holds hn i (oppSide d)]
      refine ⟨by simp [HoldsSide, holdsSide, hproc_e, hsec, (oppSide_ne_self d).symm], ?_⟩
      simpa [oppSide_oppSide] using hsafe_e.not_holds_shared
    have hsec_e : ((r.stateAt e).1.proc i).pc = .second := by rw [hproc_e, hsec]
    have hfirst_e : ((r.stateAt e).1.proc i).first = d := by rw [hproc_e, hsec]
    have hq := (controlled_step_of_second hsec_e hctrl hstep).1 (by rwa [hfirst_e])
    refine ⟨e + 1, by omega, ⟨i, by rw [hpost, hq]⟩, ?_⟩
    simpa [one_mul] using hte

/-- **Lynch Claim 11.15 (Stage 4 combined, bound `5ℓ`, parametrized by `d`)**:
From a good pair `(i, d)`, honoring the two away next-flip orientations of `i`'s
two distinct neighbors reaches `C` or `L` within `5ℓ`. -/
theorem claim_11_15 (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} {i : Fin n} {d : ForkSide}
    (hinv : FullInvariant U (r.stateAt k))
    (hgp : GoodPairAt (r.stateAt k) i d)
    (hnext₁ : NextFlipIs r k (sideNeighbor i d) d)
    (hnext₂ : NextFlipIs r k (sideNeighbor i (oppSide d)) (oppSide d)) :
    HitsWithin r time k (5 * ℓ.val) (fun s => InC U s ∨ HasLeaveTry s) := by
  rcases hgp with ⟨hw | hs, hf, helig₂⟩
  · -- `i` is in `⟨.wait, d⟩`: wait phase (`4ℓ`) + second phase (`1ℓ`)
    have hwait : (r.stateAt k).1.proc i = ⟨.wait, d⟩ := procState_eq hw hf
    have hsafe₂ : SafeAway r k (sideNeighbor i (oppSide d)) (oppSide d) :=
      SafeAway.of_eligible helig₂ hnext₂
    obtain ⟨m, hfirst_m, htm⟩ :=
      (claim_11_13 hn hexec hinv hwait hnext₁).first_hit hexec.time_mono
    have hno_hold : ∀ u, k ≤ u → u < m → ¬ HoldsSide (r.stateAt u) i (oppSide d) := by
      intro u hku hum
      have hpu : (r.stateAt u).1.proc i = ⟨.wait, d⟩ :=
        wait_persists_unless_goalWait hexec.legal hwait
          (fun v h1 h2 => hfirst_m.2.2 v h1 (Nat.lt_of_le_of_lt h2 hum)) u hku le_rfl
      simp [HoldsSide, holdsSide, hpu]
    rcases hsafe₂.interval hn hexec.legal hfirst_m.1 hinv hno_hold with
      ⟨u, hku, hum, hlt⟩ | hsafe₂_m
    · have h45 : (4 : ℝ≥0) * ℓ.val ≤ 5 * ℓ.val :=
        mul_le_mul_of_nonneg_right (by norm_num) zero_le
      refine ⟨u, hku, .inr hlt, ?_⟩
      exact le_trans (hexec.time_mono hum) (le_trans htm (add_le_add_right h45 _))
    · rcases hfirst_m.2.1 with hC | hL | ⟨hsec_m, hf_m⟩
      · have h45 : (4 : ℝ≥0) * ℓ.val ≤ 5 * ℓ.val :=
          mul_le_mul_of_nonneg_right (by norm_num) zero_le
        exact ⟨m, hfirst_m.1, .inl hC, le_trans htm (add_le_add_right h45 _)⟩
      · have h45 : (4 : ℝ≥0) * ℓ.val ≤ 5 * ℓ.val :=
          mul_le_mul_of_nonneg_right (by norm_num) zero_le
        exact ⟨m, hfirst_m.1, .inr hL, le_trans htm (add_le_add_right h45 _)⟩
      · have hinv_m := fullInvariant_ge hn hexec.legal hfirst_m.1 hinv
        obtain ⟨m₂, hm₂, hlt₂, htm₂⟩ :=
          claim_11_14 hn hexec hinv_m (procState_eq hsec_m hf_m) hsafe₂_m
        refine ⟨m₂, le_trans hfirst_m.1 hm₂, .inr hlt₂, ?_⟩
        calc
          time m₂ ≤ time m + 1 * ℓ.val := htm₂
          _ ≤ (time k + 4 * ℓ.val) + 1 * ℓ.val := add_le_add_left htm _
          _ = time k + 5 * ℓ.val := by ring
  · -- `i` is already in `⟨.second, d⟩`: `1ℓ ≤ 5ℓ`
    have hsafe₂ : SafeAway r k (sideNeighbor i (oppSide d)) (oppSide d) :=
      SafeAway.of_eligible helig₂ hnext₂
    have hhit := claim_11_14 hn hexec hinv (procState_eq hs hf) hsafe₂
    exact (hhit.weaken fun _ => .inr).mono_bound
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

/-- Pure state-dependent selection of the two distinct neighbors' away orientations
for Stage 4 (`n ≥ 3` guarantees `sideNeighbor i d ≠ sideNeighbor i (oppSide d)`). -/
noncomputable def stage4Target (hn : 3 ≤ n) (s : Config U) : FlipTarget n := by
  classical
  exact
    if hgp : GoodPair s then
      let i := Classical.choose hgp
      let d := Classical.choose (Classical.choose_spec hgp)
      ⟨(sideNeighbor i d, d), some (sideNeighbor i (oppSide d), oppSide d), by
        intro q hq; cases hq; exact sideNeighbor_ne_oppSide hn i d⟩
    else
      ⟨(⟨0, by omega⟩, .right), none, by intro _ h; cases h⟩

/-- Uniform two-process promise pair for Stage 4 (`1/4` fresh-bit contract). -/
noncomputable def stage4Pair (hn : 3 ≤ n) (s : Config U) : FlipPair n :=
  (stage4Target hn s).toPair (by omega)

/-- **Stage 4 (Lynch Lemma 11.12 + Claims 11.13–11.15, bound `5ℓ`, 2 distinct promises)**:
From any reachable `L ∨ GoodPair` boundary honoring `stage4Target hn (r.stateAt k)`,
within `5ℓ` the run reaches `C` or `L`. -/
theorem lemma_11_12 (hn : 3 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} (hinv : FullInvariant U (r.stateAt k))
    (hLG : HasLeaveTry (r.stateAt k) ∨ GoodPair (r.stateAt k))
    (hhon : HonorsFlipTarget r k (stage4Target hn (r.stateAt k))) :
    HitsWithin r time k (5 * ℓ.val) (fun s => InC U s ∨ HasLeaveTry s) := by
  classical
  rcases hLG with hL | hgp
  · exact HitsWithin.of_now (.inr hL)
  · have hhon' := hhon
    simp only [stage4Target, dite_eq_left hgp, HonorsFlipTarget] at hhon'
    let i := Classical.choose hgp
    let d := Classical.choose (Classical.choose_spec hgp)
    have hi : GoodPairAt (r.stateAt k) i d := Classical.choose_spec (Classical.choose_spec hgp)
    exact claim_11_15 (by omega) hexec hinv hi hhon'.1 (hhon'.2 _ rfl)

end Stage4

/-! ### 8. Stage 5 — Lemma 11.8 (`1 * ℓ`, Deterministic) -/

section Stage5

variable {n : Nat} {U : Collection (sig n)}
variable {P : TaskPartition (closed (machine n) U)}
variable {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0} {ℓ : Duration}

/-- **Stage 5 (Lynch Lemma 11.8, bound `1ℓ`, deterministic)**:
From any reachable `C ∨ L` boundary, within `ℓ` some user is in `C`. -/
theorem lemma_11_8 (hn : 2 ≤ n) (hexec : TimedExec P r time ℓ)
    {k : Nat} (hinv : FullInvariant U (r.stateAt k))
    (hCL : InC U (r.stateAt k) ∨ HasLeaveTry (r.stateAt k)) :
    HitsWithin r time k (1 * ℓ.val) (InC U) := by
  rcases hCL with hC | ⟨i, hlt⟩
  · exact HitsWithin.of_now hC
  · obtain ⟨e, op, t, hfirst, hte, hstay, _, hctrl, hstep, hpost⟩ :=
      first_owned_within hexec hinv (by rw [hlt]; simp [activePC])
    have hke : k ≤ e := hfirst.1
    have hproc_e := hstay e hfirst.1 le_rfl
    have hlt_e : ((r.stateAt e).1.proc i).pc = .leaveTry := by rw [hproc_e, hlt]
    have hq := (controlled_step_of_leaveTry hlt_e hctrl hstep).2
    have hinv' := fullInvariant_ge hn hexec.legal (m := e + 1) (by omega) hinv
    have hC : InC U (r.stateAt (e + 1)) :=
      (inC_iff_exists_crit hinv').mpr ⟨i, by rw [hpost, hq]⟩
    refine ⟨e + 1, by omega, hC, ?_⟩
    simpa [one_mul] using hte

end Stage5

/-! ### 9. Timed Stage Contracts and Composed Stopping Windows -/

section Contracts

variable {n : Nat} {U : Collection (sig n)}
variable (P : TaskPartition (closed (machine n) U)) (ℓ : Duration)

/-- Deterministic timed-stage contract across all reachable-invariant boundaries. -/
def DeterministicStage (B : ℝ≥0) (Pre Post : Config U → Prop) : Prop :=
  ∀ r time, TimedExec P r time ℓ → ∀ k,
    FullInvariant U (r.stateAt k) → Pre (r.stateAt k) →
    HitsWithin r time k B Post

/-- Probabilistic timed-stage contract parameterized by a pure state-dependent
pair of two distinct next-flip promises (giving a `≥ 1/4` fresh-bit lower bound). -/
def ProbabilisticStage (B : ℝ≥0) (Pre Post : Config U → Prop)
    (choose : Config U → FlipPair n) : Prop :=
  ∀ r time, TimedExec P r time ℓ → ∀ k,
    FullInvariant U (r.stateAt k) → Pre (r.stateAt k) →
    HonorsFlipPair r k (choose (r.stateAt k)) →
    HitsWithin r time k B Post

/-- Sequential composition of two deterministic stages with an early-exit predicate. -/
theorem DeterministicStage.comp_or_early (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    {ℓ : Duration} {B₁ B₂ : ℝ≥0} {Pre Early Mid Target : Config U → Prop}
    (h₁ : DeterministicStage P ℓ B₁ Pre (fun s => Early s ∨ Mid s))
    (h₂ : DeterministicStage P ℓ B₂ Mid (fun s => Early s ∨ Target s)) :
    DeterministicStage P ℓ (B₁ + B₂) Pre (fun s => Early s ∨ Target s) := by
  intro r time hexec k hinv hpre
  exact (h₁ r time hexec k hinv hpre).compose_or_early fun m hkm hmid =>
    h₂ r time hexec m (fullInvariant_ge hn hexec.legal hkm hinv) hmid

/-- Post-composition of a probabilistic stage with a deterministic suffix. -/
theorem ProbabilisticStage.comp_det_or_early (hn : 2 ≤ n)
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration} {B₁ B₂ : ℝ≥0}
    {Pre Early Mid Target : Config U → Prop} {choose : Config U → FlipPair n}
    (h₁ : ProbabilisticStage P ℓ B₁ Pre (fun s => Early s ∨ Mid s) choose)
    (h₂ : DeterministicStage P ℓ B₂ Mid (fun s => Early s ∨ Target s)) :
    ProbabilisticStage P ℓ (B₁ + B₂) Pre (fun s => Early s ∨ Target s) choose := by
  intro r time hexec k hinv hpre hhon
  exact (h₁ r time hexec k hinv hpre hhon).compose_or_early fun m hkm hmid =>
    h₂ r time hexec m (fullInvariant_ge hn hexec.legal hkm hinv) hmid

/-- Stage 1 contract (`3ℓ`, deterministic). -/
theorem stage1_contract (hn : 3 ≤ n) :
    DeterministicStage P ℓ (3 * ℓ.val) (InT U)
      (fun s => InC U s ∨ (InT U s ∧ AllRT U s)) :=
  fun _ _ hexec _ hinv hT => lemma_11_9 (by omega) hexec hinv hT

/-- Stage 2 contract (`3ℓ`, deterministic). -/
theorem stage2_contract (hn : 3 ≤ n) :
    DeterministicStage P ℓ (3 * ℓ.val) (fun s => InT U s ∧ AllRT U s)
      (fun s => InC U s ∨ ((HasFlip s ∨ HasLeaveTry s) ∧ AllRT U s)) :=
  fun _ _ hexec _ hinv ⟨hT, hRT⟩ => lemma_11_10_with_allRT (by omega) hexec hinv hT hRT

/-- Stage 3 contract (`2ℓ`, 2 distinct promises via `stage3Pair`). -/
theorem stage3_contract (hn : 3 ≤ n) :
    ProbabilisticStage P ℓ (2 * ℓ.val)
      (fun s => (HasFlip s ∨ HasLeaveTry s) ∧ AllRT U s)
      (fun s => InC U s ∨ HasLeaveTry s ∨ GoodPair s)
      (stage3Pair hn) :=
  fun _ _ hexec _ hinv ⟨hFL, hRT⟩ hhon =>
    lemma_11_11 hn hexec hinv hFL hRT (honorsFlipTarget_of_pair (by omega) hhon)

/-- Stage 4 contract (`5ℓ`, 2 distinct promises via `stage4Pair`). -/
theorem stage4_contract (hn : 3 ≤ n) :
    ProbabilisticStage P ℓ (5 * ℓ.val)
      (fun s => HasLeaveTry s ∨ GoodPair s)
      (fun s => InC U s ∨ HasLeaveTry s)
      (stage4Pair hn) :=
  fun _ _ hexec _ hinv hLG hhon =>
    lemma_11_12 hn hexec hinv hLG (honorsFlipTarget_of_pair (by omega) hhon)

/-- Stage 5 contract (`1ℓ`, deterministic). -/
theorem stage5_contract (hn : 3 ≤ n) :
    DeterministicStage P ℓ (1 * ℓ.val)
      (fun s => InC U s ∨ HasLeaveTry s) (InC U) :=
  fun _ _ hexec _ hinv hCL => lemma_11_8 (by omega) hexec hinv hCL

/-- Composed deterministic prefix (Stages 1 + 2, bound `6ℓ`). -/
theorem stage12_contract (hn : 3 ≤ n) :
    DeterministicStage P ℓ (6 * ℓ.val) (InT U)
      (fun s => InC U s ∨ ((HasFlip s ∨ HasLeaveTry s) ∧ AllRT U s)) := by
  have h := (stage1_contract P ℓ hn).comp_or_early (by omega) (stage2_contract P ℓ hn)
  have h6 : 3 * ℓ.val + 3 * ℓ.val = 6 * ℓ.val := by ring
  rwa [h6] at h

/-- Composed probabilistic suffix (Stages 4 + 5, bound `6ℓ`, 2 distinct promises). -/
theorem stage45_contract (hn : 3 ≤ n) :
    ProbabilisticStage P ℓ (6 * ℓ.val)
      (fun s => HasLeaveTry s ∨ GoodPair s) (InC U)
      (stage4Pair hn) := by
  intro r time hexec k hinv hLG hhon
  have h4 := stage4_contract P ℓ hn r time hexec k hinv hLG hhon
  have h5 := h4.trans fun m hkm hCL =>
    stage5_contract P ℓ hn r time hexec m (fullInvariant_ge (by omega) hexec.legal hkm hinv) hCL
  have h6 : 5 * ℓ.val + 1 * ℓ.val = 6 * ℓ.val := by ring
  rwa [h6] at h5

/-- Full two-window stopping contract (`6ℓ + 2ℓ + 6ℓ = 14ℓ`) for deriving the
`1/16 = (1/4) * (1/4)` progress bound from two fresh two-bit draw windows at
observed stopping boundaries `m₁` and `m₂`. -/
theorem full_cycle_stopping_windows (hn : 3 ≤ n)
    {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0}
    (hexec : TimedExec P r time ℓ)
    {k : Nat} (hinv : FullInvariant U (r.stateAt k))
    (hT : InT U (r.stateAt k)) :
    ∃ m₁,
      FirstFrom (fun u => InC U (r.stateAt u) ∨
        ((HasFlip (r.stateAt u) ∨ HasLeaveTry (r.stateAt u)) ∧ AllRT U (r.stateAt u))) k m₁ ∧
      time m₁ ≤ time k + 6 * ℓ.val ∧
      (HonorsFlipPair r m₁ (stage3Pair hn (r.stateAt m₁)) →
        ∃ m₂,
          FirstFrom (fun u => InC U (r.stateAt u) ∨
            HasLeaveTry (r.stateAt u) ∨ GoodPair (r.stateAt u)) m₁ m₂ ∧
          time m₂ ≤ time k + 8 * ℓ.val ∧
          (HonorsFlipPair r m₂ (stage4Pair hn (r.stateAt m₂)) →
            HitsWithin r time k (14 * ℓ.val) (InC U))) := by
  obtain ⟨m₁, hfirst₁, htm₁⟩ :=
    (stage12_contract P ℓ hn r time hexec k hinv hT).first_hit hexec.time_mono
  refine ⟨m₁, hfirst₁, htm₁, fun hhon₃ => ?_⟩
  have hinv₁ := fullInvariant_ge (by omega) hexec.legal hfirst₁.1 hinv
  have hhit₂ : HitsWithin r time m₁ (2 * ℓ.val)
      (fun s => InC U s ∨ HasLeaveTry s ∨ GoodPair s) := by
    rcases hfirst₁.2.1 with hC | hFL
    · exact HitsWithin.of_now (.inl hC)
    · exact stage3_contract P ℓ hn r time hexec m₁ hinv₁ hFL hhon₃
  obtain ⟨m₂, hfirst₂, htm₂⟩ := hhit₂.first_hit hexec.time_mono
  have htm₂_k : time m₂ ≤ time k + 8 * ℓ.val := by
    calc
      time m₂ ≤ time m₁ + 2 * ℓ.val := htm₂
      _ ≤ (time k + 6 * ℓ.val) + 2 * ℓ.val := add_le_add_left htm₁ _
      _ = time k + 8 * ℓ.val := by ring
  refine ⟨m₂, hfirst₂, htm₂_k, fun hhon₄ => ?_⟩
  have hinv₂ := fullInvariant_ge (by omega) hexec.legal hfirst₂.1 hinv₁
  rcases hfirst₂.2.1 with hC | hLG
  · have h8_14 : (8 : ℝ≥0) * ℓ.val ≤ 14 * ℓ.val :=
      mul_le_mul_of_nonneg_right (by norm_num) zero_le
    exact ⟨m₂, le_trans hfirst₁.1 hfirst₂.1, hC,
      le_trans htm₂_k (add_le_add_right h8_14 _)⟩
  · obtain ⟨m₃, hm₂₃, hC₃, htm₃⟩ :=
      stage45_contract P ℓ hn r time hexec m₂ hinv₂ hLG hhon₄
    refine ⟨m₃, le_trans (le_trans hfirst₁.1 hfirst₂.1) hm₂₃, hC₃, ?_⟩
    calc
      time m₃ ≤ time m₂ + 6 * ℓ.val := htm₃
      _ ≤ (time k + 8 * ℓ.val) + 6 * ℓ.val := add_le_add_left htm₂_k _
      _ = time k + 14 * ℓ.val := by ring

/-- Entry point for any reachable boundary `k` (via `fullInvariant_of_reachable`). -/
theorem full_cycle_stopping_windows_of_reachable (hn : 3 ≤ n)
    {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0}
    (hexec : TimedExec P r time ℓ)
    {k : Nat} (hreach : Reachable (machine n) U (r.stateAt k))
    (hT : InT U (r.stateAt k)) :
    ∃ m₁,
      FirstFrom (fun u => InC U (r.stateAt u) ∨
        ((HasFlip (r.stateAt u) ∨ HasLeaveTry (r.stateAt u)) ∧ AllRT U (r.stateAt u))) k m₁ ∧
      time m₁ ≤ time k + 6 * ℓ.val ∧
      (HonorsFlipPair r m₁ (stage3Pair hn (r.stateAt m₁)) →
        ∃ m₂,
          FirstFrom (fun u => InC U (r.stateAt u) ∨
            HasLeaveTry (r.stateAt u) ∨ GoodPair (r.stateAt u)) m₁ m₂ ∧
          time m₂ ≤ time k + 8 * ℓ.val ∧
          (HonorsFlipPair r m₂ (stage4Pair hn (r.stateAt m₂)) →
            HitsWithin r time k (14 * ℓ.val) (InC U))) :=
  full_cycle_stopping_windows P ℓ hn hexec (fullInvariant_of_reachable hn hreach) hT

/-- Entry point for any boundary `k` along an initialized legal timed run `TimedRun`. -/
theorem full_cycle_stopping_windows_of_timedRun (hn : 3 ≤ n)
    {r : Path (Config U) (Label (sig n))} {time : Nat → ℝ≥0}
    (hrun : TimedRun P r time ℓ)
    {k : Nat} (hT : InT U (r.stateAt k)) :
    ∃ m₁,
      FirstFrom (fun u => InC U (r.stateAt u) ∨
        ((HasFlip (r.stateAt u) ∨ HasLeaveTry (r.stateAt u)) ∧ AllRT U (r.stateAt u))) k m₁ ∧
      time m₁ ≤ time k + 6 * ℓ.val ∧
      (HonorsFlipPair r m₁ (stage3Pair hn (r.stateAt m₁)) →
        ∃ m₂,
          FirstFrom (fun u => InC U (r.stateAt u) ∨
            HasLeaveTry (r.stateAt u) ∨ GoodPair (r.stateAt u)) m₁ m₂ ∧
          time m₂ ≤ time k + 8 * ℓ.val ∧
          (HonorsFlipPair r m₂ (stage4Pair hn (r.stateAt m₂)) →
            HitsWithin r time k (14 * ℓ.val) (InC U))) :=
  full_cycle_stopping_windows P ℓ hn hrun.toTimedExec (hrun.fullInvariant_at (by omega) k) hT

end Contracts

end DistributedAlgorithms.ResourceAllocation.LehmannRabin

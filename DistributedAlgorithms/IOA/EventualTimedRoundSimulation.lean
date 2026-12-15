import DistributedAlgorithms.IOA.EventualDistributedClock
import DistributedAlgorithms.IOA.EventualRoundLocking
import DistributedAlgorithms.IOA.EventualRealTimeCuts

namespace DistributedAlgorithms.IOA.EventualTimedRoundSimulation

/-!
# Clock-Driven Tagged Round Simulation and Algorithm A Transfer

This module implements a purely local, clock-driven tagged round simulator layered on top
of the crash-stop eventual distributed clock (`EventualDistributedClock`) and transfers
the safety and termination theorems of Algorithm A (`EventualRoundLocking`) for crash-stop
executions with `2 * f < n`.

Key components:
1. **Boundary Schedules & First Servicing Cuts**: strictly increasing round boundaries
   `B : Nat → Nat` (accounting for arbitrary initial offsets `B 0`), computable boundary
   crossing search `targetRound`, fixed-width schedules under known bounds, and growing-width
   schedules under unknown fixed bounds.
2. **Purely Local Tagged Round Simulator**: generic `RoundAlgo`, local inbox buffer keeping
   early packets and ignoring late packets, ordered boundary-crossing execution
   `visitCrossings` / `simServiceStep`, physical tagged transport `TaggedExecution` (with
   strict cut causality, self-delivery, and arbitrary partial directed sends on crash),
   induced round activity `inducedAlive`, and induced round mask `inducedMask`.
3. **Abstract Local Round-Machine Equivalence**: `simState_equiv_abstractRun` proves that
   at every physical cut `t` and process `p`, the physical simulator's local state agrees
   exactly with the abstract round machine `abstractRun` driven by `inducedMask`.
4. **Clock-Window Timing Proof (`eventual_round_delivery`)**: derives eventual all-to-all
   survivor round delivery from `EventualTiming` (eventual skew `T.roundBound + 1`, global
   upper rate at most `1` per cut, and global lower rate), with instantiations for both
   fixed widths (known bounds) and growing widths (unknown fixed bounds).
5. **Algorithm A Factoring & Consensus Transfer**: factors Algorithm A into local stage
   transitions (`algARoundAlgo`), proves exact agreement with `EventualRoundLocking.runState`,
   and transfers decision persistence, uniform agreement, unanimous/initial validity, and
   eventual termination to the physical clock-driven simulator.
-/

/-! ### Elementary Arithmetic and Well-Ordering Helpers -/

private lemma exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : ∃ k < n, P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · refine ⟨n, hn, ?_⟩
      intro k hkn hk
      exact hlt ⟨k, hkn, hk⟩

lemma alive_anti_le {n f : Nat} (E : EventualDistributedClock.Execution n f)
    {t₁ t₂ : Nat} {p : Fin n} (hle : t₁ ≤ t₂) (ha : E.alive t₂ p) :
    E.alive t₁ p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact ha
  | succ d ih => exact ih (E.alive_anti (t₁ + d) p ha)

/-! ### Round Boundary Schedules and First Servicing Cuts -/

/-- A boundary schedule `B : Nat → Nat` is strictly increasing. The initial boundary `B 0`
    may be an arbitrary offset. -/
def StrictlyIncreasing (B : Nat → Nat) : Prop :=
  ∀ r : Nat, B r < B (r + 1)

lemma boundary_mono {B : Nat → Nat} (hB : StrictlyIncreasing B) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    B r₁ ≤ B r₂ := by
  exact (strictMono_nat_of_lt_succ hB).monotone h

lemma boundary_ge_offset_add {B : Nat → Nat} (hB : StrictlyIncreasing B) (r : Nat) :
    B 0 + r ≤ B r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt := hB r
    omega

/-- Fixed-width boundary schedule with offset `offset` and width `width`. -/
def fixedBoundaries (offset width : Nat) (r : Nat) : Nat :=
  offset + r * width

lemma fixedBoundaries_strictlyIncreasing (offset width : Nat) (hw : 0 < width) :
    StrictlyIncreasing (fixedBoundaries offset width) := by
  intro r
  simp only [fixedBoundaries, Nat.add_mul, Nat.one_mul]
  omega

lemma fixedBoundaries_width (offset width r : Nat) :
    fixedBoundaries offset width (r + 1) - fixedBoundaries offset width r = width := by
  simp only [fixedBoundaries, Nat.add_mul, Nat.one_mul]
  omega

/-- Predicate stating that round widths eventually exceed every fixed bound. -/
def UnboundedWidths (B : Nat → Nat) : Prop :=
  ∀ W : Nat, ∃ r₀ : Nat, ∀ r : Nat, r₀ ≤ r → W ≤ B (r + 1) - B r

/-- Quadratic growing-width boundary schedule with arbitrary offset:
    round `r` has width `2 * r + 1`. -/
def growingBoundaries (offset : Nat) (r : Nat) : Nat :=
  offset + r * r

lemma growingBoundaries_width (offset r : Nat) :
    growingBoundaries offset (r + 1) - growingBoundaries offset r = 2 * r + 1 := by
  have hsq : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  unfold growingBoundaries
  rw [hsq]
  omega

lemma growingBoundaries_strictlyIncreasing (offset : Nat) :
    StrictlyIncreasing (growingBoundaries offset) := by
  intro r
  have hw := growingBoundaries_width offset r
  omega

lemma growingBoundaries_unboundedWidths (offset : Nat) :
    UnboundedWidths (growingBoundaries offset) := by
  intro W
  refine ⟨W, ?_⟩
  intro r hr
  rw [growingBoundaries_width]
  omega

/-- Computable bounded search for the least round `r` with `c < B r`. -/
def targetRoundAux (B : Nat → Nat) (c : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r =>
    if B r ≤ c then targetRoundAux B c fuel (r + 1) else r

/-- Computable smallest round `r` not yet reached by local clock `c` (`c < B r`). -/
def targetRound (B : Nat → Nat) (c : Nat) : Nat :=
  targetRoundAux B c (c + 1) 0

private lemma targetRoundAux_ge (B : Nat → Nat) (c fuel r0 : Nat) :
    r0 ≤ targetRoundAux B c fuel r0 := by
  induction fuel generalizing r0 with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold targetRoundAux
    by_cases h : B r0 ≤ c
    · rw [ite_eq_left h]
      exact le_trans (Nat.le_succ r0) (ih (r0 + 1))
    · rw [ite_eq_right h]

private lemma targetRoundAux_spec {B : Nat → Nat} (hB : StrictlyIncreasing B)
    (c fuel r0 : Nat) (hbound : c < B (r0 + fuel)) :
    ∀ r, r0 ≤ r → (B r ≤ c ↔ r < targetRoundAux B c fuel r0) := by
  induction fuel generalizing r0 with
  | zero =>
    intro r hr
    unfold targetRoundAux
    have hle : B r0 ≤ B r := boundary_mono hB hr
    simp only [Nat.add_zero] at hbound
    constructor <;> intro h <;> omega
  | succ fuel ih =>
    intro r hr
    unfold targetRoundAux
    by_cases h0 : B r0 ≤ c
    · rw [ite_eq_left h0]
      have hbound' : c < B ((r0 + 1) + fuel) := by
        have heq : (r0 + 1) + fuel = r0 + (fuel + 1) := by omega
        rw [heq]
        exact hbound
      by_cases heq : r = r0
      · subst r
        have hge : r0 + 1 ≤ targetRoundAux B c fuel (r0 + 1) :=
          targetRoundAux_ge B c fuel (r0 + 1)
        constructor
        · intro _; omega
        · intro _; exact h0
      · exact ih (r0 + 1) hbound' r (by omega)
    · rw [ite_eq_right h0]
      have hle : B r0 ≤ B r := boundary_mono hB hr
      constructor <;> intro h <;> omega

/-- Exact characterization of `targetRound`: boundary `B r` has been met by clock `c`
    iff `r < targetRound B c`. -/
theorem targetRound_spec {B : Nat → Nat} (hB : StrictlyIncreasing B) (c r : Nat) :
    B r ≤ c ↔ r < targetRound B c := by
  unfold targetRound
  have hbound : c < B (0 + (c + 1)) := by
    have hge := boundary_ge_offset_add hB (c + 1)
    simpa using (show c < B (c + 1) by omega)
  exact targetRoundAux_spec hB c (c + 1) 0 hbound r (Nat.zero_le r)

/-- `IsFirstServiceAt E B r p t` holds iff `t` is process `p`'s first service cut at which
    its old local clock `E.clock t p` meets boundary `B r`. -/
def IsFirstServiceAt {n f : Nat} (E : EventualDistributedClock.Execution n f)
    (B : Nat → Nat) (r : Nat) (p : Fin n) (t : Nat) : Prop :=
  E.service t p ∧ B r ≤ E.clock t p ∧
    ∀ t', t' < t → E.service t' p → E.clock t' p < B r

lemma isFirstServiceAt_unique {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {r : Nat} {p : Fin n} {t₁ t₂ : Nat}
    (h₁ : IsFirstServiceAt E B r p t₁) (h₂ : IsFirstServiceAt E B r p t₂) :
    t₁ = t₂ := by
  by_cases hlt : t₁ < t₂
  · have hlt' := h₂.2.2 t₁ hlt h₁.1
    have hge := h₁.2.1
    omega
  · by_cases hgt : t₂ < t₁
    · have hlt' := h₁.2.2 t₂ hgt h₂.1
      have hge := h₂.2.1
      omega
    · omega

lemma exists_first_service {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {r : Nat} {p : Fin n}
    (hex : ∃ t, E.service t p ∧ B r ≤ E.clock t p) :
    ∃ t, IsFirstServiceAt E B r p t := by
  obtain ⟨t, ht, hmin⟩ := exists_min_nat (fun t => E.service t p ∧ B r ≤ E.clock t p) hex
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro t' hlt hs'
  have hnot := hmin t' hlt
  by_contra hge
  exact hnot ⟨hs', by omega⟩

lemma isFirstServiceAt_le_of_service {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {r : Nat} {p : Fin n} {t t' : Nat}
    (hfirst : IsFirstServiceAt E B r p t) (hs : E.service t' p) (hclk : B r ≤ E.clock t' p) :
    t ≤ t' := by
  by_contra hlt
  have h := hfirst.2.2 t' (by omega) hs
  omega

/-! ### Generic Purely Local Tagged Round Simulator -/

/-- A tagged round packet carrying round number `round`, sender `sender`, and payload `payload`. -/
structure TaggedPacket (n : Nat) (M : Type) where
  round : Nat
  sender : Fin n
  payload : M
deriving DecidableEq, Repr

/-- Purely local synchronous round algorithm specification:
    initial local state, outgoing packet computed upon entering round `r`,
    and local state transition upon finalizing round `r` from its received inbox. -/
structure RoundAlgo (n : Nat) (σ M : Type) where
  init : Fin n → σ
  send : Fin n → Nat → σ → M
  finalize : Fin n → Nat → σ → (Fin n → Option M) → σ

/-- Abstract synchronous execution of `algo` driven by an exact per-round directed mask. -/
def abstractRun {n : Nat} {σ M : Type} (algo : RoundAlgo n σ M)
    (mask : Nat → Fin n → Fin n → Bool) : Nat → Fin n → σ
  | 0, p => algo.init p
  | r + 1, p =>
    let cur := abstractRun algo mask r
    algo.finalize p r (cur p) (fun q =>
      if mask r q p = true then some (algo.send q r (cur q)) else none)

/-- Local state of one process running the clock-driven tagged round simulator. -/
structure SimLocalState (n : Nat) (σ M : Type) where
  /-- Smallest round not yet entered (`0` before round `0`; `r + 1` while round `r` is open). -/
  nextRound : Nat
  /-- Current local state of the simulated round algorithm. -/
  algoState : σ
  /-- Local inbox buffer storing packets for the active round and early future rounds. -/
  inbox : Nat → Fin n → Option M

/-- Initial local simulator state for process `p`. -/
def simInitState {n : Nat} {σ M : Type} (algo : RoundAlgo n σ M) (p : Fin n) :
    SimLocalState n σ M where
  nextRound := 0
  algoState := algo.init p
  inbox := fun _ _ => none

/-- Incorporate a single inbound tagged packet into the local buffer.
    Late packets (`pkt.round < completedRounds`) are ignored; active and early packets are kept. -/
def incorporateOne {n : Nat} {M : Type} (completedRounds : Nat)
    (inbox : Nat → Fin n → Option M) (pkt : TaggedPacket n M) :
    Nat → Fin n → Option M :=
  if completedRounds ≤ pkt.round then
    fun r q => if r = pkt.round ∧ q = pkt.sender then some pkt.payload else inbox r q
  else
    inbox

/-- Incorporate a batch of inbound tagged packets into the local buffer. -/
def incorporatePackets {n : Nat} {M : Type} (completedRounds : Nat)
    (inbox : Nat → Fin n → Option M) (pkts : List (TaggedPacket n M)) :
    Nat → Fin n → Option M :=
  pkts.foldl (incorporateOne completedRounds) inbox

/-- Clear the buffer slot of a just-finalized round. -/
def clearRoundInbox {n : Nat} {M : Type} (rClear : Nat)
    (inbox : Nat → Fin n → Option M) : Nat → Fin n → Option M :=
  fun r q => if r = rClear then none else inbox r q

/-- Visit `steps` newly crossed boundaries starting at round `r` in increasing order:
    finalizing prior round `r - 1` (if `r > 0`) from `inbox (r - 1)`, clearing that slot,
    and emitting the tagged packet `(r, algo.send p r st')` for round `r`. -/
def visitCrossings {n : Nat} {σ M : Type} (algo : RoundAlgo n σ M) (p : Fin n)
    (inbox : Nat → Fin n → Option M) :
    Nat → Nat → σ → (σ × (Nat → Fin n → Option M) × List (Nat × M))
  | 0, _, st => (st, inbox, [])
  | steps + 1, r, st =>
    let st' :=
      match r with
      | 0 => st
      | rPrev + 1 => algo.finalize p rPrev st (inbox rPrev)
    let inboxAfter :=
      match r with
      | 0 => inbox
      | rPrev + 1 => clearRoundInbox rPrev inbox
    let msg := algo.send p r st'
    let res := visitCrossings algo p inboxAfter steps (r + 1) st'
    (res.1, res.2.1, (r, msg) :: res.2.2)

/-- Purely local service transition of the clock-driven tagged round simulator.
    Inspects only `B`, process id `p`, own old clock `localClock`, own local state `st`,
    and inbound tagged packets `inbound`. -/
def simServiceStep {n : Nat} {σ M : Type} (B : Nat → Nat) (algo : RoundAlgo n σ M)
    (p : Fin n) (localClock : Nat) (st : SimLocalState n σ M)
    (inbound : List (TaggedPacket n M)) :
    SimLocalState n σ M × List (Nat × M) :=
  let completed := st.nextRound - 1
  let inbox' := incorporatePackets completed st.inbox inbound
  let target := targetRound B localClock
  let steps := target - st.nextRound
  let res := visitCrossings algo p inbox' steps st.nextRound st.algoState
  ({ nextRound := max st.nextRound target
     algoState := res.1
     inbox := res.2.1 },
   res.2.2)

/-- Deterministic physical-cut state trace of the local round simulator driven by clock
    execution `E` and inbound tagged packet batches `taggedConsumed`. -/
noncomputable def simStateOf {n f : Nat} {σ M : Type}
    (E : EventualDistributedClock.Execution n f)
    (B : Nat → Nat) (algo : RoundAlgo n σ M)
    (taggedConsumed : Nat → Fin n → List (TaggedPacket n M)) :
    Nat → Fin n → SimLocalState n σ M
  | 0, p => simInitState algo p
  | t + 1, p =>
    letI := Classical.propDecidable (E.service t p)
    if E.service t p then
      (simServiceStep B algo p (E.clock t p)
        (simStateOf E B algo taggedConsumed t p) (taggedConsumed t p)).1
    else
      simStateOf E B algo taggedConsumed t p

/-- Outgoing tagged `(round, payload)` packets emitted by process `p` at cut `t`. -/
noncomputable def emittedOf {n f : Nat} {σ M : Type}
    (E : EventualDistributedClock.Execution n f)
    (B : Nat → Nat) (algo : RoundAlgo n σ M)
    (taggedConsumed : Nat → Fin n → List (TaggedPacket n M))
    (t : Nat) (p : Fin n) : List (Nat × M) :=
  letI := Classical.propDecidable (E.service t p)
  if E.service t p then
    (simServiceStep B algo p (E.clock t p)
      (simStateOf E B algo taggedConsumed t p) (taggedConsumed t p)).2
  else
    []

lemma simStateOf_succ_service {n f : Nat} {σ M : Type}
    (E : EventualDistributedClock.Execution n f) (B : Nat → Nat) (algo : RoundAlgo n σ M)
    (taggedConsumed : Nat → Fin n → List (TaggedPacket n M))
    (t : Nat) (p : Fin n) (hs : E.service t p) :
    simStateOf E B algo taggedConsumed (t + 1) p =
      (simServiceStep B algo p (E.clock t p)
        (simStateOf E B algo taggedConsumed t p) (taggedConsumed t p)).1 := by
  rw [simStateOf, ite_eq_left hs]

lemma simStateOf_succ_stutter {n f : Nat} {σ M : Type}
    (E : EventualDistributedClock.Execution n f) (B : Nat → Nat) (algo : RoundAlgo n σ M)
    (taggedConsumed : Nat → Fin n → List (TaggedPacket n M))
    (t : Nat) (p : Fin n) (hns : ¬ E.service t p) :
    simStateOf E B algo taggedConsumed (t + 1) p =
      simStateOf E B algo taggedConsumed t p := by
  rw [simStateOf, ite_eq_right hns]

lemma emittedOf_service {n f : Nat} {σ M : Type}
    (E : EventualDistributedClock.Execution n f) (B : Nat → Nat) (algo : RoundAlgo n σ M)
    (taggedConsumed : Nat → Fin n → List (TaggedPacket n M))
    (t : Nat) (p : Fin n) (hs : E.service t p) :
    emittedOf E B algo taggedConsumed t p =
      (simServiceStep B algo p (E.clock t p)
        (simStateOf E B algo taggedConsumed t p) (taggedConsumed t p)).2 := by
  unfold emittedOf
  exact ite_eq_left hs

lemma emittedOf_stutter {n f : Nat} {σ M : Type}
    (E : EventualDistributedClock.Execution n f) (B : Nat → Nat) (algo : RoundAlgo n σ M)
    (taggedConsumed : Nat → Fin n → List (TaggedPacket n M))
    (t : Nat) (p : Fin n) (hns : ¬ E.service t p) :
    emittedOf E B algo taggedConsumed t p = [] := by
  unfold emittedOf
  exact ite_eq_right hns

/-- Physical tagged-packet transport layered over clock execution `E` and local round
    algorithm `algo`. Mirrors `EventualDistributedClock.Execution`: strict cut causality
    (`t_s < t_d`, same-cut sends unusable), self-delivery included, surviving entering
    services broadcast to all recipients, crashing services may send to an arbitrary
    partial subset of recipients, and delivered packets are consumed at the recipient's
    first service cut at or after delivery. -/
structure TaggedExecution {n f : Nat}
    (E : EventualDistributedClock.Execution n f)
    (B : Nat → Nat)
    {σ M : Type} (algo : RoundAlgo n σ M) where
  taggedSent : Nat → Nat → Fin n → Fin n → Prop
  taggedDelivered : Nat → Nat → Nat → Fin n → Fin n → Prop
  taggedConsumed : Nat → Fin n → List (TaggedPacket n M)
  taggedSent_valid : ∀ t r p q, taggedSent t r p q → IsFirstServiceAt E B r p t
  taggedSent_surviving : ∀ t r p, IsFirstServiceAt E B r p t → E.alive (t + 1) p →
    ∀ q, taggedSent t r p q
  taggedDelivered_valid : ∀ t_s t_d r p q, taggedDelivered t_s t_d r p q →
    taggedSent t_s r p q ∧ t_s < t_d
  taggedConsumed_sound : ∀ t_c q pkt, pkt ∈ taggedConsumed t_c q →
    ∃ t_s t_d, taggedDelivered t_s t_d pkt.round pkt.sender q ∧ t_d ≤ t_c ∧
      (pkt.round, pkt.payload) ∈ emittedOf E B algo taggedConsumed t_s pkt.sender
  taggedDelivered_consumed : ∀ t_s t_d t_c r p q payload,
    taggedDelivered t_s t_d r p q →
    (r, payload) ∈ emittedOf E B algo taggedConsumed t_s p →
    t_d ≤ t_c →
    E.service t_c q →
    (∀ t', t_d ≤ t' → t' < t_c → ¬ E.service t' q) →
    TaggedPacket.mk r p payload ∈ taggedConsumed t_c q

/-- Eventual post-GST transport timing for the tagged packet channel. -/
structure TaggedTiming {n f : Nat}
    {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo)
    (T : EventualDistributedClock.EventualTiming E) : Prop where
  post_gst_tagged_delivery :
    ∀ t_s r p q, T.gst ≤ t_s → X.taggedSent t_s r p q → E.survives q →
      ∃ t_d, t_s < t_d ∧ t_d ≤ t_s + T.msgBound ∧ X.taggedDelivered t_s t_d r p q

/-- Shorthand for the simulator local state of `X` at physical cut `t` and process `p`. -/
noncomputable def simState {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (t : Nat) (p : Fin n) : SimLocalState n σ M :=
  simStateOf E B algo X.taggedConsumed t p

/-- Shorthand for the tagged packets emitted by `p` at cut `t` in execution `X`. -/
noncomputable def emitted {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (t : Nat) (p : Fin n) : List (Nat × M) :=
  emittedOf E B algo X.taggedConsumed t p

/-- Number of rounds process `p` has finalized before cut `t`. -/
noncomputable def completedRounds {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (t : Nat) (p : Fin n) : Nat :=
  (simState X t p).nextRound - 1

lemma simState_nextRound_step_le {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (t : Nat) (p : Fin n) :
    (simState X t p).nextRound ≤ (simState X (t + 1) p).nextRound := by
  unfold simState
  by_cases hs : E.service t p
  · rw [simStateOf_succ_service E B algo X.taggedConsumed t p hs]
    exact le_max_left _ _
  · rw [simStateOf_succ_stutter E B algo X.taggedConsumed t p hs]

lemma simState_nextRound_mono {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (p : Fin n) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (simState X t₁ p).nextRound ≤ (simState X t₂ p).nextRound := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans ih (simState_nextRound_step_le X (t₁ + d) p)

lemma completedRounds_mono {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (p : Fin n) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    completedRounds X t₁ p ≤ completedRounds X t₂ p := by
  unfold completedRounds
  have h := simState_nextRound_mono X p hle
  omega

/-! ### Induced Round Activity and Directed Delivery Masks -/

/-- Round `r` counts as alive for process `p` iff `p` actually started round `r`
    (had a service cut with old clock `≥ B r`), even if `p` crashed during round `r`. -/
noncomputable def inducedAlive {n f : Nat}
    (E : EventualDistributedClock.Execution n f) (B : Nat → Nat)
    (r : Nat) (p : Fin n) : Bool :=
  @decide (∃ t, E.service t p ∧ B r ≤ E.clock t p) (Classical.propDecidable _)

lemma inducedAlive_eq_true {n f : Nat}
    (E : EventualDistributedClock.Execution n f) (B : Nat → Nat)
    (r : Nat) (p : Fin n) :
    inducedAlive E B r p = true ↔ ∃ t, E.service t p ∧ B r ≤ E.clock t p := by
  unfold inducedAlive
  simp

/-- Clock-induced directed delivery mask for round `r`: holds iff `src` entered round `r`
    at `t_s`, `dst` closed round `r` (entered `r + 1`) at `t_c`, and `src`'s tagged round-`r`
    packet was delivered to `dst` at some `t_d ≤ t_c` (strict cut causality `t_s < t_d ≤ t_c`). -/
noncomputable def inducedMask {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (r : Nat) (src dst : Fin n) : Bool :=
  @decide
    (∃ t_s t_d t_c,
      IsFirstServiceAt E B r src t_s ∧
      IsFirstServiceAt E B (r + 1) dst t_c ∧
      X.taggedDelivered t_s t_d r src dst ∧
      t_d ≤ t_c)
    (Classical.propDecidable _)

lemma inducedMask_eq_true {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (r : Nat) (src dst : Fin n) :
    inducedMask X r src dst = true ↔
      ∃ t_s t_d t_c,
        IsFirstServiceAt E B r src t_s ∧
        IsFirstServiceAt E B (r + 1) dst t_c ∧
        X.taggedDelivered t_s t_d r src dst ∧
        t_d ≤ t_c := by
  unfold inducedMask
  simp

/-- Induced `EventualRoundLocking.Schedule` extracted from tagged receipts of `X`. -/
noncomputable def inducedSchedule {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) : EventualRoundLocking.Schedule n where
  alive := fun r p => inducedAlive E B r p
  mask1 := fun s p q => inducedMask X (4 * s) p q
  mask2 := fun s p q => inducedMask X (4 * s + 1) p q
  mask3 := fun s p q => inducedMask X (4 * s + 2) p q
  mask4 := fun s p q => inducedMask X (4 * s + 3) p q

theorem inducedSchedule_crashPermanent {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B) :
    EventualRoundLocking.CrashPermanent (inducedSchedule X) := by
  intro r₁ r₂ p hle ha
  change inducedAlive E B r₁ p = true
  change inducedAlive E B r₂ p = true at ha
  rw [inducedAlive_eq_true] at ha ⊢
  rcases ha with ⟨t, hs, hclk⟩
  exact ⟨t, hs, le_trans (boundary_mono hB hle) hclk⟩

lemma inducedMask_implies_alive {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B)
    (r : Nat) (src dst : Fin n) (hm : inducedMask X r src dst = true) :
    inducedAlive E B r src = true ∧ inducedAlive E B r dst = true := by
  rw [inducedMask_eq_true] at hm
  rcases hm with ⟨t_s, t_d, t_c, hsrc, hdst, _, _⟩
  constructor
  · rw [inducedAlive_eq_true]
    exact ⟨t_s, hsrc.1, hsrc.2.1⟩
  · rw [inducedAlive_eq_true]
    have hlt := hB r
    exact ⟨t_c, hdst.1, le_trans (Nat.le_of_lt hlt) hdst.2.1⟩

lemma delivered_inducedMask_eq {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B)
    (r : Nat) (src dst : Fin n) :
    EventualRoundLocking.delivered (inducedAlive E B r) (inducedMask X r) src dst =
      inducedMask X r src dst := by
  cases hm : inducedMask X r src dst with
  | false =>
    simp [EventualRoundLocking.delivered, hm]
  | true =>
    rcases inducedMask_implies_alive X hB r src dst hm with ⟨hsrc, hdst⟩
    simp [EventualRoundLocking.delivered, hsrc, hdst, hm]

/-! ### Abstract Local Round-Machine Equivalence -/

private lemma incorporatePackets_some_cases {n : Nat} {M : Type}
    (completedRounds : Nat) (inbox : Nat → Fin n → Option M)
    (pkts : List (TaggedPacket n M)) (r : Nat) (q : Fin n) (m : M)
    (h : incorporatePackets completedRounds inbox pkts r q = some m) :
    inbox r q = some m ∨ (completedRounds ≤ r ∧ TaggedPacket.mk r q m ∈ pkts) := by
  induction pkts generalizing inbox with
  | nil =>
    exact Or.inl h
  | cons pkt rest ih =>
    simp only [incorporatePackets, List.foldl_cons] at h
    rcases ih (incorporateOne completedRounds inbox pkt) h with h1 | ⟨hge, hmem⟩
    · unfold incorporateOne at h1
      by_cases hc : completedRounds ≤ pkt.round
      · rw [ite_eq_left hc] at h1
        by_cases heq : r = pkt.round ∧ q = pkt.sender
        · rw [ite_eq_left heq] at h1
          rcases heq with ⟨hr, hq⟩
          have hm : pkt.payload = m := by simpa using h1
          cases pkt with
          | mk pr ps pp =>
            simp only at hr hq hm hc
            subst hr; subst hq; subst hm
            exact Or.inr ⟨hc, by simp⟩
        · rw [ite_eq_right heq] at h1
          exact Or.inl h1
      · rw [ite_eq_right hc] at h1
        exact Or.inl h1
    · exact Or.inr ⟨hge, by simp [hmem]⟩

private lemma incorporatePackets_of_inbox {n : Nat} {M : Type}
    (completedRounds : Nat) (inbox : Nat → Fin n → Option M)
    (pkts : List (TaggedPacket n M)) (r : Nat) (q : Fin n) (m : M)
    (hin : inbox r q = some m)
    (huniq : ∀ pkt ∈ pkts, pkt.round = r → pkt.sender = q → pkt.payload = m) :
    incorporatePackets completedRounds inbox pkts r q = some m := by
  induction pkts generalizing inbox with
  | nil =>
    exact hin
  | cons pkt rest ih =>
    simp only [incorporatePackets, List.foldl_cons]
    apply ih
    · unfold incorporateOne
      by_cases hc : completedRounds ≤ pkt.round
      · rw [ite_eq_left hc]
        by_cases heq : r = pkt.round ∧ q = pkt.sender
        · rw [ite_eq_left heq]
          have hpay := huniq pkt (by simp) heq.1.symm heq.2.symm
          rw [hpay]
        · rw [ite_eq_right heq]
          exact hin
      · rw [ite_eq_right hc]
        exact hin
    · intro pkt' hmem
      exact huniq pkt' (by simp [hmem])

private lemma incorporatePackets_of_mem {n : Nat} {M : Type}
    (completedRounds : Nat) (inbox : Nat → Fin n → Option M)
    (pkts : List (TaggedPacket n M)) (r : Nat) (q : Fin n) (m : M)
    (hge : completedRounds ≤ r) (hmem : TaggedPacket.mk r q m ∈ pkts)
    (huniq : ∀ pkt ∈ pkts, pkt.round = r → pkt.sender = q → pkt.payload = m) :
    incorporatePackets completedRounds inbox pkts r q = some m := by
  induction pkts generalizing inbox with
  | nil =>
    simp at hmem
  | cons pkt rest ih =>
    simp only [incorporatePackets, List.foldl_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · apply incorporatePackets_of_inbox
      · unfold incorporateOne
        rw [ite_eq_left hge, ite_eq_left ⟨rfl, rfl⟩]
      · intro pkt' hmem'
        exact huniq pkt' (by simp [hmem'])
    · exact ih (incorporateOne completedRounds inbox pkt) hrest
        (fun pkt' hmem' => huniq pkt' (by simp [hmem']))

private lemma visitCrossings_spec {n : Nat} {σ M : Type}
    (algo : RoundAlgo n σ M) (mask : Nat → Fin n → Fin n → Bool) (p : Fin n)
    (steps r : Nat) (st : σ) (inbox : Nat → Fin n → Option M)
    (hst : st = abstractRun algo mask (r - 1) p)
    (hinbox : ∀ r', r ≤ r' + 1 → r' + 1 < r + steps →
      inbox r' = fun q =>
        if mask r' q p = true then some (algo.send q r' (abstractRun algo mask r' q)) else none) :
    let res := visitCrossings algo p inbox steps r st
    res.1 = abstractRun algo mask (r + steps - 1) p ∧
    (∀ r', r + steps - 1 ≤ r' → res.2.1 r' = inbox r') ∧
    (∀ k m, (k, m) ∈ res.2.2 ↔
      r ≤ k ∧ k < r + steps ∧ m = algo.send p k (abstractRun algo mask k p)) := by
  induction steps generalizing r st inbox with
  | zero =>
    dsimp only [visitCrossings]
    refine ⟨?_, ?_, ?_⟩
    · simpa using hst
    · intro _ _; rfl
    · intro k m
      simp only [List.not_mem_nil, false_iff]
      omega
  | succ steps ih =>
    dsimp only [visitCrossings]
    let finish := fun r => match r with
      | 0 => st
      | rPrev + 1 => algo.finalize p rPrev st (inbox rPrev)
    have hst' : finish r = abstractRun algo mask r p := by
      cases r with
      | zero =>
        simpa [finish] using hst
      | succ rPrev =>
        have hin := hinbox rPrev (by omega) (by omega)
        have hstPrev : st = abstractRun algo mask rPrev p := by simpa using hst
        simpa [finish, abstractRun, hin] using congrArg (fun state =>
          algo.finalize p rPrev state (inbox rPrev)) hstPrev
    let st' :=
      match r with
      | 0 => st
      | rPrev + 1 => algo.finalize p rPrev st (inbox rPrev)
    let inboxAfter :=
      match r with
      | 0 => inbox
      | rPrev + 1 => clearRoundInbox rPrev inbox
    have hinboxAfter_ge : ∀ r', r ≤ r' → inboxAfter r' = inbox r' := by
      intro r' hr'
      cases r with
      | zero => rfl
      | succ rPrev =>
        funext q
        change clearRoundInbox rPrev inbox r' q = inbox r' q
        unfold clearRoundInbox
        rw [ite_eq_right (by omega)]
    have hih := ih (r + 1) st' inboxAfter
      (by simpa [st', finish] using hst')
      (by
        intro r' h1 h2
        rw [hinboxAfter_ge r' (by omega)]
        exact hinbox r' (by omega) (by omega))
    rcases hih with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have heq : r + 1 + steps - 1 = r + (steps + 1) - 1 := by omega
      simpa [heq] using h1
    · intro r' hr'
      have h2' := h2 r' (by omega)
      rw [h2', hinboxAfter_ge r' (by omega)]
    · intro k m
      change (k, m) ∈ (r, algo.send p r st') ::
        (visitCrossings algo p inboxAfter steps (r + 1) st').2.2 ↔ _
      have hsend : st' = abstractRun algo mask r p := hst'
      simp only [List.mem_cons, Prod.mk.injEq, h3]
      constructor
      · rintro (⟨hr, hm⟩ | ⟨hk1, hk2, hm⟩)
        · subst k
          exact ⟨le_rfl, by omega, hm.trans (congrArg (algo.send p r) hsend)⟩
        · exact ⟨by omega, by omega, hm⟩
      · rintro ⟨hk1, hk2, hm⟩
        by_cases heq : k = r
        · subst k
          exact Or.inl ⟨rfl, hm.trans (congrArg (algo.send p r) hsend).symm⟩
        · exact Or.inr ⟨by omega, by omega, hm⟩

private def SimInv {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (t : Nat) : Prop :=
  (∀ p r, r < (simState X t p).nextRound ↔
    ∃ t' < t, E.service t' p ∧ B r ≤ E.clock t' p) ∧
  (∀ p r q m, (simState X t p).nextRound - 1 ≤ r →
    ((simState X t p).inbox r q = some m ↔
      ∃ t_s t_d t_recv, t_recv < t ∧ E.service t_recv p ∧
        X.taggedDelivered t_s t_d r q p ∧ t_d ≤ t_recv ∧
        m = algo.send q r (abstractRun algo (inducedMask X) r q))) ∧
  (∀ p, (simState X t p).algoState =
    abstractRun algo (inducedMask X) ((simState X t p).nextRound - 1) p) ∧
  (∀ t' < t, ∀ p r m, (r, m) ∈ emitted X t' p ↔
    IsFirstServiceAt E B r p t' ∧
    m = algo.send p r (abstractRun algo (inducedMask X) r p))

private theorem simInv_holds {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B) (t : Nat) :
    SimInv X t := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p r
      change r < 0 ↔ _
      constructor
      · intro h; omega
      · rintro ⟨t', ht', _⟩; omega
    · intro p r q m _
      change none = some m ↔ _
      constructor
      · intro h; simp at h
      · rintro ⟨_, _, t_recv, ht, _⟩; omega
    · intro p
      rfl
    · intro t' ht'
      omega
  | succ t ih =>
    rcases ih with ⟨ih_nr, ih_in, ih_st, ih_emit⟩
    have hstep (p : Fin n) (hs : E.service t p) :
        (∀ r q m, (simState X (t + 1) p).nextRound - 1 ≤ r →
          ((simState X (t + 1) p).inbox r q = some m ↔
            ∃ t_s t_d, X.taggedDelivered t_s t_d r q p ∧ t_d ≤ t ∧
              m = algo.send q r (abstractRun algo (inducedMask X) r q))) ∧
        ((simState X (t + 1) p).algoState =
          abstractRun algo (inducedMask X) ((simState X (t + 1) p).nextRound - 1) p) ∧
        (∀ r m, (r, m) ∈ emitted X t p ↔
          IsFirstServiceAt E B r p t ∧
          m = algo.send p r (abstractRun algo (inducedMask X) r p)) := by
      let st := simState X t p
      let completed := st.nextRound - 1
      let inbox' := incorporatePackets completed st.inbox (X.taggedConsumed t p)
      let target := targetRound B (E.clock t p)
      have hnr_le : st.nextRound ≤ target := by
        by_contra hgt
        dsimp [st, target] at hgt
        have hlt := (ih_nr p target).mp (by omega)
        rcases hlt with ⟨t', ht', hs', hclk'⟩
        have hmono : B target ≤ E.clock t p :=
          le_trans hclk' (E.clock_mono p (Nat.le_of_lt ht'))
        have hlt2 := (targetRound_spec hB (E.clock t p) target).mp hmono
        omega
      have hconsumed_pay : ∀ pkt ∈ X.taggedConsumed t p,
          pkt.payload = algo.send pkt.sender pkt.round
            (abstractRun algo (inducedMask X) pkt.round pkt.sender) := by
        intro pkt hmem
        rcases X.taggedConsumed_sound t p pkt hmem with ⟨t_s, t_d, hdel, htd, hemit⟩
        have hlt_ts : t_s < t := by
          have hval := X.taggedDelivered_valid t_s t_d pkt.round pkt.sender p hdel
          omega
        exact ((ih_emit t_s hlt_ts pkt.sender pkt.round pkt.payload).mp hemit).2
      have hinbox'_iff : ∀ r q m, completed ≤ r →
          (inbox' r q = some m ↔
            ∃ t_s t_d, X.taggedDelivered t_s t_d r q p ∧ t_d ≤ t ∧
              m = algo.send q r (abstractRun algo (inducedMask X) r q)) := by
        intro r q m hr
        constructor
        · intro hsome
          rcases incorporatePackets_some_cases completed st.inbox (X.taggedConsumed t p) r q m hsome with
            hold | ⟨_, hmem⟩
          · rcases (ih_in p r q m hr).mp hold with ⟨t_s, t_d, t_recv, htr, _, hdel, htd, hm⟩
            exact ⟨t_s, t_d, hdel, by omega, hm⟩
          · rcases X.taggedConsumed_sound t p ⟨r, q, m⟩ hmem with ⟨t_s, t_d, hdel, htd, hemit⟩
            have hlt_ts : t_s < t := by
              have hval := X.taggedDelivered_valid t_s t_d r q p hdel
              omega
            have hm := ((ih_emit t_s hlt_ts q r m).mp hemit).2
            exact ⟨t_s, t_d, hdel, htd, hm⟩
        · rintro ⟨t_s, t_d, hdel, htd, rfl⟩
          have hlt_ts : t_s < t := by
            have hval := X.taggedDelivered_valid t_s t_d r q p hdel
            omega
          have hfirst_src : IsFirstServiceAt E B r q t_s :=
            X.taggedSent_valid t_s r q p (X.taggedDelivered_valid t_s t_d r q p hdel).1
          have hemit_src : (r, algo.send q r (abstractRun algo (inducedMask X) r q)) ∈
              emitted X t_s q :=
            (ih_emit t_s hlt_ts q r _).mpr ⟨hfirst_src, rfl⟩
          obtain ⟨t_fr, ⟨htd_fr, hs_fr⟩, hmin_fr⟩ :=
            exists_min_nat (fun t' => t_d ≤ t' ∧ E.service t' p) ⟨t, htd, hs⟩
          have hfr_le : t_fr ≤ t := by
            by_contra hgt
            exact hmin_fr t (by omega) ⟨htd, hs⟩
          by_cases hfr_lt : t_fr < t
          · have hin_old : st.inbox r q =
                some (algo.send q r (abstractRun algo (inducedMask X) r q)) :=
              (ih_in p r q _ hr).mpr ⟨t_s, t_d, t_fr, hfr_lt, hs_fr, hdel, htd_fr, rfl⟩
            exact incorporatePackets_of_inbox completed st.inbox (X.taggedConsumed t p) r q _ hin_old
              (fun pkt hmem hpr hps => by
                have hp := hconsumed_pay pkt hmem
                rw [hpr, hps] at hp
                exact hp)
          · have hfr_eq : t_fr = t := by omega
            subst hfr_eq
            have hmem : TaggedPacket.mk r q
                (algo.send q r (abstractRun algo (inducedMask X) r q)) ∈
                X.taggedConsumed t_fr p := by
              apply X.taggedDelivered_consumed t_s t_d t_fr r q p _ hdel hemit_src htd_fr hs_fr
              intro t' h1 h2 hs'
              exact hmin_fr t' h2 ⟨h1, hs'⟩
            exact incorporatePackets_of_mem completed st.inbox (X.taggedConsumed t_fr p) r q _ hr hmem
              (fun pkt hmem' hpr hps => by
                have hp := hconsumed_pay pkt hmem'
                rw [hpr, hps] at hp
                exact hp)
      have hinbox'_mask : ∀ r', st.nextRound ≤ r' + 1 →
          r' + 1 < st.nextRound + (target - st.nextRound) →
          inbox' r' = fun q =>
            if inducedMask X r' q p = true then
              some (algo.send q r' (abstractRun algo (inducedMask X) r' q))
            else none := by
        intro r' h1 h2
        have hfirst_dst : IsFirstServiceAt E B (r' + 1) p t := by
          refine ⟨hs, ?_, ?_⟩
          · exact (targetRound_spec hB (E.clock t p) (r' + 1)).mpr (by omega)
          · intro t' ht' hs'
            by_contra hge
            have hlt := (ih_nr p (r' + 1)).mpr ⟨t', ht', hs', by omega⟩
            dsimp [st, target] at h1 h2 hnr_le
            omega
        funext q
        by_cases hm : inducedMask X r' q p = true
        · rw [ite_eq_left hm]
          rw [inducedMask_eq_true] at hm
          rcases hm with ⟨t_s, t_d, t_c, _, hdst_c, hdel, htd⟩
          have htc_eq : t_c = t := isFirstServiceAt_unique hdst_c hfirst_dst
          subst htc_eq
          exact (hinbox'_iff r' q _ (by omega)).mpr ⟨t_s, t_d, hdel, htd, rfl⟩
        · rw [ite_eq_right hm]
          cases hval : inbox' r' q with
          | none => rfl
          | some m =>
            exfalso
            rcases (hinbox'_iff r' q m (by omega)).mp hval with ⟨t_s, t_d, hdel, htd, _⟩
            have hfirst_src : IsFirstServiceAt E B r' q t_s :=
              X.taggedSent_valid t_s r' q p (X.taggedDelivered_valid t_s t_d r' q p hdel).1
            have htrue : inducedMask X r' q p = true :=
              (inducedMask_eq_true X r' q p).mpr ⟨t_s, t_d, t, hfirst_src, hfirst_dst, hdel, htd⟩
            exact hm htrue
      have hvc := visitCrossings_spec algo (inducedMask X) p
        (target - st.nextRound) st.nextRound st.algoState inbox' (ih_st p) hinbox'_mask
      have hnext : (simState X (t + 1) p).nextRound = target := by
        rw [simState, simStateOf_succ_service E B algo X.taggedConsumed t p hs]
        change max st.nextRound target = target
        exact max_eq_right hnr_le
      refine ⟨?_, ?_, ?_⟩
      · intro r q m hr
        rw [hnext] at hr
        rw [simState, simStateOf_succ_service E B algo X.taggedConsumed t p hs]
        change (visitCrossings algo p inbox' (target - st.nextRound)
          st.nextRound st.algoState).2.1 r q = some m ↔ _
        have hpres := congrFun (hvc.2.1 r (by omega)) q
        rw [hpres]
        exact hinbox'_iff r q m (by dsimp [completed]; omega)
      · rw [hnext, simState, simStateOf_succ_service E B algo X.taggedConsumed t p hs]
        change (visitCrossings algo p inbox' (target - st.nextRound)
          st.nextRound st.algoState).1 = abstractRun algo (inducedMask X) (target - 1) p
        simpa only [Nat.add_sub_of_le hnr_le] using hvc.1
      · intro r m
        unfold emitted
        rw [emittedOf_service E B algo X.taggedConsumed t p hs]
        change (r, m) ∈
          (visitCrossings algo p inbox' (target - st.nextRound) st.nextRound st.algoState).2.2 ↔ _
        rw [hvc.2.2 r m]
        constructor
        · rintro ⟨hr1, hr2, hm⟩
          refine ⟨⟨hs, ?_, ?_⟩, hm⟩
          · exact (targetRound_spec hB (E.clock t p) r).mpr (by omega)
          · intro t' ht' hs'
            by_contra hge
            have hlt := (ih_nr p r).mpr ⟨t', ht', hs', by omega⟩
            change r < st.nextRound at hlt
            omega
        · rintro ⟨hfirst, hm⟩
          have hge : st.nextRound ≤ r := by
            by_contra hlt
            rcases (ih_nr p r).mp (show r < st.nextRound by omega) with ⟨t', ht', hs', hclk'⟩
            have hlt' := hfirst.2.2 t' ht' hs'
            omega
          have hlt : r < target := (targetRound_spec hB (E.clock t p) r).mp hfirst.2.1
          exact ⟨hge, by omega, hm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p r
      by_cases hs : E.service t p
      · rw [simState, simStateOf_succ_service E B algo X.taggedConsumed t p hs]
        change r < max (simState X t p).nextRound (targetRound B (E.clock t p)) ↔ _
        constructor
        · intro hlt
          by_cases h1 : r < (simState X t p).nextRound
          · rcases (ih_nr p r).mp h1 with ⟨t', ht', hs', hclk'⟩
            exact ⟨t', by omega, hs', hclk'⟩
          · have h2 : r < targetRound B (E.clock t p) := by omega
            exact ⟨t, by omega, hs, (targetRound_spec hB (E.clock t p) r).mpr h2⟩
        · rintro ⟨t', ht', hs', hclk'⟩
          by_cases heq : t' = t
          · subst heq
            have h2 : r < targetRound B (E.clock t' p) :=
              (targetRound_spec hB (E.clock t' p) r).mp hclk'
            omega
          · have h1 : r < (simState X t p).nextRound :=
              (ih_nr p r).mpr ⟨t', by omega, hs', hclk'⟩
            omega
      · rw [simState, simStateOf_succ_stutter E B algo X.taggedConsumed t p hs]
        change r < (simState X t p).nextRound ↔ _
        rw [ih_nr p r]
        constructor
        · rintro ⟨t', ht', hs', hclk'⟩
          exact ⟨t', by omega, hs', hclk'⟩
        · rintro ⟨t', ht', hs', hclk'⟩
          have hne : t' ≠ t := by intro heq; subst heq; exact hs hs'
          exact ⟨t', by omega, hs', hclk'⟩
    · intro p r q m hr
      by_cases hs : E.service t p
      · rw [(hstep p hs).1 r q m hr]
        constructor
        · rintro ⟨t_s, t_d, hdel, htd, hm⟩
          exact ⟨t_s, t_d, t, by omega, hs, hdel, htd, hm⟩
        · rintro ⟨t_s, t_d, t_recv, htr, _, hdel, htd, hm⟩
          exact ⟨t_s, t_d, hdel, by omega, hm⟩
      · have heq : simState X (t + 1) p = simState X t p :=
          simStateOf_succ_stutter E B algo X.taggedConsumed t p hs
        rw [heq] at hr ⊢
        rw [ih_in p r q m hr]
        constructor
        · rintro ⟨t_s, t_d, t_recv, htr, hs', hdel, htd, hm⟩
          exact ⟨t_s, t_d, t_recv, by omega, hs', hdel, htd, hm⟩
        · rintro ⟨t_s, t_d, t_recv, htr, hs', hdel, htd, hm⟩
          have hne : t_recv ≠ t := by intro heq; subst heq; exact hs hs'
          exact ⟨t_s, t_d, t_recv, by omega, hs', hdel, htd, hm⟩
    · intro p
      by_cases hs : E.service t p
      · exact (hstep p hs).2.1
      · have heq : simState X (t + 1) p = simState X t p :=
          simStateOf_succ_stutter E B algo X.taggedConsumed t p hs
        rw [heq]
        exact ih_st p
    · intro t' ht' p r m
      by_cases heq : t' = t
      · subst t'
        by_cases hs : E.service t p
        · exact (hstep p hs).2.2 r m
        · unfold emitted
          rw [emittedOf_stutter E B algo X.taggedConsumed t p hs]
          simp only [List.not_mem_nil, false_iff]
          rintro ⟨hfirst, _⟩
          exact hs hfirst.1
      · exact ih_emit t' (by omega) p r m

/-- Abstract local round-machine equivalence: at every physical cut `t` and every process `p`,
    the clock-driven simulator's local algorithm state equals the abstract round machine at
    `completedRounds X t p` driven by the clock-induced mask `inducedMask X`. -/
theorem simState_equiv_abstractRun {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B)
    (t : Nat) (p : Fin n) :
    (simState X t p).algoState =
      abstractRun algo (inducedMask X) (completedRounds X t p) p :=
  (simInv_holds X hB t).2.2.1 p

theorem simState_nextRound_iff {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B)
    (t : Nat) (p : Fin n) (r : Nat) :
    r < (simState X t p).nextRound ↔
      ∃ t' < t, E.service t' p ∧ B r ≤ E.clock t' p :=
  (simInv_holds X hB t).1 p r

theorem completedRounds_ge_of_service {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B)
    {t r : Nat} {p : Fin n} (hs : E.service t p) (hclk : B r ≤ E.clock t p) :
    r ≤ completedRounds X (t + 1) p := by
  have hlt : r < (simState X (t + 1) p).nextRound :=
    (simState_nextRound_iff X hB (t + 1) p r).mpr ⟨t, by omega, hs, hclk⟩
  unfold completedRounds
  omega

/-! ### Clock-Window Timing Analysis (`eventual_round_delivery`) -/

/-- Sufficient round width in clock ticks guaranteeing that after GST, every survivor's
    entering send, transport delivery, and receiver service complete strictly before any
    survivor closes the round: `(K * P) + roundBound + 1`, where `K = roundBound + 1`
    is eventual skew and `P = 3 * roundBound` is the `globalMax` slow period. -/
def minRoundWidth {n f : Nat} {E : EventualDistributedClock.Execution n f}
    (T : EventualDistributedClock.EventualTiming E) : Nat :=
  (T.roundBound + 1) * (3 * T.roundBound) + T.roundBound + 1

/-- Known-bound formula for `minRoundWidth` when `T.roundBound ≤ R`. -/
def knownMinRoundWidth (R : Nat) : Nat :=
  (R + 1) * (3 * R) + R + 1

lemma minRoundWidth_le_known {n f : Nat} {E : EventualDistributedClock.Execution n f}
    (T : EventualDistributedClock.EventualTiming E) {R : Nat} (hR : T.roundBound ≤ R) :
    minRoundWidth T ≤ knownMinRoundWidth R := by
  unfold minRoundWidth knownMinRoundWidth
  have hmul : (T.roundBound + 1) * (3 * T.roundBound) ≤ (R + 1) * (3 * R) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

lemma survivor_has_first_service {n f : Nat}
    {E : EventualDistributedClock.Execution n f}
    (T : EventualDistributedClock.EventualTiming E)
    (hQuorum : 2 * f < n) (B : Nat → Nat) (r : Nat) (p : Fin n)
    (hp : E.survives p) :
    ∃ t, IsFirstServiceAt E B r p t := by
  obtain ⟨t0, ht0⟩ := EventualDistributedClock.clocks_unbounded T hQuorum (B r)
  let t1 := max t0 T.gst
  have hclk1 : B r ≤ E.clock t1 p :=
    le_trans (ht0 p hp) (E.clock_mono p (le_max_left t0 T.gst))
  obtain ⟨t2, ht12, _, hs2⟩ := T.survivor_service t1 p (le_max_right t0 T.gst) hp
  exact exists_first_service ⟨t2, hs2, le_trans hclk1 (E.clock_mono p ht12)⟩

/-- Exact correspondence between physical survival in `E` and round-schedule survival
    in `inducedSchedule X`. -/
theorem isSurvivor_iff_survives {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (T : EventualDistributedClock.EventualTiming E)
    (hQuorum : 2 * f < n) (hB : StrictlyIncreasing B) (p : Fin n) :
    EventualRoundLocking.IsSurvivor (inducedSchedule X) p ↔ E.survives p := by
  constructor
  · intro hsurv
    by_contra hnot
    have hex : ∃ t, ¬ E.alive t p := by
      by_contra hall
      apply hnot
      intro t
      by_contra hna
      exact hall ⟨t, hna⟩
    rcases hex with ⟨t_crash, hcrash⟩
    let r := E.clock t_crash p + 1
    have ha := hsurv r
    change inducedAlive E B r p = true at ha
    rw [inducedAlive_eq_true] at ha
    rcases ha with ⟨t, hs, hclk⟩
    have hlt : t < t_crash := by
      by_contra hge
      have halive_t : E.alive t p := E.service_alive t p hs
      exact hcrash (alive_anti_le E (by omega) halive_t)
    have hclk_le : E.clock t p ≤ E.clock t_crash p := E.clock_mono p (Nat.le_of_lt hlt)
    have hBr : r ≤ B r := by
      have hge := boundary_ge_offset_add hB r
      omega
    omega
  · intro hp r
    change inducedAlive E B r p = true
    rw [inducedAlive_eq_true]
    obtain ⟨t, hfirst⟩ := survivor_has_first_service T hQuorum B r p hp
    exact ⟨t, hfirst.1, hfirst.2.1⟩

/-- Single-round post-GST delivery window: whenever `B r` is strictly above
    `E.globalMax (T.gst + T.roundBound)` and round `r` has width at least `minRoundWidth T`,
    every pair of survivors `(p, q)` completes entering send (`t_s`), tagged delivery (`t_d`),
    and receiver service (`t_recv`) strictly before `q` closes round `r` (`t_c`). -/
theorem round_delivery_of_post_gst_and_width {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo)
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    {r : Nat}
    (hPost : E.globalMax (T.gst + T.roundBound) < B r)
    (hWidth : minRoundWidth T ≤ B (r + 1) - B r)
    {p q : Fin n} (hp : E.survives p) (hq : E.survives q) :
    ∃ t_s t_d t_recv t_c,
      IsFirstServiceAt E B r p t_s ∧
      IsFirstServiceAt E B (r + 1) q t_c ∧
      X.taggedDelivered t_s t_d r p q ∧
      E.service t_recv q ∧
      t_s < t_d ∧ t_d ≤ t_recv ∧ t_recv < t_c := by
  let tStable := T.gst + T.roundBound
  let K := T.roundBound + 1
  let P := 3 * T.roundBound
  have hrb_pos : 0 < T.roundBound := T.roundBound_pos
  have hex_reach : ∃ t, ∃ s, E.survives s ∧ B r ≤ E.clock t s := by
    obtain ⟨s0, hs0, _⟩ := E.globalMax_survivor_support_uncond hQuorum 0
    obtain ⟨t_all, ht_all⟩ := EventualDistributedClock.clocks_unbounded T hQuorum (B r)
    exact ⟨t_all, s0, hs0, ht_all s0 hs0⟩
  obtain ⟨t_first, ⟨s_first, hs_first, hclk_first⟩, hmin_first⟩ :=
    exists_min_nat (fun t => ∃ s, E.survives s ∧ B r ≤ E.clock t s) hex_reach
  have htStable_lt : tStable < t_first := by
    by_contra hle
    have h1 : B r ≤ E.clock tStable s_first :=
      le_trans hclk_first (E.clock_mono s_first (by omega))
    have h2 : E.clock tStable s_first ≤ E.globalMax tStable :=
      E.clock_le_globalMax tStable s_first
    dsimp [tStable] at *
    omega
  have hgm_first_ge : B r ≤ E.globalMax t_first :=
    le_trans hclk_first (E.clock_le_globalMax t_first s_first)
  have hgm_first_le : E.globalMax t_first ≤ B r + 1 := by
    obtain ⟨s', hs', hsup⟩ := E.globalMax_survivor_support_uncond hQuorum (t_first - 1)
    have hlt_s' : E.clock (t_first - 1) s' < B r := by
      by_contra hge
      exact hmin_first (t_first - 1) (by omega) ⟨s', hs', by omega⟩
    have hstep := E.globalMax_step_le (t_first - 1)
    have hpred : (t_first - 1) + 1 = t_first := by omega
    rw [hpred] at hstep
    omega
  let t_reach := t_first + K * P
  have hadv : E.globalMax t_first + K ≤ E.globalMax t_reach :=
    EventualDistributedClock.globalMax_advance_mul T hQuorum (by omega : T.gst ≤ t_first) K
  have hskew : E.globalMax t_reach ≤ E.clock t_reach p + K :=
    EventualDistributedClock.eventual_skew_globalMax T hQuorum
      (by omega : T.gst + T.roundBound ≤ t_reach) hp
  have hp_reach : B r ≤ E.clock t_reach p := by omega
  obtain ⟨t_srv, ht_reach_srv, ht_srv_lt, hs_srv⟩ :=
    T.survivor_service t_reach p (by omega : T.gst ≤ t_reach) hp
  have hp_srv_clk : B r ≤ E.clock t_srv p :=
    le_trans hp_reach (E.clock_mono p ht_reach_srv)
  obtain ⟨t_s, hfirst_s⟩ := exists_first_service ⟨t_srv, hs_srv, hp_srv_clk⟩
  have hts_le_srv : t_s ≤ t_srv := isFirstServiceAt_le_of_service hfirst_s hs_srv hp_srv_clk
  have ht_first_le_ts : t_first ≤ t_s := by
    by_contra hlt
    exact hmin_first t_s (by omega) ⟨p, hp, hfirst_s.2.1⟩
  have hsent : X.taggedSent t_s r p q :=
    X.taggedSent_surviving t_s r p hfirst_s (hp (t_s + 1)) q
  obtain ⟨t_d, hts_td, htd_le, hdel⟩ :=
    TT.post_gst_tagged_delivery t_s r p q (by omega : T.gst ≤ t_s) hsent hq
  obtain ⟨t_recv, htd_recv, hrecv_lt, hs_recv⟩ :=
    T.survivor_service t_d q (by omega : T.gst ≤ t_d) hq
  have hrb_def : T.roundBound = 2 * T.procBound + T.msgBound := rfl
  have hrecv_bound : t_recv < t_first + K * P + T.roundBound := by
    dsimp only [t_reach] at ht_srv_lt
    omega
  obtain ⟨t_c, hfirst_c⟩ := survivor_has_first_service T hQuorum B (r + 1) q hq
  have hrecv_lt_tc : t_recv < t_c := by
    by_contra hle
    have htc_le : t_c ≤ t_first + (K * P + T.roundBound - 1) := by omega
    have h1 : B (r + 1) ≤ E.clock t_c q := hfirst_c.2.1
    have h2 : E.clock t_c q ≤ E.globalMax t_c := E.clock_le_globalMax t_c q
    have h3 : E.globalMax t_c ≤ E.globalMax (t_first + (K * P + T.roundBound - 1)) :=
      E.globalMax_mono htc_le
    have h4 : E.globalMax (t_first + (K * P + T.roundBound - 1)) ≤
        E.globalMax t_first + (K * P + T.roundBound - 1) :=
      E.globalMax_add_le t_first (K * P + T.roundBound - 1)
    have hW : K * P + T.roundBound + 1 ≤ B (r + 1) - B r := hWidth
    omega
  exact ⟨t_s, t_d, t_recv, t_c, hfirst_s, hfirst_c, hdel, hs_recv, hts_td, htd_recv, hrecv_lt_tc⟩

/-- Round cutoff accounting for an arbitrary initial offset `B 0`: every round
    `r ≥ postGstRoundCutoff E T B` satisfies `E.globalMax (T.gst + T.roundBound) < B r`. -/
noncomputable def postGstRoundCutoff {n f : Nat}
    (E : EventualDistributedClock.Execution n f)
    (T : EventualDistributedClock.EventualTiming E)
    (B : Nat → Nat) : Nat :=
  E.globalMax (T.gst + T.roundBound) + 1 - B 0

lemma postGstRoundCutoff_spec {n f : Nat}
    (E : EventualDistributedClock.Execution n f)
    (T : EventualDistributedClock.EventualTiming E)
    {B : Nat → Nat} (hB : StrictlyIncreasing B) {r : Nat}
    (hr : postGstRoundCutoff E T B ≤ r) :
    E.globalMax (T.gst + T.roundBound) < B r := by
  have hge := boundary_ge_offset_add hB r
  unfold postGstRoundCutoff at hr
  omega

/-- Main timing theorem: from physical service and transport timing (`EventualTiming` and
    `TaggedTiming`), any strictly increasing boundary schedule whose widths are eventually
    at least `minRoundWidth T` (from `rW` onward) yields eventual all-to-all survivor round
    delivery from cutoff `max rW (postGstRoundCutoff E T B)`. -/
theorem eventual_round_delivery {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo)
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    (hB : StrictlyIncreasing B)
    (rW : Nat)
    (hWidth : ∀ r, rW ≤ r → minRoundWidth T ≤ B (r + 1) - B r) :
    let r₀ := max rW (postGstRoundCutoff E T B)
    ∀ r, r₀ ≤ r →
      ∀ p q : Fin n, E.survives p → E.survives q →
        inducedMask X r p q = true := by
  intro r₀ r hr p q hp hq
  have hPost : E.globalMax (T.gst + T.roundBound) < B r :=
    postGstRoundCutoff_spec E T hB (le_trans (le_max_right rW _) hr)
  have hW : minRoundWidth T ≤ B (r + 1) - B r :=
    hWidth r (le_trans (le_max_left rW _) hr)
  obtain ⟨t_s, t_d, t_recv, t_c, hfirst_s, hfirst_c, hdel, _, _, htd_recv, hrecv_lt⟩ :=
    round_delivery_of_post_gst_and_width X T TT hQuorum hPost hW hp hq
  exact (inducedMask_eq_true X r p q).mpr ⟨t_s, t_d, t_c, hfirst_s, hfirst_c, hdel, by omega⟩

/-- Eventual round delivery for fixed-width boundaries with arbitrary offset under known
    timing bounds (`knownMinRoundWidth R ≤ width` with `T.roundBound ≤ R`). -/
theorem eventual_round_delivery_fixed_width {n f : Nat}
    {E : EventualDistributedClock.Execution n f}
    {offset width R : Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E (fixedBoundaries offset width) algo)
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    (hR : T.roundBound ≤ R)
    (hWidth : knownMinRoundWidth R ≤ width) :
    ∃ r₀ : Nat, ∀ r, r₀ ≤ r →
      ∀ p q : Fin n, E.survives p → E.survives q →
        inducedMask X r p q = true := by
  have hw_min : minRoundWidth T ≤ width := le_trans (minRoundWidth_le_known T hR) hWidth
  have hw_pos : 0 < width := by
    have hrb := T.roundBound_pos
    unfold minRoundWidth at hw_min
    omega
  refine ⟨max 0 (postGstRoundCutoff E T (fixedBoundaries offset width)), ?_⟩
  exact eventual_round_delivery X T TT hQuorum
    (fixedBoundaries_strictlyIncreasing offset width hw_pos) 0
    (fun r _ => by rw [fixedBoundaries_width]; exact hw_min)

/-- Eventual round delivery for any strictly increasing boundary schedule with unbounded
    widths under unknown fixed timing bounds. -/
theorem eventual_round_delivery_unbounded_widths {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo)
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    (hB : StrictlyIncreasing B)
    (hUnb : UnboundedWidths B) :
    ∃ r₀ : Nat, ∀ r, r₀ ≤ r →
      ∀ p q : Fin n, E.survives p → E.survives q →
        inducedMask X r p q = true := by
  obtain ⟨rW, hrW⟩ := hUnb (minRoundWidth T)
  exact ⟨max rW (postGstRoundCutoff E T B),
    eventual_round_delivery X T TT hQuorum hB rW hrW⟩

/-- Eventual round delivery instantiated for the concrete quadratic growing-width
    schedule `growingBoundaries offset` with unknown fixed timing bounds. -/
theorem eventual_round_delivery_growing {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {offset : Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E (growingBoundaries offset) algo)
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n) :
    ∃ r₀ : Nat, ∀ r, r₀ ≤ r →
      ∀ p q : Fin n, E.survives p → E.survives q →
        inducedMask X r p q = true :=
  eventual_round_delivery_unbounded_widths X T TT hQuorum
    (growingBoundaries_strictlyIncreasing offset)
    (growingBoundaries_unboundedWidths offset)

/-- Lift global round delivery from round cutoff `r₀` to `EventualRoundLocking.EventualDelivery`
    on `inducedSchedule X`. -/
theorem eventualDelivery_of_round_delivery {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo)
    (T : EventualDistributedClock.EventualTiming E)
    (hQuorum : 2 * f < n)
    (hB : StrictlyIncreasing B)
    {r₀ : Nat}
    (hdeliv : ∀ r, r₀ ≤ r → ∀ p q : Fin n, E.survives p → E.survives q →
      inducedMask X r p q = true) :
    EventualRoundLocking.EventualDelivery (inducedSchedule X) r₀ := by
  intro s hs p q hp hq
  have hp' : E.survives p := (isSurvivor_iff_survives X T hQuorum hB p).mp hp
  have hq' : E.survives q := (isSurvivor_iff_survives X T hQuorum hB q).mp hq
  exact ⟨hdeliv (4 * s) (by omega) p q hp' hq',
         hdeliv (4 * s + 1) (by omega) p q hp' hq',
         hdeliv (4 * s + 2) (by omega) p q hp' hq',
         hdeliv (4 * s + 3) (by omega) p q hp' hq'⟩

/-! ### Factoring Algorithm A into Purely Local Stage Transitions -/

/-- Local state of one process executing Algorithm A across the 4 rounds of each stage. -/
structure AlgALocalState where
  locks : Bool → Nat
  decided : Option Bool
  proposal : Option Bool
  installed : Bool

/-- Tagged message payload for Algorithm A's four intra-stage rounds. -/
inductive AlgAMsg where
  | approval (appFalse appTrue : Bool)
  | proposal (prop : Option Bool)
  | ack (locked : Bool)
  | gossip (lockFalse lockTrue : Nat)
deriving DecidableEq, Repr

/-- Initial local state of Algorithm A before stage `0`. -/
def algAInit : AlgALocalState where
  locks := fun _ => 0
  decided := none
  proposal := none
  installed := false

/-- Purely local outgoing packet produced by a process entering round `r`. -/
def algASend (r : Nat) (st : AlgALocalState) : AlgAMsg :=
  match r % 4 with
  | 0 =>
    AlgAMsg.approval
      (EventualRoundLocking.approves st.locks false)
      (EventualRoundLocking.approves st.locks true)
  | 1 => AlgAMsg.proposal st.proposal
  | 2 => AlgAMsg.ack st.installed
  | _ => AlgAMsg.gossip (st.locks false) (st.locks true)

/-- Extract whether an inbox entry carries an approval for Boolean value `v`. -/
def msgApproves (v : Bool) : Option AlgAMsg → Bool
  | some (AlgAMsg.approval af at_) => if v then at_ else af
  | _ => false

/-- Exact count of distinct senders approving `v` in a round-1 inbox. -/
def receivedApprovalCount {n : Nat} (inbox : Fin n → Option AlgAMsg) (v : Bool) : Nat :=
  (Finset.univ.filter fun q => msgApproves v (inbox q) = true).card

/-- Extract the stage owner's proposal from a round-2 inbox. -/
def receivedProposalFromOwner {n : Nat} (o : Fin n) (inbox : Fin n → Option AlgAMsg) :
    Option Bool :=
  match inbox o with
  | some (AlgAMsg.proposal prop) => prop
  | _ => none

/-- Extract whether an inbox entry carries a positive round-3 ACK. -/
def msgIsAck : Option AlgAMsg → Bool
  | some (AlgAMsg.ack true) => true
  | _ => false

/-- Exact count of distinct senders delivering a round-3 ACK. -/
def receivedAckCount {n : Nat} (inbox : Fin n → Option AlgAMsg) : Nat :=
  (Finset.univ.filter fun q => msgIsAck (inbox q) = true).card

/-- Extract the gossiped lock tag on value `w` from a round-4 inbox entry (`0` if absent). -/
def msgGossipTag (w : Bool) : Option AlgAMsg → Nat
  | some (AlgAMsg.gossip lf lt) => if w then lt else lf
  | _ => 0

/-- Local round-4 lock-clearing predicate: clear lock on `w` iff some received gossip packet
    carries a strictly larger lock tag on `!w`. -/
def localGossipClears {n : Nat} (locks : Bool → Nat) (inbox : Fin n → Option AlgAMsg)
    (w : Bool) : Bool :=
  decide (∃ q : Fin n, locks w < msgGossipTag (!w) (inbox q))

/-- Purely local Algorithm A transition upon finalizing round `r` from `inbox`.
    Inspects only the process's own id `p`, own initial value `init_p`, round number `r`,
    own local state `st`, and received round-`r` inbox `inbox`. -/
def algAFinalize {n : Nat} (f : Nat) (hn : 0 < n) (init_p : Bool) (p : Fin n)
    (r : Nat) (st : AlgALocalState) (inbox : Fin n → Option AlgAMsg) : AlgALocalState :=
  let s := r / 4
  let o := EventualRoundLocking.owner hn s
  match r % 4 with
  | 0 =>
    if p = o then
      let qFalse := decide (n - f ≤ receivedApprovalCount inbox false)
      let qTrue := decide (n - f ≤ receivedApprovalCount inbox true)
      let prop :=
        if qFalse = true ∧ qTrue = true then
          some init_p
        else if qFalse = true then
          some false
        else if qTrue = true then
          some true
        else
          none
      { st with proposal := prop, installed := false }
    else
      { st with proposal := none, installed := false }
  | 1 =>
    match receivedProposalFromOwner o inbox with
    | some v =>
      { st with
        locks := fun w => if w = v then EventualRoundLocking.stageTag s else st.locks w
        installed := true }
    | none =>
      { st with installed := false }
  | 2 =>
    if p = o then
      let dec : Option Bool :=
        match st.proposal with
        | some v => if f + 1 ≤ receivedAckCount inbox then some v else none
        | none => none
      { st with
        decided :=
          match st.decided with
          | some v => some v
          | none => dec }
    else
      st
  | _ =>
    { st with
      locks := fun w => if localGossipClears st.locks inbox w = true then 0 else st.locks w
      proposal := none
      installed := false }

/-- Algorithm A packaged as a purely local `RoundAlgo`. -/
def algARoundAlgo {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool) :
    RoundAlgo n AlgALocalState AlgAMsg where
  init := fun _ => algAInit
  send := fun _ r st => algASend r st
  finalize := fun p r st inbox => algAFinalize f hn (init p) p r st inbox

/-! ### Exact Agreement Between Local Algorithm A and `EventualRoundLocking.runState` -/

/-- Compatibility predicate between a global per-round mask and an `EventualRoundLocking.Schedule`:
    every round's mask already incorporates endpoint liveness (`delivered`). -/
def MaskRespectsAlive {n : Nat} (sched : EventualRoundLocking.Schedule n)
    (mask : Nat → Fin n → Fin n → Bool) : Prop :=
  (∀ s p q, mask (4 * s) p q =
    EventualRoundLocking.delivered (sched.alive (4 * s)) (sched.mask1 s) p q) ∧
  (∀ s p q, mask (4 * s + 1) p q =
    EventualRoundLocking.delivered (sched.alive (4 * s + 1)) (sched.mask2 s) p q) ∧
  (∀ s p q, mask (4 * s + 2) p q =
    EventualRoundLocking.delivered (sched.alive (4 * s + 2)) (sched.mask3 s) p q) ∧
  (∀ s p q, mask (4 * s + 3) p q =
    EventualRoundLocking.delivered (sched.alive (4 * s + 3)) (sched.mask4 s) p q)

lemma inducedMask_respectsAlive {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B) :
    MaskRespectsAlive (inducedSchedule X) (inducedMask X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s p q; exact (delivered_inducedMask_eq X hB (4 * s) p q).symm
  · intro s p q; exact (delivered_inducedMask_eq X hB (4 * s + 1) p q).symm
  · intro s p q; exact (delivered_inducedMask_eq X hB (4 * s + 2) p q).symm
  · intro s p q; exact (delivered_inducedMask_eq X hB (4 * s + 3) p q).symm

/-- Stage index corresponding to the `decided` field after `r` completed global rounds:
    decisions occur at the end of round 3 of stage `s` (when `r = 4 * s + 3`). -/
def decisionStageOfRound (r : Nat) : Nat :=
  if r % 4 = 3 then r / 4 + 1 else r / 4

private lemma stage_transition_equiv {n : Nat} (f : Nat) (hn : 0 < n) (hf : f < n)
    (init : Fin n → Bool) (sched : EventualRoundLocking.Schedule n)
    (mask : Nat → Fin n → Fin n → Bool) (hmask : MaskRespectsAlive sched mask)
    (s : Nat)
    (hLocks0 : ∀ p, (abstractRun (algARoundAlgo f hn init) mask (4 * s) p).locks =
      (EventualRoundLocking.runState f hn init sched s).locks p)
    (hDec0 : ∀ p, (abstractRun (algARoundAlgo f hn init) mask (4 * s) p).decided =
      (EventualRoundLocking.runState f hn init sched s).decided p) :
    let A := algARoundAlgo f hn init
    let S := EventualRoundLocking.runState f hn init sched
    (∀ p, (abstractRun A mask (4 * s + 1) p).locks = (S s).locks p ∧
      (abstractRun A mask (4 * s + 1) p).decided = (S s).decided p ∧
      (abstractRun A mask (4 * s + 1) p).proposal =
        if p = EventualRoundLocking.owner hn s then
          EventualRoundLocking.stageProposalAt f hn init sched s
        else none) ∧
    (∀ p, (abstractRun A mask (4 * s + 2) p).locks =
        EventualRoundLocking.postLockAt f hn init sched s p ∧
      (abstractRun A mask (4 * s + 2) p).decided = (S s).decided p ∧
      (abstractRun A mask (4 * s + 2) p).proposal =
        (if p = EventualRoundLocking.owner hn s then
          EventualRoundLocking.stageProposalAt f hn init sched s
        else none) ∧
      (abstractRun A mask (4 * s + 2) p).installed =
        (EventualRoundLocking.receivedProposal hn sched
          (EventualRoundLocking.stageProposalAt f hn init sched s) s p).isSome) ∧
    (∀ p, (abstractRun A mask (4 * s + 3) p).locks =
        EventualRoundLocking.postLockAt f hn init sched s p ∧
      (abstractRun A mask (4 * s + 3) p).decided = (S (s + 1)).decided p) ∧
    (∀ p, (abstractRun A mask (4 * (s + 1)) p).locks = (S (s + 1)).locks p ∧
      (abstractRun A mask (4 * (s + 1)) p).decided = (S (s + 1)).decided p) := by
  intro A S
  have hdiv0 : (4 * s) / 4 = s := by omega
  have hmod0 : (4 * s) % 4 = 0 := by omega
  have hdiv1 : (4 * s + 1) / 4 = s := by omega
  have hmod1 : (4 * s + 1) % 4 = 1 := by omega
  have hdiv2 : (4 * s + 2) / 4 = s := by omega
  have hmod2 : (4 * s + 2) % 4 = 2 := by omega
  have hdiv3 : (4 * s + 3) / 4 = s := by omega
  have hmod3 : (4 * s + 3) % 4 = 3 := by omega
  -- Phase 0 → 1: approvals and proposal selection
  have hP1 : ∀ p,
      (abstractRun A mask (4 * s + 1) p).locks = (S s).locks p ∧
      (abstractRun A mask (4 * s + 1) p).decided = (S s).decided p ∧
      (abstractRun A mask (4 * s + 1) p).proposal =
        if p = EventualRoundLocking.owner hn s then
          EventualRoundLocking.stageProposalAt f hn init sched s
        else none := by
    intro p
    let inbox := fun q => if mask (4 * s) q p = true then
      some (algASend (4 * s) (abstractRun A mask (4 * s) q)) else none
    change (let finished :=
        algAFinalize f hn (init p) p (4 * s) (abstractRun A mask (4 * s) p) inbox
      finished.locks = _ ∧ finished.decided = _ ∧ finished.proposal = _)
    dsimp only
    unfold algAFinalize
    rw [hdiv0, hmod0]
    dsimp only
    by_cases hpo : p = EventualRoundLocking.owner hn s
    · rw [ite_eq_left hpo, ite_eq_left hpo]
      refine ⟨hLocks0 p, hDec0 p, ?_⟩
      subst hpo
      set o := EventualRoundLocking.owner hn s
      set inbox0 : Fin n → Option AlgAMsg := fun q =>
        if mask (4 * s) q o = true then
          some (algASend (4 * s) (abstractRun A mask (4 * s) q))
        else none
      have hcount : ∀ v : Bool,
          receivedApprovalCount inbox0 v =
            (EventualRoundLocking.approvalSenders hn sched (S s).locks s v).card := by
        intro v
        unfold receivedApprovalCount EventualRoundLocking.approvalSenders
        congr 1
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inbox0, algASend, hmod0,
          hmask.1 s q o]
        cases hd : EventualRoundLocking.delivered (sched.alive (4 * s)) (sched.mask1 s) q o with
        | false =>
          simp [msgApproves]
        | true =>
          have h := hLocks0 q
          change (abstractRun A mask (4 * s) q).locks = (S s).locks q at h
          cases v <;> simp [msgApproves, h]
      have hqF : decide (n - f ≤ receivedApprovalCount inbox0 false) =
          EventualRoundLocking.qualifies f hn sched (S s).locks s false := by
        unfold EventualRoundLocking.qualifies
        rw [hcount false]
      have hqT : decide (n - f ≤ receivedApprovalCount inbox0 true) =
          EventualRoundLocking.qualifies f hn sched (S s).locks s true := by
        unfold EventualRoundLocking.qualifies
        rw [hcount true]
      unfold EventualRoundLocking.stageProposalAt EventualRoundLocking.stageProposal
      cases ha : sched.alive (4 * s) o with
      | true =>
        simp only [o, ha, Bool.true_eq_false, ↓reduceIte]
        rw [hqF, hqT]
      | false =>
        have hempty : ∀ v : Bool, receivedApprovalCount inbox0 v = 0 := by
          intro v
          rw [hcount v]
          have hset : EventualRoundLocking.approvalSenders hn sched (S s).locks s v = ∅ := by
            ext q
            simp [EventualRoundLocking.approvalSenders, EventualRoundLocking.delivered, o, ha]
          rw [hset]
          rfl
        have hzeroF : receivedApprovalCount inbox false = 0 := hempty false
        have hzeroT : receivedApprovalCount inbox true = 0 := hempty true
        have hpositive : n - f ≠ 0 := by omega
        simp [o, ha, hzeroF, hzeroT, hpositive]
    · simp only [ite_eq_right hpo]
      exact ⟨hLocks0 p, hDec0 p, trivial⟩
  -- Phase 1 → 2: proposal reception and lock installation
  have hP2 : ∀ p,
      (abstractRun A mask (4 * s + 2) p).locks =
        EventualRoundLocking.postLockAt f hn init sched s p ∧
      (abstractRun A mask (4 * s + 2) p).decided = (S s).decided p ∧
      (abstractRun A mask (4 * s + 2) p).proposal =
        (if p = EventualRoundLocking.owner hn s then
          EventualRoundLocking.stageProposalAt f hn init sched s
        else none) ∧
      (abstractRun A mask (4 * s + 2) p).installed =
        (EventualRoundLocking.receivedProposal hn sched
          (EventualRoundLocking.stageProposalAt f hn init sched s) s p).isSome := by
    intro p
    set o := EventualRoundLocking.owner hn s
    set inbox1 : Fin n → Option AlgAMsg := fun q =>
      if mask (4 * s + 1) q p = true then
        some (algASend (4 * s + 1) (abstractRun A mask (4 * s + 1) q))
      else none
    have hrec : receivedProposalFromOwner o inbox1 =
        EventualRoundLocking.receivedProposal hn sched
          (EventualRoundLocking.stageProposalAt f hn init sched s) s p := by
      unfold receivedProposalFromOwner EventualRoundLocking.receivedProposal
      simp only [inbox1, algASend, hmod1, hmask.2.1 s o p, (hP1 o).2.2, ite_true]
      cases hd : EventualRoundLocking.delivered (sched.alive (4 * s + 1)) (sched.mask2 s) o p <;>
        simp
    change (let finished := algAFinalize f hn (init p) p (4 * s + 1) (abstractRun A mask (4 * s + 1) p) inbox1
      finished.locks = _ ∧ finished.decided = _ ∧ finished.proposal = _ ∧ finished.installed = _)
    dsimp only
    unfold algAFinalize
    rw [hdiv1, hmod1]
    dsimp only
    rw [hrec]
    unfold EventualRoundLocking.postLockAt EventualRoundLocking.postLock
    cases hrp : EventualRoundLocking.receivedProposal hn sched
        (EventualRoundLocking.stageProposalAt f hn init sched s) s p with
    | none =>
      refine ⟨?_, (hP1 p).2.1, (hP1 p).2.2, rfl⟩
      funext w
      exact congrFun (hP1 p).1 w
    | some v =>
      refine ⟨?_, (hP1 p).2.1, (hP1 p).2.2, rfl⟩
      funext w
      by_cases hw : w = v
      · simp [hw]
      · simpa only [ite_eq_right hw] using congrFun (hP1 p).1 w
  -- Phase 2 → 3: ACK threshold and persistent decision
  have hP3 : ∀ p,
      (abstractRun A mask (4 * s + 3) p).locks =
        EventualRoundLocking.postLockAt f hn init sched s p ∧
      (abstractRun A mask (4 * s + 3) p).decided = (S (s + 1)).decided p := by
    intro p
    set o := EventualRoundLocking.owner hn s
    set inbox2 : Fin n → Option AlgAMsg := fun q =>
      if mask (4 * s + 2) q p = true then
        some (algASend (4 * s + 2) (abstractRun A mask (4 * s + 2) q))
      else none
    change (let finished := algAFinalize f hn (init p) p (4 * s + 2) (abstractRun A mask (4 * s + 2) p) inbox2
      finished.locks = _ ∧ finished.decided = _)
    dsimp only
    unfold algAFinalize
    rw [hdiv2, hmod2]
    dsimp only
    rw [EventualRoundLocking.runState_succ_decided]
    by_cases hpo : p = o
    · have ho : p = EventualRoundLocking.owner hn s := hpo
      simp only [ite_eq_left ho]
      refine ⟨(hP2 p).1, ?_⟩
      subst hpo
      have hack : receivedAckCount inbox2 =
          (EventualRoundLocking.ackSendersAt f hn init sched s).card := by
        unfold receivedAckCount EventualRoundLocking.ackSendersAt EventualRoundLocking.ackSenders
        congr 1
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inbox2, algASend, hmod2,
          hmask.2.2.1 s q o, (hP2 q).2.2.2]
        cases hd : EventualRoundLocking.delivered (sched.alive (4 * s + 2)) (sched.mask3 s) q o with
        | false =>
          simp [msgIsAck]
        | true =>
          cases his : (EventualRoundLocking.receivedProposal hn sched
              (EventualRoundLocking.stageProposalAt f hn init sched s) s q).isSome <;>
            simp [msgIsAck]
      have hprop : (abstractRun A mask (4 * s + 2) o).proposal =
          EventualRoundLocking.stageProposalAt f hn init sched s := by
        simpa [o] using (hP2 o).2.2.1
      rw [(hP2 o).2.1, hprop, hack]
      simp only [o]
      rfl
    · have ho : p ≠ EventualRoundLocking.owner hn s := hpo
      simp only [ite_eq_right ho]
      exact ⟨(hP2 p).1, (hP2 p).2.1⟩
  -- Phase 3 → 4 (= 4 * (s + 1)): gossip and lock clearing
  have hP4 : ∀ p,
      (abstractRun A mask (4 * (s + 1)) p).locks = (S (s + 1)).locks p ∧
      (abstractRun A mask (4 * (s + 1)) p).decided = (S (s + 1)).decided p := by
    intro p
    have heq4 : 4 * (s + 1) = (4 * s + 3) + 1 := by omega
    rw [heq4]
    set inbox3 : Fin n → Option AlgAMsg := fun q =>
      if mask (4 * s + 3) q p = true then
        some (algASend (4 * s + 3) (abstractRun A mask (4 * s + 3) q))
      else none
    change (let finished := algAFinalize f hn (init p) p (4 * s + 3) (abstractRun A mask (4 * s + 3) p) inbox3
      finished.locks = _ ∧ finished.decided = _)
    dsimp only
    unfold algAFinalize
    rw [hdiv3, hmod3]
    dsimp only
    refine ⟨?_, (hP3 p).2⟩
    rw [EventualRoundLocking.runState_succ_locks]
    funext w
    unfold EventualRoundLocking.nextLocks
    have hclr : localGossipClears (abstractRun A mask (4 * s + 3) p).locks inbox3 w =
        EventualRoundLocking.gossipClears sched
          (EventualRoundLocking.postLockAt f hn init sched s) s p w := by
      apply Bool.eq_iff_iff.mpr
      rw [EventualRoundLocking.gossipClears_eq_true]
      unfold localGossipClears
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨q, hlt⟩
        refine ⟨q, ?_⟩
        simp only [inbox3, algASend, hmod3, hmask.2.2.2 s q p, (hP3 q).1, (hP3 p).1] at hlt
        cases hd : EventualRoundLocking.delivered (sched.alive (4 * s + 3)) (sched.mask4 s) q p with
        | false =>
          simp [hd, msgGossipTag] at hlt
        | true =>
          refine ⟨rfl, ?_⟩
          cases w <;> simp [hd, msgGossipTag] at hlt ⊢ <;> exact hlt
      · rintro ⟨q, hd, hlt⟩
        refine ⟨q, ?_⟩
        simp only [inbox3, algASend, hmod3, hmask.2.2.2 s q p, (hP3 q).1, (hP3 p).1, hd, ite_true]
        cases w <;> simp [msgGossipTag] <;> exact hlt
    change (if localGossipClears (abstractRun A mask (4 * s + 3) p).locks inbox3 w = true
        then 0 else (abstractRun A mask (4 * s + 3) p).locks w) = _
    rw [hclr, (hP3 p).1]
  exact ⟨hP1, hP2, hP3, hP4⟩

/-- Exact stage-boundary agreement between `abstractRun (algARoundAlgo ...)` and
    `EventualRoundLocking.runState`. -/
theorem algA_abstractRun_stage {n : Nat} (f : Nat) (hn : 0 < n) (hf : f < n)
    (init : Fin n → Bool) (sched : EventualRoundLocking.Schedule n)
    (mask : Nat → Fin n → Fin n → Bool) (hmask : MaskRespectsAlive sched mask)
    (s : Nat) :
    ∀ p,
      (abstractRun (algARoundAlgo f hn init) mask (4 * s) p).locks =
        (EventualRoundLocking.runState f hn init sched s).locks p ∧
      (abstractRun (algARoundAlgo f hn init) mask (4 * s) p).decided =
        (EventualRoundLocking.runState f hn init sched s).decided p := by
  induction s with
  | zero =>
    intro p
    exact ⟨rfl, rfl⟩
  | succ s ih =>
    exact (stage_transition_equiv f hn hf init sched mask hmask s
      (fun p => (ih p).1) (fun p => (ih p).2)).2.2.2

/-- Exact agreement on `decided` at EVERY global round `r` (including intra-stage phases). -/
theorem algA_abstractRun_decided {n : Nat} (f : Nat) (hn : 0 < n) (hf : f < n)
    (init : Fin n → Bool) (sched : EventualRoundLocking.Schedule n)
    (mask : Nat → Fin n → Fin n → Bool) (hmask : MaskRespectsAlive sched mask)
    (r : Nat) (p : Fin n) :
    (abstractRun (algARoundAlgo f hn init) mask r p).decided =
      (EventualRoundLocking.runState f hn init sched (decisionStageOfRound r)).decided p := by
  let s := r / 4
  have hst := algA_abstractRun_stage f hn hf init sched mask hmask s
  have htr := stage_transition_equiv f hn hf init sched mask hmask s
    (fun q => (hst q).1) (fun q => (hst q).2)
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hr : r = 4 * s := by omega
    have hds : decisionStageOfRound r = s := by simp [decisionStageOfRound, h0, s]
    rw [hds, hr]
    exact (hst p).2
  · have hr : r = 4 * s + 1 := by omega
    have hds : decisionStageOfRound r = s := by simp [decisionStageOfRound, h1, s]
    rw [hds, hr]
    exact (htr.1 p).2.1
  · have hr : r = 4 * s + 2 := by omega
    have hds : decisionStageOfRound r = s := by simp [decisionStageOfRound, h2, s]
    rw [hds, hr]
    exact (htr.2.1 p).2.1
  · have hr : r = 4 * s + 3 := by omega
    have hds : decisionStageOfRound r = s + 1 := by simp [decisionStageOfRound, h3, s]
    rw [hds, hr]
    exact (htr.2.2.1 p).2

/-- Exact agreement on `locks` at EVERY global round `r` (stage-start locks in phases 0/1,
    post-round-2 locks in phases 2/3). -/
theorem algA_abstractRun_locks {n : Nat} (f : Nat) (hn : 0 < n) (hf : f < n)
    (init : Fin n → Bool) (sched : EventualRoundLocking.Schedule n)
    (mask : Nat → Fin n → Fin n → Bool) (hmask : MaskRespectsAlive sched mask)
    (r : Nat) (p : Fin n) :
    (abstractRun (algARoundAlgo f hn init) mask r p).locks =
      if r % 4 = 2 ∨ r % 4 = 3 then
        EventualRoundLocking.postLockAt f hn init sched (r / 4) p
      else
        (EventualRoundLocking.runState f hn init sched (r / 4)).locks p := by
  let s := r / 4
  have hst := algA_abstractRun_stage f hn hf init sched mask hmask s
  have htr := stage_transition_equiv f hn hf init sched mask hmask s
    (fun q => (hst q).1) (fun q => (hst q).2)
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hr : r = 4 * s := by omega
    rw [ite_eq_right (by omega), hr]
    simpa [s, h0] using (hst p).1
  · have hr : r = 4 * s + 1 := by omega
    rw [ite_eq_right (by omega), hr]
    have hdiv : (4 * s + 1) / 4 = s := by omega
    rw [hdiv]
    exact (htr.1 p).1
  · have hr : r = 4 * s + 2 := by omega
    rw [ite_eq_left (Or.inl h2), hr]
    have hdiv : (4 * s + 2) / 4 = s := by omega
    rw [hdiv]
    exact (htr.2.1 p).1
  · have hr : r = 4 * s + 3 := by omega
    rw [ite_eq_left (Or.inr h3), hr]
    have hdiv : (4 * s + 3) / 4 = s := by omega
    rw [hdiv]
    exact (htr.2.2.1 p).1

/-! ### Composed Physical Simulator Agreement and Algorithm A Consensus Transfer -/

lemma runState_decided_mono {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : EventualRoundLocking.Schedule n) {s₁ s₂ : Nat} {p : Fin n} {v : Bool}
    (hle : s₁ ≤ s₂)
    (hdec : (EventualRoundLocking.runState f hn init sched s₁).decided p = some v) :
    (EventualRoundLocking.runState f hn init sched s₂).decided p = some v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact hdec
  | succ d ih =>
    rw [Nat.add_succ, EventualRoundLocking.runState_succ_decided]
    by_cases hpo : p = EventualRoundLocking.owner hn (s₁ + d)
    · rw [ite_eq_left hpo, ih]
    · rw [ite_eq_right hpo]
      exact ih

/-- Composed local-output equivalence: at every physical cut `t` and every process `p`
    (surviving or crashed), the physical clock-driven Algorithm A simulator's local
    `decided` field equals `EventualRoundLocking.runState`'s `decided` field on
    `inducedSchedule X`. -/
theorem algA_sim_decided_eq_runState {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    (hn : 0 < n) (hf : f < n) (init : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn init))
    (hB : StrictlyIncreasing B) (t : Nat) (p : Fin n) :
    (simState X t p).algoState.decided =
      (EventualRoundLocking.runState f hn init (inducedSchedule X)
        (decisionStageOfRound (completedRounds X t p))).decided p := by
  rw [simState_equiv_abstractRun X hB t p]
  exact algA_abstractRun_decided f hn hf init (inducedSchedule X) (inducedMask X)
    (inducedMask_respectsAlive X hB) (completedRounds X t p) p

/-- Composed local-lock equivalence between the physical simulator and `EventualRoundLocking`. -/
theorem algA_sim_locks_eq_runState {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    (hn : 0 < n) (hf : f < n) (init : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn init))
    (hB : StrictlyIncreasing B) (t : Nat) (p : Fin n) :
    (simState X t p).algoState.locks =
      if completedRounds X t p % 4 = 2 ∨ completedRounds X t p % 4 = 3 then
        EventualRoundLocking.postLockAt f hn init (inducedSchedule X)
          (completedRounds X t p / 4) p
      else
        (EventualRoundLocking.runState f hn init (inducedSchedule X)
          (completedRounds X t p / 4)).locks p := by
  rw [simState_equiv_abstractRun X hB t p]
  exact algA_abstractRun_locks f hn hf init (inducedSchedule X) (inducedMask X)
    (inducedMask_respectsAlive X hB) (completedRounds X t p) p

/-- Decision persistence: any decision reached by process `p` at physical cut `t₁`
    persists at every later cut `t₂ ≥ t₁` (even if `p` subsequently stops). -/
theorem algA_sim_decision_persistent {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    (hn : 0 < n) (hf : f < n) (init : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn init))
    (hB : StrictlyIncreasing B)
    {t₁ t₂ : Nat} {p : Fin n} {v : Bool}
    (hle : t₁ ≤ t₂)
    (hdec : (simState X t₁ p).algoState.decided = some v) :
    (simState X t₂ p).algoState.decided = some v := by
  rw [algA_sim_decided_eq_runState hn hf init X hB t₁ p] at hdec
  rw [algA_sim_decided_eq_runState hn hf init X hB t₂ p]
  have hcr : completedRounds X t₁ p ≤ completedRounds X t₂ p :=
    completedRounds_mono X p hle
  have hds : decisionStageOfRound (completedRounds X t₁ p) ≤
      decisionStageOfRound (completedRounds X t₂ p) := by
    unfold decisionStageOfRound
    split <;> split <;> omega
  exact runState_decided_mono f hn init (inducedSchedule X) hds hdec

/-- Transferred Uniform Agreement for the physical clock-driven Algorithm A simulator
    (holds across all physical cuts and all processes, surviving or crashed, without any
    timing assumptions). -/
theorem algA_sim_uniform_agreement {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    (hn : 0 < n) (hf : f < n) (init : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn init))
    (hB : StrictlyIncreasing B)
    {t₁ t₂ : Nat} {p₁ p₂ : Fin n} {v₁ v₂ : Bool}
    (h₁ : (simState X t₁ p₁).algoState.decided = some v₁)
    (h₂ : (simState X t₂ p₂).algoState.decided = some v₂) :
    v₁ = v₂ := by
  rw [algA_sim_decided_eq_runState hn hf init X hB t₁ p₁] at h₁
  rw [algA_sim_decided_eq_runState hn hf init X hB t₂ p₂] at h₂
  exact EventualRoundLocking.uniform_agreement_decided f hn init (inducedSchedule X) h₁ h₂

/-- Transferred Unanimous Validity for the physical clock-driven Algorithm A simulator. -/
theorem algA_sim_unanimous_validity {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    (hn : 0 < n) (hf : f < n) (init : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn init))
    (hB : StrictlyIncreasing B)
    {t : Nat} {p : Fin n} {v₀ v : Bool}
    (huniv : ∀ q : Fin n, init q = v₀)
    (hdec : (simState X t p).algoState.decided = some v) :
    v = v₀ := by
  rw [algA_sim_decided_eq_runState hn hf init X hB t p] at hdec
  exact EventualRoundLocking.unanimous_validity_decided f hn init (inducedSchedule X) huniv hdec

/-- Transferred Some-Initial Validity for the physical clock-driven Algorithm A simulator. -/
theorem algA_sim_validity_some_initial {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    (hn : 0 < n) (hf : f < n) (init : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn init))
    (hB : StrictlyIncreasing B)
    {t : Nat} {p : Fin n} {v : Bool}
    (hdec : (simState X t p).algoState.decided = some v) :
    ∃ q : Fin n, init q = v := by
  rw [algA_sim_decided_eq_runState hn hf init X hB t p] at hdec
  exact EventualRoundLocking.validity_some_initial_decided f hn init (inducedSchedule X) hdec

private lemma induced_survivor_card_bound {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo)
    (T : EventualDistributedClock.EventualTiming E)
    (hQuorum : 2 * f < n) (hB : StrictlyIncreasing B) :
    n - f ≤ (@Finset.filter (Fin n)
      (EventualRoundLocking.IsSurvivor (inducedSchedule X))
      (fun _ => Classical.propDecidable _) Finset.univ).card := by
  classical
  let S : Finset (Fin n) :=
    @Finset.filter (Fin n)
      (EventualRoundLocking.IsSurvivor (inducedSchedule X))
      (fun _ => Classical.propDecidable _) Finset.univ
  let F : Finset (Fin n) := Finset.univ.filter (fun p => ¬ E.survives p)
  have hdisj : Disjoint S F := by
    rw [Finset.disjoint_left]
    intro p hpS hpF
    have h1 : EventualRoundLocking.IsSurvivor (inducedSchedule X) p :=
      (Finset.mem_filter.mp hpS).2
    have h2 : ¬ E.survives p := (Finset.mem_filter.mp hpF).2
    exact h2 ((isSurvivor_iff_survives X T hQuorum hB p).mp h1)
  have hunion : S ∪ F = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S, F]
    by_cases hs : E.survives p
    · exact Or.inl ((isSurvivor_iff_survives X T hQuorum hB p).mpr hs)
    · exact Or.inr hs
  have hsum : S.card + F.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hF : F.card ≤ f := by
    apply E.fault_bound F
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  change n - f ≤ S.card
  omega

/-- Transferred Termination for the physical clock-driven Algorithm A simulator under
    crash-stop `2 * f < n` and any strictly increasing boundary schedule whose widths
    eventually reach `minRoundWidth T`. -/
theorem algA_sim_termination {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    (hn : 0 < n) (init : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn init))
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    (hB : StrictlyIncreasing B)
    (rW : Nat)
    (hWidth : ∀ r, rW ≤ r → minRoundWidth T ≤ B (r + 1) - B r)
    (p : Fin n) (hp : E.survives p) :
    ∃ t : Nat, ∃ v : Bool, (simState X t p).algoState.decided = some v := by
  have hf : f < n := by omega
  have hperm := inducedSchedule_crashPermanent X hB
  have hbound := induced_survivor_card_bound X T hQuorum hB
  have hdeliv_rounds := eventual_round_delivery X T TT hQuorum hB rW hWidth
  have hdeliv := eventualDelivery_of_round_delivery X T hQuorum hB hdeliv_rounds
  have hp_sched : EventualRoundLocking.IsSurvivor (inducedSchedule X) p :=
    (isSurvivor_iff_survives X T hQuorum hB p).mpr hp
  obtain ⟨s, v, hdec_s⟩ :=
    EventualRoundLocking.eventual_delivery_consensus f hn init (inducedSchedule X)
      (max rW (postGstRoundCutoff E T B)) hQuorum hperm hbound hdeliv p hp_sched
  obtain ⟨t, hfirst⟩ := survivor_has_first_service T hQuorum B (4 * s) p hp
  have hcr : 4 * s ≤ completedRounds X (t + 1) p :=
    completedRounds_ge_of_service X hB hfirst.1 hfirst.2.1
  have hds : s ≤ decisionStageOfRound (completedRounds X (t + 1) p) := by
    unfold decisionStageOfRound
    split <;> omega
  refine ⟨t + 1, v, ?_⟩
  rw [algA_sim_decided_eq_runState hn hf init X hB (t + 1) p]
  exact runState_decided_mono f hn init (inducedSchedule X) hds hdec_s

/-- Transferred Termination with fixed-width boundaries under known timing bounds
    (`T.roundBound ≤ R`, `knownMinRoundWidth R ≤ width`, arbitrary offset). -/
theorem algA_sim_termination_fixed_width {n f : Nat}
    {E : EventualDistributedClock.Execution n f}
    {offset width R : Nat}
    (hn : 0 < n) (init : Fin n → Bool)
    (X : TaggedExecution E (fixedBoundaries offset width) (algARoundAlgo f hn init))
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    (hR : T.roundBound ≤ R)
    (hWidth : knownMinRoundWidth R ≤ width)
    (p : Fin n) (hp : E.survives p) :
    ∃ t : Nat, ∃ v : Bool, (simState X t p).algoState.decided = some v := by
  have hw_min : minRoundWidth T ≤ width := le_trans (minRoundWidth_le_known T hR) hWidth
  have hw_pos : 0 < width := by
    have hrb := T.roundBound_pos
    unfold minRoundWidth at hw_min
    omega
  exact algA_sim_termination hn init X T TT hQuorum
    (fixedBoundaries_strictlyIncreasing offset width hw_pos) 0
    (fun r _ => by rw [fixedBoundaries_width]; exact hw_min) p hp

/-- Transferred Termination with growing-width boundaries (`growingBoundaries offset`)
    under unknown fixed timing bounds. -/
theorem algA_sim_termination_growing {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {offset : Nat}
    (hn : 0 < n) (init : Fin n → Bool)
    (X : TaggedExecution E (growingBoundaries offset) (algARoundAlgo f hn init))
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    (p : Fin n) (hp : E.survives p) :
    ∃ t : Nat, ∃ v : Bool, (simState X t p).algoState.decided = some v := by
  obtain ⟨rW, hrW⟩ := growingBoundaries_unboundedWidths offset (minRoundWidth T)
  exact algA_sim_termination hn init X T TT hQuorum
    (growingBoundaries_strictlyIncreasing offset) rW hrW p hp


/-- Timing contract for tagged protocol traffic on the same physical service
order as the clock. The deadline bounds the real arrival, which is available
at the first cut following that arrival in the service order. -/
def RealTaggedDelivery {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (R : EventualRealTimeCuts.RealTiming E) : Prop :=
  ∀ i r p q, R.order.gst ≤ R.order.time i → X.taggedSent i r p q →
    E.survives q → ∃ d arrival, X.taggedDelivered i d r p q ∧
      R.order.time i ≤ arrival ∧ arrival ≤ R.order.time i + R.deliveryBound ∧
      (∀ j, arrival < R.order.time j → d ≤ j)

theorem taggedTiming_of_real {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} {σ M : Type} {algo : RoundAlgo n σ M}
    {X : TaggedExecution E B algo} {R : EventualRealTimeCuts.RealTiming E}
    (hReal : RealTaggedDelivery X R) : TaggedTiming X R.toClockTiming := by
  constructor
  intro i r p q hi hs hq
  obtain ⟨d, arrival, hdel, ha, hd, hread⟩ := hReal i r p q (R.gst_le_time hi) hs hq
  obtain ⟨j, hj, hjbound, _⟩ := R.index_after_arrival hi hq ha hd
  exact ⟨d, (X.taggedDelivered_valid i d r p q hdel).2, (hread j hj).trans hjbound, hdel⟩

/-- Real-time consensus properties at physical service cuts. Agreement and validity
include decisions by processes that later stop. -/
structure ConsensusSpec {n f : Nat} (E : EventualDistributedClock.Execution n f)
    (input : Fin n → Bool) (output : Nat → Fin n → Option Bool) : Prop where
  persistent : ∀ {u v p x}, u ≤ v → output u p = some x → output v p = some x
  agreement : ∀ {u v p q x y}, output u p = some x → output v q = some y → x = y
  unanimous : ∀ {u p x y}, (∀ q, input q = y) → output u p = some x → x = y
  validity : ∀ {u p x}, output u p = some x → ∃ q, input q = x
  termination : ∀ p, E.survives p → ∃ t x, output t p = some x

private theorem algA_real_consensus {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {B : Nat → Nat} (hn : 0 < n) (input : Fin n → Bool)
    (X : TaggedExecution E B (algARoundAlgo f hn input))
    (hB : StrictlyIncreasing B) (hres : 2 * f < n)
    (terminate : ∀ p, E.survives p → ∃ t x, (simState X t p).algoState.decided = some x) :
    ConsensusSpec E input (fun t p => (simState X t p).algoState.decided) where
  persistent := algA_sim_decision_persistent hn (by omega) input X hB
  agreement := algA_sim_uniform_agreement hn (by omega) input X hB
  unanimous := algA_sim_unanimous_validity hn (by omega) input X hB
  validity := algA_sim_validity_some_initial hn (by omega) input X hB
  termination := terminate

/-- Theorem 25.25 under known real timing bounds with unknown stabilization time.
The chosen round width uses the real timing bounds via their cut budgets and
does not depend on the stabilization time or any future execution event. -/
theorem real_consensus_fixed_width {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {offset width : Nat} (hn : 0 < n) (input : Fin n → Bool)
    (X : TaggedExecution E (fixedBoundaries offset width) (algARoundAlgo f hn input))
    (R : EventualRealTimeCuts.RealTiming E) (hReal : RealTaggedDelivery X R)
    (hres : 2 * f < n) (hwidth : minRoundWidth R.toClockTiming ≤ width) :
    ConsensusSpec E input (fun t p => (simState X t p).algoState.decided) := by
  have hpos : 0 < width := by
    unfold minRoundWidth at hwidth
    omega
  apply algA_real_consensus hn input X (fixedBoundaries_strictlyIncreasing offset width hpos) hres
  exact algA_sim_termination hn input X R.toClockTiming (taggedTiming_of_real hReal) hres
    (fixedBoundaries_strictlyIncreasing offset width hpos) 0
    (fun r _ => by rw [fixedBoundaries_width]; exact hwidth)

/-- Theorem 25.25 with unknown fixed real timing bounds. The algorithm chooses
growing windows independently of the actual service and delivery bounds. -/
theorem real_consensus_growing {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {offset : Nat} (hn : 0 < n) (input : Fin n → Bool)
    (X : TaggedExecution E (growingBoundaries offset) (algARoundAlgo f hn input))
    (R : EventualRealTimeCuts.RealTiming E) (hReal : RealTaggedDelivery X R) (hres : 2 * f < n) :
    ConsensusSpec E input (fun t p => (simState X t p).algoState.decided) :=
  algA_real_consensus hn input X (growingBoundaries_strictlyIncreasing offset) hres
    (algA_sim_termination_growing hn input X R.toClockTiming (taggedTiming_of_real hReal) hres)

end DistributedAlgorithms.IOA.EventualTimedRoundSimulation

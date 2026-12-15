import DistributedAlgorithms.IOA.SynchronousStepsAsyncConsensus
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Theorem 25.24: Impossibility of 1-stop binary consensus with asynchronous processes and bounded-delay reliable FIFO channels

Lynch's Theorem 25.24 uses a retiming reduction: deterministic time-oblivious asynchronous processes communicating
over reliable directed FIFO channels with arbitrary real message delay bound `d > 0` cannot
solve uniform binary consensus with unanimous validity and termination for every correct
process when at most one process permanently stops and `2 ≤ n`.

## Structure

1. **Private local helpers** for finite maxima over `Fin n`, list prefixes, monotonic wire
   prefix lengths, and sender-tag index bounds.
2. **General bounded-delay FIFO execution model (`BoundedFIFOExecution`)**: per-process
   independent asynchronous real-time schedules `stepTime : Fin n → Nat → ℝ` (with arbitrary
   real offsets, no upper/lower step-gap bounds, strict monotonicity across live steps, and
   non-Zeno unbounded time for correct processes), physical per-wire delivery tables
   `wireDelivery` including trailing deliveries after a recipient stops, strict causality
   `sendTime < recvTime`, real delay bound `recvTime - sendTime ≤ d`, FIFO delivery timestamps,
   and exact inbox provenance.
3. **Cut-sequence retiming of `SyncExecution`**: constructs a strictly increasing cut sequence
   `cutSeq E` with `cutSeq E 0 = 0` such that all sends on all finitely many directed wires in
   ticks `< cutSeq E k` are delivered before `cutSeq E (k + 1)`. Using `Nat.find` for block
   ranks, assigns strictly increasing divergent real timestamps
   `t₀ + (d / 2) * (r + (t - c r) / (c (r + 1) - c r))`
   so every sent occurrence has real delay strictly less than `d` while leaving local step
   indices, arrivals, states, sends, and decisions unchanged.
4. **Impossibility reduction**: maps bounded-delay consensus correctness to
   `SolvesSyncFIFOConsensus` and closes via `no_one_stop_consensus` and
   `sync_fifo_one_stop_no_decision`, including a step-index-free `TimeObliviousProtocol`
   corollary (`theorem_25_24`).
-/

namespace DistributedAlgorithms.IOA.BoundedDelayFIFOConsensus

open DistributedAlgorithms.IOA.SynchronousStepsAsyncConsensus

/-! ## 1. Local finite-maximum, prefix, and wire-length helpers -/

private def maxOnFin : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f 0) (maxOnFin fun i => f i.succ)

private theorem le_maxOnFin : ∀ {m : Nat} (f : Fin m → Nat) (i : Fin m), f i ≤ maxOnFin f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact Nat.le_max_left _ _
    · intro j
      exact Nat.le_trans (le_maxOnFin (fun k => f k.succ) j) (Nat.le_max_right _ _)

private theorem prefix_length_le {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁.length ≤ l₂.length := by
  rcases h with ⟨l₃, rfl⟩
  simp

private theorem prefix_getElem?_eq {α : Type} {l₁ l₂ : List α} {i : Nat}
    (h : l₁ <+: l₂) (hi : i < l₁.length) :
    l₂[i]? = l₁[i]? := by
  rcases h with ⟨l₃, rfl⟩
  exact List.getElem?_append_left hi

private theorem mem_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : x ∈ l := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).choose
  have hget : l[i] = x := by
    have hsome := List.getElem?_eq_getElem hi
    rw [h] at hsome
    simpa using hsome.symm
  rw [← hget]
  exact List.getElem_mem hi

private theorem deliveredOnWirePrefix_len_mono {n : Nat} {M : Type}
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (deliveredOnWirePrefix arrivals q p t₁).length ≤
      (deliveredOnWirePrefix arrivals q p t₂).length := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [deliveredOnWirePrefix, List.length_append]
    omega

private theorem sentOnWirePrefix_len_mono {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (inputs : Fin n → Bool) (stopAfter : Fin n → Option Nat)
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (sentOnWirePrefix P inputs stopAfter arrivals q p t₁).length ≤
      (sentOnWirePrefix P inputs stopAfter arrivals q p t₂).length := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [sentOnWirePrefix, List.length_append]
    omega

private theorem filterFor_tag_eq {n : Nat} {M : Type} (p : Fin n) (stepIdx : Nat)
    (sends : List (Fin n × M)) {tag : Nat} {m : M}
    (hmem : (tag, m) ∈ filterFor p stepIdx sends) : tag = stepIdx := by
  unfold filterFor at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨msg, _, hmsg⟩
  by_cases hdest : msg.1 = p
  · simp [hdest] at hmsg
    exact hmsg.1.symm
  · simp [hdest] at hmsg

/-- Any occurrence tagged with `sendStep` in `sentOnWirePrefix ... t` already occurs
within `sentOnWirePrefix ... (sendStep + 1)`. -/
private theorem sentOnWirePrefix_idx_lt_of_tag {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (inputs : Fin n → Bool) (stopAfter : Fin n → Option Nat)
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n) :
    ∀ (t i sendStep : Nat) (payload : M),
      (sentOnWirePrefix P inputs stopAfter arrivals q p t)[i]? = some (sendStep, payload) →
      i < (sentOnWirePrefix P inputs stopAfter arrivals q p (sendStep + 1)).length
  | 0, _, _, _, h => by
    simp [sentOnWirePrefix] at h
  | t + 1, i, sendStep, payload, h => by
    have h' : (sentOnWirePrefix P inputs stopAfter arrivals q p t ++
        sentOnWireAt P inputs stopAfter arrivals q p t)[i]? = some (sendStep, payload) := h
    by_cases hlt : i < (sentOnWirePrefix P inputs stopAfter arrivals q p t).length
    · rw [List.getElem?_append_left hlt] at h'
      exact sentOnWirePrefix_idx_lt_of_tag P inputs stopAfter arrivals q p t i sendStep payload h'
    · have hge : (sentOnWirePrefix P inputs stopAfter arrivals q p t).length ≤ i :=
        Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at h'
      have hmem : (sendStep, payload) ∈ sentOnWireAt P inputs stopAfter arrivals q p t :=
        mem_of_getElem?_eq_some h'
      have htag : sendStep = t := filterFor_tag_eq p t _ hmem
      rw [htag]
      exact (List.getElem?_eq_some_iff.mp h).choose

/-! ## 2. General asynchronous bounded-delay FIFO execution model -/

/-- Physical delivery record for the `i`-th message occurrence on a directed wire:
the delivered payload, its real delivery timestamp, and the recipient's local step
index at which it is consumed (`none` for trailing deliveries after a stop). -/
structure WireDelivery (M : Type) where
  payload : M
  recvTime : ℝ
  consumedAt : Option Nat

/-- An admissible execution of a deterministic time-oblivious protocol `P` with
asynchronous processes (independent per-process real schedules `stepTime`, unbounded
for correct processes, with no bounded step-rate assumption), at most one permanent
stop, and reliable directed FIFO channels with real message delay bound `d > 0`.

Process transitions never observe `stepTime`; `k` is solely process `p`'s local step
index. Receive may occur at or before the consuming local step (`recvTime ≤ stepTime p r`,
ordered receive-before-compute on equality), while every channel transmission takes
strictly positive real time (`stepTime q sendStep < recvTime ≤ stepTime q sendStep + d`).
Deliveries at stopped recipients continue physically with `consumedAt = none`. -/
structure BoundedFIFOExecution {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (d : ℝ) where
  delayPos : 0 < d
  inputs : Fin n → Bool
  stopAfter : Fin n → Option Nat
  arrivals : Fin n → Nat → List (Fin n × M)
  stepTime : Fin n → Nat → ℝ
  wireDelivery : Fin n → Fin n → Nat → Option (WireDelivery M)
  oneStop : SyncOneStop stopAfter
  stepTime_strictMono : ∀ p k,
    Live stopAfter p (k + 1) → stepTime p k < stepTime p (k + 1)
  stepTime_unbounded : ∀ p, stopAfter p = none →
    ∀ T : ℝ, ∃ k : Nat, T < stepTime p k
  reliable_bounded_delivery : ∀ q p t i sendStep payload,
    (sentOnWirePrefix P inputs stopAfter arrivals q p t)[i]? = some (sendStep, payload) →
    ∃ del : WireDelivery M,
      wireDelivery q p i = some del ∧
      del.payload = payload ∧
      stepTime q sendStep < del.recvTime ∧
      del.recvTime - stepTime q sendStep ≤ d ∧
      (stopAfter p = none → del.consumedAt.isSome) ∧
      (∀ r, del.consumedAt = some r →
        Live stopAfter p r ∧
        del.recvTime ≤ stepTime p r ∧
        (deliveredOnWirePrefix arrivals q p r).length ≤ i ∧
        i < (deliveredOnWirePrefix arrivals q p (r + 1)).length ∧
        (deliveredOnWirePrefix arrivals q p (r + 1))[i]? = some payload)
  inbox_provenance : ∀ q p r i payload,
    Live stopAfter p r →
    (deliveredOnWirePrefix arrivals q p r).length ≤ i →
    i < (deliveredOnWirePrefix arrivals q p (r + 1)).length →
    (deliveredOnWirePrefix arrivals q p (r + 1))[i]? = some payload →
    ∃ t sendStep del,
      (sentOnWirePrefix P inputs stopAfter arrivals q p t)[i]? = some (sendStep, payload) ∧
      wireDelivery q p i = some del ∧
      del.payload = payload ∧
      del.consumedAt = some r ∧
      stepTime q sendStep < del.recvTime ∧
      del.recvTime ≤ stepTime p r
  wire_provenance : ∀ q p i del,
    wireDelivery q p i = some del →
    ∃ t sendStep, (sentOnWirePrefix P inputs stopAfter arrivals q p t)[i]? =
      some (sendStep, del.payload)
  wire_fifo_time : ∀ q p i₁ i₂ del₁ del₂,
    i₁ < i₂ →
    wireDelivery q p i₁ = some del₁ →
    wireDelivery q p i₂ = some del₂ →
    del₁.recvTime ≤ del₂.recvTime

/-- Stopped processes emit no sends at or after their stop boundary. -/
theorem stopped_no_sends {n : Nat} {M S : Type} {P : SyncProtocol n M S} {d : ℝ}
    (B : BoundedFIFOExecution P d) {p : Fin n} {L k : Nat}
    (hstop : B.stopAfter p = some L) (hk : L ≤ k) :
    syncStepSends P B.inputs B.stopAfter B.arrivals p k = [] := by
  unfold syncStepSends
  rw [hstop]
  have hnot : ¬ (k < L) := by omega
  simp [hnot]

/-- Stopped processes never emit local decisions at or after their stop boundary. -/
theorem stopped_no_decision {n : Nat} {M S : Type} {P : SyncProtocol n M S} {d : ℝ}
    (B : BoundedFIFOExecution P d) {p : Fin n} {L k : Nat}
    (hstop : B.stopAfter p = some L) (hk : L ≤ k) :
    syncStepDecision P B.inputs B.stopAfter B.arrivals p k = none := by
  unfold syncStepDecision
  rw [hstop]
  have hnot : ¬ (k < L) := by omega
  simp [hnot]

/-- Messages sent to a stopped recipient that are not consumed before its stop boundary
are still physically delivered within real delay `d` as trailing unconsumed deliveries. -/
theorem trailing_delivery_after_stop {n : Nat} {M S : Type} {P : SyncProtocol n M S} {d : ℝ}
    (B : BoundedFIFOExecution P d) {q p : Fin n} {L t i sendStep : Nat} {payload : M}
    (hstop : B.stopAfter p = some L)
    (hi : (sentOnWirePrefix P B.inputs B.stopAfter B.arrivals q p t)[i]? =
      some (sendStep, payload))
    (hnot_before : (deliveredOnWirePrefix B.arrivals q p L).length ≤ i) :
    ∃ del : WireDelivery M,
      B.wireDelivery q p i = some del ∧
      del.payload = payload ∧
      B.stepTime q sendStep < del.recvTime ∧
      del.recvTime - B.stepTime q sendStep ≤ d ∧
      del.consumedAt = none := by
  obtain ⟨del, hwd, hpay, hstrict, hbound, _, hcons⟩ :=
    B.reliable_bounded_delivery q p t i sendStep payload hi
  refine ⟨del, hwd, hpay, hstrict, hbound, ?_⟩
  cases hca : del.consumedAt with
  | none => rfl
  | some r =>
    obtain ⟨hLive, _, _, hr_lt, _⟩ := hcons r hca
    have hr_lt_L : r < L := by
      simpa [Live, hstop] using hLive
    have hm := deliveredOnWirePrefix_len_mono B.arrivals q p (show r + 1 ≤ L by omega)
    omega

/-- Uniform agreement (including pre-crash decisions) under reliable FIFO channels
with real delay bound `d`. -/
def BoundedUniformAgreement {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (d : ℝ) : Prop :=
  ∀ (B : BoundedFIFOExecution P d) (p₁ p₂ : Fin n) (k₁ k₂ : Nat) (b₁ b₂ : Bool),
    syncStepDecision P B.inputs B.stopAfter B.arrivals p₁ k₁ = some b₁ →
    syncStepDecision P B.inputs B.stopAfter B.arrivals p₂ k₂ = some b₂ →
    b₁ = b₂

/-- Unanimity / validity (including pre-crash decisions) under reliable FIFO channels
with real delay bound `d`. -/
def BoundedUnanimity {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (d : ℝ) : Prop :=
  ∀ (B : BoundedFIFOExecution P d) (b : Bool),
    (∀ p, B.inputs p = b) →
    ∀ (p : Fin n) (k : Nat) (b' : Bool),
      syncStepDecision P B.inputs B.stopAfter B.arrivals p k = some b' →
      b' = b

/-- Every correct (non-stopping) process eventually decides under reliable FIFO
channels with real delay bound `d`. -/
def BoundedTermination {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (d : ℝ) : Prop :=
  ∀ (B : BoundedFIFOExecution P d) (p : Fin n),
    B.stopAfter p = none →
    ∃ k b, syncStepDecision P B.inputs B.stopAfter B.arrivals p k = some b

/-- A protocol solves 1-stop uniform binary consensus with unanimous validity and
correct-process termination under asynchronous processes and reliable directed FIFO
channels with real delay bound `d`. -/
structure SolvesBoundedFIFOConsensus {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (d : ℝ) : Prop where
  agreement : BoundedUniformAgreement P d
  unanimity : BoundedUnanimity P d
  termination : BoundedTermination P d

/-! ## 3. Cut-sequence retiming of any `SyncExecution` -/

/-- Delivery horizon for all messages sent on wire `q → p` in ticks `< t`. -/
noncomputable def coverTick {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) (t : Nat) : Nat :=
  Classical.choose (E.eventualDelivery q p t)

theorem coverTick_spec {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) (t : Nat) :
    (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t).length ≤
      (deliveredOnWirePrefix E.arrivals q p (coverTick E q p t)).length :=
  Classical.choose_spec (E.eventualDelivery q p t)

/-- Uniform finite delivery horizon across all `n²` directed wires for ticks `< t`. -/
noncomputable def uniformCoverTick {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (t : Nat) : Nat :=
  maxOnFin fun q => maxOnFin fun p => coverTick E q p t

theorem uniformCoverTick_spec {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) (t : Nat) :
    (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t).length ≤
      (deliveredOnWirePrefix E.arrivals q p (uniformCoverTick E t)).length := by
  have hle : coverTick E q p t ≤ uniformCoverTick E t :=
    Nat.le_trans (le_maxOnFin (fun p' => coverTick E q p' t) p)
      (le_maxOnFin (fun q' => maxOnFin fun p' => coverTick E q' p' t) q)
  exact Nat.le_trans (coverTick_spec E q p t)
    (deliveredOnWirePrefix_len_mono E.arrivals q p hle)

/-- Strictly increasing cut sequence `c` starting at `0`, where every send on any
directed wire in ticks `< c k` is delivered in ticks `< c (k + 1)`. -/
noncomputable def cutSeq {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) : Nat → Nat
  | 0 => 0
  | k + 1 => max (cutSeq E k + 1) (uniformCoverTick E (cutSeq E k))

theorem cutSeq_zero {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) : cutSeq E 0 = 0 := rfl

theorem cutSeq_lt_succ {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (k : Nat) : cutSeq E k < cutSeq E (k + 1) := by
  have h : cutSeq E k + 1 ≤ cutSeq E (k + 1) := Nat.le_max_left _ _
  omega

theorem cutSeq_mono {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    cutSeq E k₁ ≤ cutSeq E k₂ := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_of_lt (cutSeq_lt_succ E m))

theorem cutSeq_strictMono {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {k₁ k₂ : Nat} (hlt : k₁ < k₂) :
    cutSeq E k₁ < cutSeq E k₂ :=
  Nat.lt_of_lt_of_le (cutSeq_lt_succ E k₁) (cutSeq_mono E hlt)

theorem le_cutSeq {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) : ∀ k : Nat, k ≤ cutSeq E k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := le_cutSeq E k
    have hlt := cutSeq_lt_succ E k
    omega

theorem cutSeq_covers {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) (k : Nat) :
    (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p (cutSeq E k)).length ≤
      (deliveredOnWirePrefix E.arrivals q p (cutSeq E (k + 1))).length := by
  have hle : uniformCoverTick E (cutSeq E k) ≤ cutSeq E (k + 1) := Nat.le_max_right _ _
  exact Nat.le_trans (uniformCoverTick_spec E q p (cutSeq E k))
    (deliveredOnWirePrefix_len_mono E.arrivals q p hle)

theorem exists_cut_gt {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (t : Nat) : ∃ k, t < cutSeq E (k + 1) :=
  ⟨t, Nat.lt_of_le_of_lt (le_cutSeq E t) (cutSeq_lt_succ E t)⟩

section BlockRank
open Classical

/-- Block rank of logical tick `t`: the least `k` with `t < cutSeq E (k + 1)`. -/
noncomputable def blockRank {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (t : Nat) : Nat :=
  Nat.find (exists_cut_gt E t)

theorem lt_cutSeq_blockRank_succ {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (t : Nat) :
    t < cutSeq E (blockRank E t + 1) :=
  Nat.find_spec (exists_cut_gt E t)

theorem blockRank_le_of_lt {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {t k : Nat} (h : t < cutSeq E (k + 1)) :
    blockRank E t ≤ k :=
  Nat.find_min' (exists_cut_gt E t) h

theorem cutSeq_blockRank_le {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (t : Nat) :
    cutSeq E (blockRank E t) ≤ t := by
  cases hr : blockRank E t with
  | zero =>
    rw [cutSeq_zero]
    exact Nat.zero_le t
  | succ k =>
    have hlt : k < Nat.find (exists_cut_gt E t) := by
      change k < blockRank E t
      omega
    have hmin : ¬ (t < cutSeq E (k + 1)) := Nat.find_min (exists_cut_gt E t) hlt
    omega

end BlockRank

theorem blockRank_cutSeq {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (k : Nat) :
    blockRank E (cutSeq E k) = k := by
  apply Nat.le_antisymm
  · exact blockRank_le_of_lt E (cutSeq_lt_succ E k)
  · by_contra hlt
    have hle : blockRank E (cutSeq E k) + 1 ≤ k := by omega
    have h1 := lt_cutSeq_blockRank_succ E (cutSeq E k)
    have h2 := cutSeq_mono E hle
    omega

/-- Strictly increasing, divergent real retiming of logical ticks `t : Nat` with
channel delay budget `d > 0` and arbitrary starting real clock offset `t₀ : ℝ`.
Block `r` occupies the half-open real interval `[t₀ + (d/2) * r, t₀ + (d/2) * (r + 1))`. -/
noncomputable def retime {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (d t₀ : ℝ) (t : Nat) : ℝ :=
  let r := blockRank E t
  t₀ + (d / 2) *
    ((r : ℝ) + ((t - cutSeq E r : Nat) : ℝ) / ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ))

theorem retime_ge_block_start {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) (t : Nat) :
    t₀ + (d / 2) * (blockRank E t : ℝ) ≤ retime E d t₀ t := by
  unfold retime
  dsimp only
  set r := blockRank E t
  have hden_pos : (0 : ℝ) < ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (cutSeq_lt_succ E r))
  have hfrac_nonneg :
      0 ≤ ((t - cutSeq E r : Nat) : ℝ) / ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
  nlinarith

theorem retime_lt_block_end {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) (t : Nat) :
    retime E d t₀ t < t₀ + (d / 2) * ((blockRank E t : ℝ) + 1) := by
  unfold retime
  dsimp only
  set r := blockRank E t with hr
  have hle : cutSeq E r ≤ t := by
    rw [hr]
    exact cutSeq_blockRank_le E t
  have hlt : t < cutSeq E (r + 1) := by
    rw [hr]
    exact lt_cutSeq_blockRank_succ E t
  have hden_pos : (0 : ℝ) < ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (cutSeq_lt_succ E r))
  have hnum_lt : ((t - cutSeq E r : Nat) : ℝ) < ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) :=
    Nat.cast_lt.mpr (by omega)
  have hfrac_lt :
      ((t - cutSeq E r : Nat) : ℝ) / ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) < 1 :=
    (div_lt_one hden_pos).mpr hnum_lt
  nlinarith

/-- Reusable retiming monotonicity lemma: real timestamps strictly increase with tick index. -/
theorem retime_strictMono {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) {t₁ t₂ : Nat} (ht : t₁ < t₂) :
    retime E d t₀ t₁ < retime E d t₀ t₂ := by
  have hr_le : blockRank E t₁ ≤ blockRank E t₂ :=
    blockRank_le_of_lt E (Nat.lt_trans ht (lt_cutSeq_blockRank_succ E t₂))
  rcases Nat.eq_or_lt_of_le hr_le with hreq | hrlt
  · unfold retime
    dsimp only
    rw [hreq]
    set r := blockRank E t₂
    have hle₁ : cutSeq E r ≤ t₁ := hreq ▸ cutSeq_blockRank_le E t₁
    have hden_pos : (0 : ℝ) < ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (cutSeq_lt_succ E r))
    have hnum_lt : ((t₁ - cutSeq E r : Nat) : ℝ) < ((t₂ - cutSeq E r : Nat) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    have hdiv_lt :
        ((t₁ - cutSeq E r : Nat) : ℝ) / ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) <
          ((t₂ - cutSeq E r : Nat) : ℝ) / ((cutSeq E (r + 1) - cutSeq E r : Nat) : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right hnum_lt (inv_pos.mpr hden_pos)
    nlinarith
  · have h1 := retime_lt_block_end E hd t₀ t₁
    have h2 := retime_ge_block_start E hd t₀ t₂
    have hcast : (blockRank E t₁ : ℝ) + 1 ≤ (blockRank E t₂ : ℝ) := by
      have hsucc : blockRank E t₁ + 1 ≤ blockRank E t₂ := hrlt
      exact_mod_cast hsucc
    nlinarith

theorem retime_mono {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    retime E d t₀ t₁ ≤ retime E d t₀ t₂ := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (retime_strictMono E hd t₀ hlt)

theorem retime_cutSeq {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (d t₀ : ℝ) (k : Nat) :
    retime E d t₀ (cutSeq E k) = t₀ + (d / 2) * (k : ℝ) := by
  simp only [retime, blockRank_cutSeq, Nat.sub_self, Nat.cast_zero, zero_div, add_zero]

theorem retime_zero {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (d t₀ : ℝ) :
    retime E d t₀ 0 = t₀ := by
  have h := retime_cutSeq E d t₀ 0
  rw [cutSeq_zero, Nat.cast_zero, mul_zero, add_zero] at h
  exact h

/-- Reusable non-Zeno lemma: retimed timestamps diverge above every real bound `T`. -/
theorem retime_unbounded {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ T : ℝ) :
    ∃ t : Nat, T < retime E d t₀ t := by
  obtain ⟨k, hk⟩ := Archimedean.arch (T - t₀ + 1) (show (0 : ℝ) < d / 2 by linarith)
  rw [nsmul_eq_mul] at hk
  refine ⟨cutSeq E k, ?_⟩
  rw [retime_cutSeq]
  linarith

/-- Any message sent in block `r` has its actual delivery tick strictly before `cutSeq E (r + 2)`. -/
theorem delivery_lt_cutSeq_add_two {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {q p : Fin n} {t i sendStep deliverStep : Nat} {payload : M}
    (hi : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t)[i]? =
      some (sendStep, payload))
    (hdel_le : (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i) :
    deliverStep < cutSeq E (blockRank E sendStep + 2) := by
  have hidx :
      i < (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p (sendStep + 1)).length :=
    sentOnWirePrefix_idx_lt_of_tag P E.inputs E.stopAfter E.arrivals q p t i sendStep payload hi
  have hstep_le : sendStep + 1 ≤ cutSeq E (blockRank E sendStep + 1) :=
    lt_cutSeq_blockRank_succ E sendStep
  have hsent_le := sentOnWirePrefix_len_mono P E.inputs E.stopAfter E.arrivals q p hstep_le
  have hcov := cutSeq_covers E q p (blockRank E sendStep + 1)
  change _ ≤ (deliveredOnWirePrefix E.arrivals q p (cutSeq E (blockRank E sendStep + 2))).length
    at hcov
  have hlt_del : (deliveredOnWirePrefix E.arrivals q p deliverStep).length <
      (deliveredOnWirePrefix E.arrivals q p (cutSeq E (blockRank E sendStep + 2))).length := by
    omega
  by_contra hge
  have hle : cutSeq E (blockRank E sendStep + 2) ≤ deliverStep := Nat.le_of_not_lt hge
  have hm := deliveredOnWirePrefix_len_mono E.arrivals q p hle
  omega

/-- Strict delay bound `< d` between the retimed send and delivery ticks of an occurrence. -/
theorem retime_delay_lt {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ)
    {q p : Fin n} {t i sendStep deliverStep : Nat} {payload : M}
    (hi : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t)[i]? =
      some (sendStep, payload))
    (hdel_le : (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i) :
    retime E d t₀ deliverStep - retime E d t₀ sendStep < d := by
  have hlt_cut : deliverStep < cutSeq E ((blockRank E sendStep + 1) + 1) :=
    delivery_lt_cutSeq_add_two E hi hdel_le
  have hrank_le : blockRank E deliverStep ≤ blockRank E sendStep + 1 :=
    blockRank_le_of_lt E hlt_cut
  have hsend_ge := retime_ge_block_start E hd t₀ sendStep
  have hdel_lt := retime_lt_block_end E hd t₀ deliverStep
  have hrank_cast : (blockRank E deliverStep : ℝ) ≤ (blockRank E sendStep : ℝ) + 1 := by
    exact_mod_cast hrank_le
  nlinarith

/-- Reusable send-deadline lemma: every sent occurrence on directed wire `q → p`
in `E` has a delivery tick whose retimed timestamp satisfies strict causality and
real delay `≤ d`. -/
theorem retime_send_deadline {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ)
    {q p : Fin n} {t i sendStep : Nat} {payload : M}
    (hi : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t)[i]? =
      some (sendStep, payload)) :
    ∃ deliverStep : Nat,
      (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i ∧
      i < (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1)).length ∧
      (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1))[i]? = some payload ∧
      retime E d t₀ sendStep < retime E d t₀ deliverStep ∧
      retime E d t₀ deliverStep - retime E d t₀ sendStep ≤ d := by
  obtain ⟨deliverStep, hd_le, hd_lt, _, hlt_step, hget⟩ :=
    E.occurrence_schedule q p t hi
  exact ⟨deliverStep, hd_le, hd_lt, hget,
    retime_strictMono E hd t₀ hlt_step,
    le_of_lt (retime_delay_lt E hd t₀ hi hd_le)⟩

/-! ## 4. Embedding retimed `SyncExecution`s into `BoundedFIFOExecution` -/

/-- Occurrence index `i` crosses the delivered prefix on directed wire `q → p` at some tick. -/
def IsDeliveredIdx {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) (i : Nat) : Prop :=
  ∃ deliverStep,
    (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i ∧
    i < (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1)).length

private theorem deliveredIdx_unique {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {q p : Fin n} {i d₁ d₂ : Nat}
    (h₁_le : (deliveredOnWirePrefix E.arrivals q p d₁).length ≤ i)
    (h₁_lt : i < (deliveredOnWirePrefix E.arrivals q p (d₁ + 1)).length)
    (h₂_le : (deliveredOnWirePrefix E.arrivals q p d₂).length ≤ i)
    (h₂_lt : i < (deliveredOnWirePrefix E.arrivals q p (d₂ + 1)).length) :
    d₁ = d₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm := deliveredOnWirePrefix_len_mono E.arrivals q p (show d₁ + 1 ≤ d₂ by omega)
    omega
  · have hm := deliveredOnWirePrefix_len_mono E.arrivals q p (show d₂ + 1 ≤ d₁ by omega)
    omega

section RetimeWire
open Classical

/-- Physical wire-delivery table induced by retiming `E` with budget `d` and offset `t₀`. -/
noncomputable def retimeWireDelivery {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (d t₀ : ℝ) (q p : Fin n) (i : Nat) :
    Option (WireDelivery M) :=
  if h : IsDeliveredIdx E q p i then
    let deliverStep := Classical.choose h
    have hlt : i < (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1)).length :=
      (Classical.choose_spec h).2
    some
      { payload := (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1))[i]'hlt
        recvTime := retime E d t₀ deliverStep
        consumedAt := if Live E.stopAfter p deliverStep then some deliverStep else none }
  else
    none

theorem retimeWireDelivery_eq_of_tick {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (d t₀ : ℝ) {q p : Fin n} {i deliverStep : Nat} {payload : M}
    (hle : (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i)
    (hlt : i < (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1)).length)
    (hget : (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1))[i]? = some payload) :
    retimeWireDelivery E d t₀ q p i =
      some
        { payload := payload
          recvTime := retime E d t₀ deliverStep
          consumedAt := if Live E.stopAfter p deliverStep then some deliverStep else none } := by
  have hdel : IsDeliveredIdx E q p i := ⟨deliverStep, hle, hlt⟩
  have hchoose : Classical.choose hdel = deliverStep :=
    deliveredIdx_unique E (Classical.choose_spec hdel).1 (Classical.choose_spec hdel).2 hle hlt
  unfold retimeWireDelivery
  rw [dite_eq_left hdel]
  dsimp only
  have hpay :
      (deliveredOnWirePrefix E.arrivals q p (Classical.choose hdel + 1))[i]'(Classical.choose_spec hdel).2 =
        payload := by
    have hsome := List.getElem?_eq_getElem (Classical.choose_spec hdel).2
    have hvalue :
        (deliveredOnWirePrefix E.arrivals q p (Classical.choose hdel + 1))[i]? =
          some payload := by
      rw [hchoose, hget]
    exact Option.some.inj (hsome.symm.trans hvalue)
  have hrecv : retime E d t₀ (Classical.choose hdel) = retime E d t₀ deliverStep :=
    congrArg (retime E d t₀) hchoose
  have hcons :
      (if Live E.stopAfter p (Classical.choose hdel) then some (Classical.choose hdel) else none) =
        (if Live E.stopAfter p deliverStep then some deliverStep else none) := by
    rw [hchoose]
  apply congrArg some
  rw [hpay, hrecv, hcons]

theorem retimeWireDelivery_some_spec {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (d t₀ : ℝ) {q p : Fin n} {i : Nat} {del : WireDelivery M}
    (h : retimeWireDelivery E d t₀ q p i = some del) :
    ∃ deliverStep,
      (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i ∧
      i < (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1)).length ∧
      del.recvTime = retime E d t₀ deliverStep ∧
      (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1))[i]? = some del.payload := by
  unfold retimeWireDelivery at h
  by_cases hdel : IsDeliveredIdx E q p i
  · rw [dite_eq_left hdel] at h
    injection h with hEq
    refine ⟨Classical.choose hdel, (Classical.choose_spec hdel).1, (Classical.choose_spec hdel).2, ?_⟩
    rw [← hEq]
    exact ⟨rfl, List.getElem?_eq_getElem (Classical.choose_spec hdel).2⟩
  · rw [dite_eq_right hdel] at h
    cases h

end RetimeWire

private theorem sent_of_delivered {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {q p : Fin n} {r i : Nat} {payload : M}
    (hi : i < (deliveredOnWirePrefix E.arrivals q p (r + 1)).length)
    (hget : (deliveredOnWirePrefix E.arrivals q p (r + 1))[i]? = some payload) :
    ∃ sendStep, (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p r)[i]? =
      some (sendStep, payload) := by
  have hmap := (prefix_getElem?_eq (E.causalFIFO q p r) hi).trans hget
  rw [List.getElem?_map] at hmap
  cases hsent : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p r)[i]? with
  | none => simp [hsent] at hmap
  | some entry =>
    have hpayload : entry.2 = payload := by simpa [hsent] using hmap
    exact ⟨entry.1, by simp [← hpayload]⟩


/-- **Trace-transfer construction**: every `SyncExecution E` can be retimed for any
real delay bound `d > 0` and arbitrary starting real clock offset `t₀ : ℝ` into a valid
`BoundedFIFOExecution P d` with identical inputs, stop boundary, ordered arrivals,
local states, sends, and decisions. -/
noncomputable def retimeExecution {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) :
    BoundedFIFOExecution P d where
  delayPos := hd
  inputs := E.inputs
  stopAfter := E.stopAfter
  arrivals := E.arrivals
  stepTime := fun _ k => retime E d t₀ k
  wireDelivery := retimeWireDelivery E d t₀
  oneStop := E.oneStop
  stepTime_strictMono := fun _ k _ => retime_strictMono E hd t₀ (Nat.lt_succ_self k)
  stepTime_unbounded := fun _ _ T => retime_unbounded E hd t₀ T
  reliable_bounded_delivery := by
    intro q p t i sendStep payload hi
    obtain ⟨deliverStep, hd_le, hd_lt, _, hlt_step, hget⟩ :=
      E.occurrence_schedule q p t hi
    have hw := retimeWireDelivery_eq_of_tick E d t₀ hd_le hd_lt hget
    refine ⟨_, hw, rfl, retime_strictMono E hd t₀ hlt_step,
      le_of_lt (retime_delay_lt E hd t₀ hi hd_le), ?_, ?_⟩
    · intro hcorr
      have hLive : Live E.stopAfter p deliverStep := by
        simp [Live, hcorr]
      rw [ite_eq_left hLive]
      rfl
    · intro r hr
      by_cases hLive : Live E.stopAfter p deliverStep
      · rw [ite_eq_left hLive] at hr
        injection hr with hEq
        subst hEq
        exact ⟨hLive, le_refl _, hd_le, hd_lt, hget⟩
      · rw [ite_eq_right hLive] at hr
        cases hr
  inbox_provenance := by
    intro q p r i payload hLive hr_le hr_lt hget
    obtain ⟨sendStep, hsent⟩ := sent_of_delivered E hr_lt hget
    obtain ⟨deliverStep, _, _, huniq, hlt_step, _⟩ :=
      E.occurrence_schedule q p r hsent
    have hreq : r = deliverStep := huniq r hr_le hr_lt
    rw [← hreq] at hlt_step
    have hw := retimeWireDelivery_eq_of_tick E d t₀ hr_le hr_lt hget
    rw [ite_eq_left hLive] at hw
    exact ⟨r, sendStep,
      { payload := payload, recvTime := retime E d t₀ r, consumedAt := some r },
      hsent, hw, rfl, rfl, retime_strictMono E hd t₀ hlt_step, le_refl _⟩
  wire_provenance := by
    intro q p i del hdel
    obtain ⟨r, _, hr_lt, _, hget⟩ := retimeWireDelivery_some_spec E d t₀ hdel
    obtain ⟨sendStep, hsent⟩ := sent_of_delivered E hr_lt hget
    exact ⟨r, sendStep, hsent⟩
  wire_fifo_time := by
    intro q p i₁ i₂ del₁ del₂ hlt h₁ h₂
    obtain ⟨d₁, hd₁_le, _, hrecv₁, _⟩ := retimeWireDelivery_some_spec E d t₀ h₁
    obtain ⟨d₂, _, hd₂_lt, hrecv₂, _⟩ := retimeWireDelivery_some_spec E d t₀ h₂
    rw [hrecv₁, hrecv₂]
    exact retime_mono E hd t₀ (E.fifo_order q p hlt hd₁_le hd₂_lt)

theorem retimeExecution_stepTime_zero {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) (p : Fin n) :
    (retimeExecution E hd t₀).stepTime p 0 = t₀ :=
  retime_zero E d t₀

theorem retimeExecution_preserves_state {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) (p : Fin n) (k : Nat) :
    let B := retimeExecution E hd t₀
    syncState P B.inputs B.arrivals p k = syncState P E.inputs E.arrivals p k := rfl

theorem retimeExecution_preserves_sends {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) (p : Fin n) (k : Nat) :
    let B := retimeExecution E hd t₀
    syncStepSends P B.inputs B.stopAfter B.arrivals p k =
      syncStepSends P E.inputs E.stopAfter E.arrivals p k := rfl

theorem retimeExecution_preserves_decision {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) (p : Fin n) (k : Nat) :
    let B := retimeExecution E hd t₀
    syncStepDecision P B.inputs B.stopAfter B.arrivals p k =
      syncStepDecision P E.inputs E.stopAfter E.arrivals p k := rfl

/-! ## 5. Reduction to `SynchronousStepsAsyncConsensus` and Theorem 25.24 -/

/-- Any protocol solving 1-stop bounded-delay FIFO consensus for some real `d > 0`
also solves 1-stop synchronous-processor asynchronous-FIFO consensus. -/
theorem solvesSync_of_solvesBounded {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    {d : ℝ} (hd : 0 < d) (hsol : SolvesBoundedFIFOConsensus P d) :
    SolvesSyncFIFOConsensus P where
  agreement := fun E p₁ p₂ k₁ k₂ b₁ b₂ h₁ h₂ =>
    hsol.agreement (retimeExecution E hd 0) p₁ p₂ k₁ k₂ b₁ b₂ h₁ h₂
  unanimity := fun E b hun p k b' hdec =>
    hsol.unanimity (retimeExecution E hd 0) b hun p k b' hdec
  termination := fun E p hcorr =>
    hsol.termination (retimeExecution E hd 0) p hcorr

/-- **Theorem 25.24 (local-step-indexed time-oblivious form)**: for any `2 ≤ n` and
any real channel delay bound `d > 0`, no deterministic time-oblivious protocol solves
1-stop uniform binary consensus with unanimous validity and correct-process termination
over asynchronous processes and reliable directed FIFO channels bounded by `d`. -/
theorem no_one_stop_bounded_fifo_consensus {n : Nat} {M S : Type}
    (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (P : SyncProtocol n M S) :
    ¬ SolvesBoundedFIFOConsensus P d :=
  fun hsol => no_one_stop_consensus hn P (solvesSync_of_solvesBounded hd hsol)

/-- Direct non-deciding witness form with arbitrary initial clock offset `t₀ : ℝ`:
any protocol satisfying uniform agreement, unanimity, and correct-process termination
for bounded-delay FIFO executions admits a valid bounded-delay execution starting at
real time `t₀` in which no process ever decides. -/
theorem bounded_fifo_one_stop_no_decision {n : Nat} {M S : Type}
    (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) (P : SyncProtocol n M S)
    (hagree : BoundedUniformAgreement P d)
    (hun : BoundedUnanimity P d)
    (hterm : BoundedTermination P d) :
    ∃ B : BoundedFIFOExecution P d,
      (∀ p, B.stepTime p 0 = t₀) ∧
      ∀ p k b, syncStepDecision P B.inputs B.stopAfter B.arrivals p k ≠ some b := by
  have hsync := solvesSync_of_solvesBounded hd ⟨hagree, hun, hterm⟩
  obtain ⟨E, hnodec⟩ :=
    sync_fifo_one_stop_no_decision hn P hsync.agreement hsync.unanimity hsync.termination
  exact ⟨retimeExecution E hd t₀, retimeExecution_stepTime_zero E hd t₀, hnodec⟩

/-- A deterministic time-oblivious asynchronous protocol whose local transition
receives only `(p, state, inbox)` — neither a real-time clock nor a step-index argument. -/
structure TimeObliviousProtocol (n : Nat) (M S : Type) where
  init : Fin n → Bool → S
  transition : Fin n → S → List (Fin n × M) → SyncResult n M S

/-- Embed a step-index-free `TimeObliviousProtocol` as a `SyncProtocol` ignoring the
local step index. -/
def TimeObliviousProtocol.toSyncProtocol {n : Nat} {M S : Type}
    (P : TimeObliviousProtocol n M S) : SyncProtocol n M S where
  init := P.init
  transition := fun p _ s inbox => P.transition p s inbox

/-- **Theorem 25.24**: no deterministic time-oblivious asynchronous protocol can solve
1-stop uniform binary consensus with unanimous validity and correct-process termination
over reliable directed FIFO channels bounded by arbitrary real delay `d > 0` when `2 ≤ n`. -/
theorem theorem_25_24 {n : Nat} {M S : Type}
    (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (P : TimeObliviousProtocol n M S) :
    ¬ SolvesBoundedFIFOConsensus P.toSyncProtocol d :=
  no_one_stop_bounded_fifo_consensus hn hd P.toSyncProtocol

end DistributedAlgorithms.IOA.BoundedDelayFIFOConsensus

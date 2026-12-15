import Mathlib
import DistributedAlgorithms.IOA.TimedRoundBarrier
import DistributedAlgorithms.StoppingAgreement

/-!
# Timed round consensus

Each process sends its FloodSet state in tagged heartbeat packets and finishes a round
at a later receive-or-timeout tick. A process crashing during a broadcast may send the
payload to a subset of its peers. A local round advances only after every sent matching
packet has reached the receiver.

The first unfinished round gives a synchronous stopping schedule. The actual inbox at
each completed round agrees with this schedule, and its failure count is bounded by
physical crashes. Thus the synchronous consensus proof applies to every timed decision,
including a decision by a process that later crashes.
-/

namespace DistributedAlgorithms.IOA.TimedRoundConsensus

open DistributedAlgorithms.IOA.TimedHeartbeatDetector
open DistributedAlgorithms.IOA.TimedRoundBarrier
open Classical

/-- Round data goes only to the directed slots selected at the sending tick. A
heartbeat without a round payload contributes no tag. -/
noncomputable def tagOf {n : ℕ} (send : ℕ → Fin n → Option ℕ)
    (slots : StoppingConsensus.PartialSends n) : RoundTagMap n :=
  fun s p q =>
    if h : ∃ r, send r p = some s ∧ slots r p q = true then some (Nat.find h)
    else none

section

variable {n : ℕ} {P : TimingParams}

/-! ### Round-Boundary Protocol Specification -/

/-- A round-by-round protocol execution layered on a timed heartbeat execution `E`.
    - `send r p = some s` records the heartbeat tick cut `s` at which `p`
      sends its round-`r` payload along the directed `slots` for that round.
    - `finish r p = some c` records the heartbeat tick cut `c` at which `p` crosses the
      round-`r` `Advance` barrier and completes round `r`.
    - Local strict ordering enforces `send 0 < finish 0 < send 1 < finish 1 < ...` per
      process without restricting relative progress across processes or crash order.
    - Eager local rules (`eager_send_zero`, `eager_send_succ`, `eager_finish`) require
      taking the first eligible send or advance action without assuming termination. -/
structure Protocol (E : Execution n P) where
  send : ℕ → Fin n → Option ℕ
  finish : ℕ → Fin n → Option ℕ
  slots : StoppingConsensus.PartialSends n
  /-- An incomplete broadcast represents a failure during this send step. The
  payload subset is indexed at the heartbeat tick, and the crash is ordered
  after that tick at the same real time. -/
  crash_of_omitted_slot : ∀ {r : ℕ} {p q : Fin n} {s : ℕ},
    send r p = some s → p ≠ q → slots r p q = false →
      ∃ c, s < c ∧ E.time c = E.time s ∧ E.event c = Event.crash p
  send_tick : ∀ {r : ℕ} {p : Fin n} {s : ℕ},
    send r p = some s → E.event s = Event.tick p
  send_after_prev_finish : ∀ {r : ℕ} {p : Fin n} {s : ℕ},
    send (r + 1) p = some s → ∃ c, finish r p = some c ∧ c < s
  finish_after_send : ∀ {r : ℕ} {p : Fin n} {c : ℕ},
    finish r p = some c → ∃ s, send r p = some s ∧ s < c
  finish_advance : ∀ {r : ℕ} {p : Fin n} {c : ℕ},
    finish r p = some c → Advance E (tagOf send slots) r c p
  eager_send_zero : ∀ {p : Fin n} {k : ℕ},
    E.event k = Event.tick p → ∃ s ≤ k, send 0 p = some s
  eager_send_succ : ∀ {r : ℕ} {p : Fin n} {c k : ℕ},
    finish r p = some c → c < k → E.event k = Event.tick p →
      ∃ s ≤ k, send (r + 1) p = some s
  eager_finish : ∀ {r : ℕ} {p : Fin n} {s k : ℕ},
    send r p = some s → s < k → Advance E (tagOf send slots) r k p →
      ∃ c ≤ k, finish r p = some c

/-! ### Local Ordering, Prefix Structure, and Exact Tag Matching -/

/-- Sends at higher rounds occur strictly after sends at all lower rounds on the same process. -/
theorem send_lt_of_lt {E : Execution n P} (proto : Protocol E)
    {r₁ r₂ : ℕ} {p : Fin n} {s₂ : ℕ}
    (hlt : r₁ < r₂) (hsend₂ : proto.send r₂ p = some s₂) :
    ∃ s₁, proto.send r₁ p = some s₁ ∧ s₁ < s₂ := by
  induction r₂ generalizing s₂ with
  | zero => omega
  | succ r ih =>
    rcases proto.send_after_prev_finish hsend₂ with ⟨c, hfin, hcs₂⟩
    rcases proto.finish_after_send hfin with ⟨s, hs, hsc⟩
    by_cases hEq : r₁ = r
    · subst hEq
      exact ⟨s, hs, Nat.lt_trans hsc hcs₂⟩
    · have hrlt : r₁ < r := by omega
      rcases ih hrlt hs with ⟨s₁, hs₁, hs₁s⟩
      exact ⟨s₁, hs₁, Nat.lt_trans hs₁s (Nat.lt_trans hsc hcs₂)⟩

/-- Each heartbeat tick of `p` carries at most one round broadcast. -/
theorem send_round_unique {E : Execution n P} (proto : Protocol E)
    {r₁ r₂ : ℕ} {p : Fin n} {s : ℕ}
    (h₁ : proto.send r₁ p = some s) (h₂ : proto.send r₂ p = some s) :
    r₁ = r₂ := by
  by_cases hlt : r₁ < r₂
  · rcases send_lt_of_lt proto hlt h₂ with ⟨s₁, hs₁, hs₁s⟩
    rw [h₁] at hs₁
    have : s = s₁ := Option.some.inj hs₁
    omega
  · by_cases hgt : r₂ < r₁
    · rcases send_lt_of_lt proto hgt h₁ with ⟨s₂, hs₂, hs₂s⟩
      rw [h₂] at hs₂
      have : s = s₂ := Option.some.inj hs₂
      omega
    · omega

/-- The round and slot of a packet identify its actual sending tick. -/
theorem tagOf_eq_some_iff {E : Execution n P} (proto : Protocol E)
    (s : ℕ) (p q : Fin n) (r : ℕ) :
    tagOf proto.send proto.slots s p q = some r ↔
      proto.send r p = some s ∧ proto.slots r p q = true := by
  unfold tagOf
  by_cases h : ∃ r', proto.send r' p = some s ∧ proto.slots r' p q = true
  · rw [dite_eq_left h]
    constructor
    · intro heq
      have hr : Nat.find h = r := Option.some.inj heq
      rw [← hr]
      exact Nat.find_spec h
    · intro hs
      exact congrArg some (send_round_unique proto (Nat.find_spec h).1 hs.1)
  · rw [dite_eq_right h]
    constructor
    · intro heq
      cases heq
    · intro hs
      exact (h ⟨r, hs⟩).elim

/-- A partial broadcast cannot be followed by another tick of that sender. -/
theorem no_tick_after_omitted_slot {E : Execution n P} (proto : Protocol E)
    {r s k : ℕ} {p q : Fin n} (hs : proto.send r p = some s) (hpq : p ≠ q)
    (hslot : proto.slots r p q = false) (hsk : s < k)
    (htick : E.event k = Event.tick p) : False := by
  obtain ⟨c, _, htime, hcrash⟩ := proto.crash_of_omitted_slot hs hpq hslot
  have hspacing := E.tick_spacing hsk (proto.send_tick hs) htick
  have hbefore := E.time_mono (Nat.le_of_lt (E.tick_lt_crash htick hcrash))
  linarith [P.ha_pos]

/-- Every completed round sent to every distinct destination. -/
theorem slot_of_finish {E : Execution n P} (proto : Protocol E)
    {r c : ℕ} {p q : Fin n} (hfinish : proto.finish r p = some c) (hpq : p ≠ q) :
    proto.slots r p q = true := by
  cases hslot : proto.slots r p q with
  | true => rfl
  | false =>
    obtain ⟨s, hs, hsc⟩ := proto.finish_after_send hfinish
    exact (no_tick_after_omitted_slot proto hs hpq hslot hsc
      (proto.finish_advance hfinish).1).elim

/-- Finishes at higher rounds occur strictly after finishes at all lower rounds on the same process. -/
theorem finish_lt_of_lt {E : Execution n P} (proto : Protocol E)
    {r₁ r₂ : ℕ} {p : Fin n} {c₂ : ℕ}
    (hlt : r₁ < r₂) (hfin₂ : proto.finish r₂ p = some c₂) :
    ∃ c₁, proto.finish r₁ p = some c₁ ∧ c₁ < c₂ := by
  induction r₂ generalizing c₂ with
  | zero => omega
  | succ r ih =>
    rcases proto.finish_after_send hfin₂ with ⟨s, hsend, hsc₂⟩
    rcases proto.send_after_prev_finish hsend with ⟨c, hfin, hcs⟩
    by_cases hEq : r₁ = r
    · subst hEq
      exact ⟨c, hfin, Nat.lt_trans hcs hsc₂⟩
    · have hrlt : r₁ < r := by omega
      rcases ih hrlt hfin with ⟨c₁, hc₁, hc₁c⟩
      exact ⟨c₁, hc₁, Nat.lt_trans hc₁c (Nat.lt_trans hcs hsc₂)⟩

/-- Completed rounds of a process form a downward-closed prefix with no gaps. -/
theorem finish_of_le {E : Execution n P} (proto : Protocol E)
    {r₁ r₂ : ℕ} {p : Fin n} {c₂ : ℕ}
    (hle : r₁ ≤ r₂) (hfin₂ : proto.finish r₂ p = some c₂) :
    ∃ c₁, proto.finish r₁ p = some c₁ := by
  by_cases hEq : r₁ = r₂
  · subst hEq
    exact ⟨c₂, hfin₂⟩
  · rcases finish_lt_of_lt proto (Nat.lt_of_le_of_ne hle hEq) hfin₂ with ⟨c₁, hc₁, _⟩
    exact ⟨c₁, hc₁⟩

/-- Once a process fails to finish round `k`, it sends no payloads for any strictly later round. -/
theorem send_none_of_finish_none_lt {E : Execution n P} (proto : Protocol E)
    {k r : ℕ} {p : Fin n}
    (hnone : proto.finish k p = none) (hkr : k < r) :
    proto.send r p = none := by
  cases hs : proto.send r p with
  | none => rfl
  | some s =>
    cases r with
    | zero => omega
    | succ r' =>
      rcases proto.send_after_prev_finish hs with ⟨c', hc', _⟩
      rcases finish_of_le proto (by omega : k ≤ r') hc' with ⟨c, hc⟩
      rw [hnone] at hc
      cases hc

/-! ### Barrier Reception vs. Actual Sends -/

/-- Any `Heard` witness comes from a distinct peer that actually broadcast that round. -/
theorem heard_implies_ne_and_send {E : Execution n P} (proto : Protocol E)
    {r c : ℕ} {q p : Fin n}
    (hheard : Heard E (tagOf proto.send proto.slots) r c q p) :
    p ≠ q ∧ ∃ s, proto.send r p = some s ∧ proto.slots r p q = true := by
  rcases hheard with ⟨_, _, s, hrecv, _, htag⟩
  have hqp : q ≠ p := (E.recv_valid hrecv).1
  exact ⟨Ne.symm hqp, s, (tagOf_eq_some_iff proto s p q r).mp htag⟩

/-- At any actual round-`r` finish cut `c` of `q` under `P.SafeTimeout`, a distinct peer `p`
    has been `Heard` by `q` for round `r` iff `p` actually sent the packet to `q`.
    No sent round-`r` packet is ignored (even if `q` already timed `p` out), and no unsent
    message can be admitted. -/
theorem heard_iff_send {E : Execution n P} (proto : Protocol E)
    (hsafe : P.SafeTimeout) {r c : ℕ} {q p : Fin n}
    (hfin : proto.finish r q = some c) (hpq : p ≠ q) :
    Heard E (tagOf proto.send proto.slots) r c q p ↔ ∃ s, proto.send r p = some s ∧ proto.slots r p q = true := by
  constructor
  · intro hheard
    exact (heard_implies_ne_and_send proto hheard).2
  · rintro ⟨s, hsend, hslot⟩
    have hadv : Advance E (tagOf proto.send proto.slots) r c q := proto.finish_advance hfin
    have htick : E.event s = Event.tick p := proto.send_tick hsend
    have htag : tagOf proto.send proto.slots s p q = some r := (tagOf_eq_some_iff proto s p q r).mpr ⟨hsend, hslot⟩
    exact ready_preserves_sent E (tagOf proto.send proto.slots) hsafe hadv.2 hpq htick htag

/-! ### Extracted Synchronous Stopping Schedule and Partial-Sends Fragment -/

/-- Extracted stopping schedule: `some k` where `k` is the first round that `p` fails to
    finish, or `none` if `p` finishes every round. -/
noncomputable def schedule {E : Execution n P} (proto : Protocol E) :
    StoppingConsensus.Schedule n :=
  fun p =>
    if h : ∃ r, proto.finish r p = none then
      some (Nat.find h)
    else
      none

/-- The fragment in the first uncompleted round records exactly the sent slots. -/
def partialSends {E : Execution n P} (proto : Protocol E) :
    StoppingConsensus.PartialSends n :=
  fun t p q => (proto.send t p).isSome && proto.slots t p q

theorem schedule_eq_none_iff {E : Execution n P} (proto : Protocol E) (p : Fin n) :
    schedule proto p = none ↔ ∀ r, ∃ c, proto.finish r p = some c := by
  unfold schedule
  by_cases h : ∃ r, proto.finish r p = none
  · rw [dite_eq_left h]
    constructor
    · intro heq; cases heq
    · intro hall
      rcases h with ⟨r, hr⟩
      rcases hall r with ⟨c, hc⟩
      rw [hr] at hc
      cases hc
  · rw [dite_eq_right h]
    constructor
    · intro _ r
      cases hfr : proto.finish r p with
      | none => exact (h ⟨r, hfr⟩).elim
      | some c => exact ⟨c, rfl⟩
    · intro _; rfl

theorem finish_none_of_schedule_eq_some {E : Execution n P} (proto : Protocol E)
    {p : Fin n} {k : ℕ} (hs : schedule proto p = some k) :
    proto.finish k p = none := by
  unfold schedule at hs
  by_cases h : ∃ r, proto.finish r p = none
  · rw [dite_eq_left h] at hs
    have hEq : Nat.find h = k := Option.some.inj hs
    rw [← hEq]
    exact Nat.find_spec h
  · rw [dite_eq_right h] at hs
    cases hs

theorem finish_of_lt_schedule {E : Execution n P} (proto : Protocol E)
    {p : Fin n} {r k : ℕ} (hs : schedule proto p = some k) (hrk : r < k) :
    ∃ c, proto.finish r p = some c := by
  unfold schedule at hs
  by_cases h : ∃ r', proto.finish r' p = none
  · rw [dite_eq_left h] at hs
    have hEq : Nat.find h = k := Option.some.inj hs
    have hrlt : r < Nat.find h := by omega
    have hne : proto.finish r p ≠ none := Nat.find_min h hrlt
    cases hfr : proto.finish r p with
    | none => exact (hne hfr).elim
    | some c => exact ⟨c, rfl⟩
  · rw [dite_eq_right h] at hs
    cases hs

theorem live_zero {E : Execution n P} (proto : Protocol E) (p : Fin n) :
    StoppingConsensus.live (schedule proto) 0 p = true := by
  unfold StoppingConsensus.live
  cases schedule proto p <;> simp

theorem live_succ_iff {E : Execution n P} (proto : Protocol E) (t : ℕ) (p : Fin n) :
    StoppingConsensus.live (schedule proto) (t + 1) p = true ↔
      ∃ c, proto.finish t p = some c := by
  unfold StoppingConsensus.live
  cases hs : schedule proto p with
  | none =>
    simp only [true_iff]
    exact (schedule_eq_none_iff proto p).mp hs t
  | some k =>
    simp only [decide_eq_true_eq]
    constructor
    · intro hle
      exact finish_of_lt_schedule proto hs (by omega)
    · rintro ⟨c, hc⟩
      by_contra hnot
      have hkt : k ≤ t := by omega
      rcases finish_of_le proto hkt hc with ⟨ck, hck⟩
      have hnone := finish_none_of_schedule_eq_some proto hs
      rw [hnone] at hck
      cases hck

/-- `live (schedule proto) t p = true` iff `t = 0` or process `p` actually finished round `t - 1`. -/
theorem live_iff {E : Execution n P} (proto : Protocol E) (t : ℕ) (p : Fin n) :
    StoppingConsensus.live (schedule proto) t p = true ↔
      t = 0 ∨ ∃ c, proto.finish (t - 1) p = some c := by
  cases t with
  | zero => simp [live_zero]
  | succ t => simp [live_succ_iff]

/-- The extracted schedule emits exactly the actual directed round packets. -/
theorem emitted_iff_send {E : Execution n P} (proto : Protocol E)
    (t : ℕ) (p q : Fin n) :
    StoppingConsensus.emitted (schedule proto) (partialSends proto) t p q = true ↔
      p ≠ q ∧ ∃ s, proto.send t p = some s ∧ proto.slots t p q = true := by
  unfold StoppingConsensus.emitted
  rw [Bool.and_eq_true, bne_iff_ne]
  apply and_congr_right
  intro hpq
  have sent_of_finish {c : ℕ} (hc : proto.finish t p = some c) :
      ∃ s, proto.send t p = some s ∧ proto.slots t p q = true := by
    obtain ⟨s, hs, _⟩ := proto.finish_after_send hc
    exact ⟨s, hs, slot_of_finish proto hc hpq⟩
  cases hs : schedule proto p with
  | none =>
    obtain ⟨c, hc⟩ := (schedule_eq_none_iff proto p).mp hs t
    simpa using sent_of_finish hc
  | some k =>
    change (if t < k then true else if t = k then partialSends proto t p q else false) = true ↔ _
    by_cases hlt : t < k
    · obtain ⟨c, hc⟩ := finish_of_lt_schedule proto hs hlt
      simp [hlt, sent_of_finish hc]
    · by_cases heq : t = k
      · subst k
        cases hsend : proto.send t p <;> simp [hsend, partialSends]
      · have hnone :=
          send_none_of_finish_none_lt proto (finish_none_of_schedule_eq_some proto hs)
            (show k < t by omega)
        simp [hlt, heq, hnone]

/-! ### Actual FloodSet Inbox, Local State, and Refinement to `StoppingConsensus.run` -/

/-- Actual round-`r` inbox received by `q` at its finish cut `c`: every distinct peer
    `p ≠ q` heard by `q` for round `r` by cut `c` delivers its old round-`r` state `old p`;
    self-slots and unheard peers contribute `none`. -/
noncomputable def actualInbox {E : Execution n P} (proto : Protocol E)
    (r c : ℕ) (old : Fin n → List Bool) (q p : Fin n) : Option (List Bool) :=
  if p ≠ q ∧ Heard E (tagOf proto.send proto.slots) r c q p then some (old p) else none

/-- Local FloodSet state of each process after `t` rounds in `proto`.
    At round `0` each process starts with `[input q]`. At round `t + 1`, if `q` finishes
    round `t` at cut `c`, it unions its previous state with `actualInbox`; otherwise its
    local state freezes. -/
noncomputable def actualState {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) : ℕ → Fin n → List Bool
  | 0 => fun q => [input q]
  | t + 1 => fun q =>
    let old := actualState proto input t
    match proto.finish t q with
    | some c => StoppingConsensus.update (old q) (actualInbox proto t c old q)
    | none => old q

/-- At an actual round-`t` finish cut `c` of `q` under `P.SafeTimeout`, `actualInbox` agrees
    pointwise with `StoppingConsensus.packet` for the extracted schedule and fragment. -/
theorem actualInbox_eq_packet {E : Execution n P} (proto : Protocol E)
    (hsafe : P.SafeTimeout) {t c : ℕ} {q : Fin n}
    (hfin : proto.finish t q = some c) (old : Fin n → List Bool) :
    actualInbox proto t c old q =
      fun p => StoppingConsensus.packet (schedule proto) (partialSends proto) t old p q := by
  funext p
  unfold actualInbox StoppingConsensus.packet
  by_cases hpq : p = q
  · subst hpq
    have hne : ¬ (p ≠ p ∧ Heard E (tagOf proto.send proto.slots) t c p p) := fun h => h.1 rfl
    have hemit : ¬ (StoppingConsensus.emitted (schedule proto) (partialSends proto) t p p = true) := by
      rw [emitted_iff_send]
      exact fun h => h.1 rfl
    rw [ite_eq_right hne, ite_eq_right hemit]
  · have hiff : Heard E (tagOf proto.send proto.slots) t c q p ↔
        StoppingConsensus.emitted (schedule proto) (partialSends proto) t p q = true := by
      rw [heard_iff_send proto hsafe hfin hpq, emitted_iff_send]
      exact ⟨fun h => ⟨hpq, h⟩, fun h => h.2⟩
    by_cases hheard : Heard E (tagOf proto.send proto.slots) t c q p
    · rw [ite_eq_left ⟨hpq, hheard⟩, ite_eq_left (hiff.mp hheard)]
    · have hnot : ¬ (p ≠ q ∧ Heard E (tagOf proto.send proto.slots) t c q p) := fun h => hheard h.2
      have hnotemit :
          ¬ (StoppingConsensus.emitted (schedule proto) (partialSends proto) t p q = true) :=
        fun h => hheard (hiff.mpr h)
      rw [ite_eq_right hnot, ite_eq_right hnotemit]

/-- Main refinement theorem: under `P.SafeTimeout`, the actual FloodSet local state after `t`
    rounds coincides with `StoppingConsensus.run` on the extracted schedule and fragment. -/
theorem actual_state_eq_run {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout) (t : ℕ) :
    actualState proto input t =
      StoppingConsensus.run input (schedule proto) (partialSends proto) t := by
  induction t with
  | zero =>
    funext q
    rfl
  | succ t ih =>
    funext q
    dsimp only [actualState, StoppingConsensus.run]
    cases hfin : proto.finish t q with
    | none =>
      dsimp only
      have hnotlive : ¬ (StoppingConsensus.live (schedule proto) (t + 1) q = true) := by
        intro hlive
        rcases (live_succ_iff proto t q).mp hlive with ⟨c, hc⟩
        rw [hfin] at hc
        cases hc
      rw [ite_eq_right hnotlive, ih]
    | some c =>
      dsimp only
      have hlive : StoppingConsensus.live (schedule proto) (t + 1) q = true :=
        (live_succ_iff proto t q).mpr ⟨c, hfin⟩
      have hinbox := actualInbox_eq_packet proto hsafe hfin (actualState proto input t)
      rw [ite_eq_left hlive, hinbox, ih]

/-! ### Correct-Process Completion and Physical Crash Budget -/

/-- Process `p` is physically correct in `E` iff it never crashes (remains alive at all cuts). -/
def Correct (E : Execution n P) (p : Fin n) : Prop :=
  ∀ k, E.alive k p

/-- Auxiliary list induction used to combine per-peer send/crash witness cuts across
    `List.finRange n` into a single common upper bound `u` for `TimedRoundBarrier.advance_by`. -/
private lemma exists_common_bound {α : Type*} (l : List α) (Q : α → ℕ → Prop)
    (h : ∀ x ∈ l, ∃ w, Q x w) : ∃ u, ∀ x ∈ l, ∃ w ≤ u, Q x w := by
  induction l with
  | nil =>
    exact ⟨0, fun _ hx => by cases hx⟩
  | cons a tl ih =>
    rcases h a (by simp) with ⟨wa, hwa⟩
    rcases ih (fun x hx => h x (by simp [hx])) with ⟨utl, hutl⟩
    refine ⟨max wa utl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨wa, Nat.le_max_left _ _, hwa⟩
    · rcases hutl x hx with ⟨w, hw, hQw⟩
      exact ⟨w, Nat.le_trans hw (Nat.le_max_right _ _), hQw⟩

/-- Single-round completion step: once every correct process broadcasts round `r`, every
    correct receiver `q` crosses the barrier via `advance_by` after a common cutoff bounding
    its own send, all correct peers' sends, and all faulty peers' crash cuts. -/
private lemma correct_finishes_of_sends {E : Execution n P} (proto : Protocol E)
    {r : ℕ} (hsends : ∀ p : Fin n, Correct E p → ∃ s, proto.send r p = some s)
    {q : Fin n} (hq : Correct E q) :
    ∃ c, proto.finish r q = some c := by
  rcases hsends q hq with ⟨sq, hsend_q⟩
  let Q : Fin n → ℕ → Prop := fun p w =>
    p = q ∨ (E.event w = Event.tick p ∧ tagOf proto.send proto.slots w p q = some r) ∨
    E.event w = Event.crash p
  have hpeer_wit : ∀ p ∈ List.finRange n, ∃ w : ℕ, Q p w := by
    intro p _
    by_cases hpq : p = q
    · exact ⟨sq, Or.inl hpq⟩
    · by_cases hp : Correct E p
      · obtain ⟨sp, hsend_p⟩ := hsends p hp
        have hslot : proto.slots r p q = true := by
          cases hslot : proto.slots r p q with
          | true => rfl
          | false =>
            obtain ⟨cp, _, _, hcrash⟩ := proto.crash_of_omitted_slot hsend_p hpq hslot
            exact (E.not_alive_of_crash hcrash le_rfl (hp cp)).elim
        exact ⟨sp, Or.inr (Or.inl ⟨proto.send_tick hsend_p,
          (tagOf_eq_some_iff proto sp p q r).mpr ⟨hsend_p, hslot⟩⟩)⟩
      · obtain ⟨cp, hcrash_p⟩ := E.exists_crash_of_not_correct hp
        exact ⟨cp, Or.inr (Or.inr hcrash_p)⟩
  rcases exists_common_bound (List.finRange n) Q hpeer_wit with ⟨u₀, hu₀⟩
  let u : ℕ := max sq u₀
  have hpeers : ∀ p : Fin n, p ≠ q →
      (∃ s ≤ u, E.event s = Event.tick p ∧ tagOf proto.send proto.slots s p q = some r) ∨
      (∃ c ≤ u, E.event c = Event.crash p) := by
    intro p hpq
    rcases hu₀ p (List.mem_finRange p) with ⟨w, hwu₀, hw⟩
    have hwu : w ≤ u := Nat.le_trans hwu₀ (Nat.le_max_right sq u₀)
    rcases hw with heq | ⟨htick, htag⟩ | hcrash
    · exact (hpq heq).elim
    · exact Or.inl ⟨w, hwu, htick, htag⟩
    · exact Or.inr ⟨w, hwu, hcrash⟩
  rcases advance_by E (tagOf proto.send proto.slots) hq hpeers with ⟨k, huk, hadv, _⟩
  have hsqk : sq < k := Nat.lt_of_le_of_lt (Nat.le_max_left sq u₀) huk
  rcases proto.eager_finish hsend_q hsqk hadv with ⟨c, _, hfin⟩
  exact ⟨c, hfin⟩

/-- Every physically correct process finishes every round `r`. -/
theorem correct_finishes {E : Execution n P} (proto : Protocol E) (r : ℕ) :
    ∀ q : Fin n, Correct E q → ∃ c, proto.finish r q = some c := by
  induction r with
  | zero =>
    have hsends : ∀ p : Fin n, Correct E p → ∃ s, proto.send 0 p = some s := by
      intro p hp
      rcases E.next_tick_after hp 0 with ⟨w, _, htick, _⟩
      rcases proto.eager_send_zero htick with ⟨s, _, hsend⟩
      exact ⟨s, hsend⟩
    intro q hq
    exact correct_finishes_of_sends proto hsends hq
  | succ r ih =>
    have hsends : ∀ p : Fin n, Correct E p → ∃ s, proto.send (r + 1) p = some s := by
      intro p hp
      rcases ih p hp with ⟨c, hfin⟩
      rcases E.next_tick_after hp c with ⟨w, hcw, htick, _⟩
      rcases proto.eager_send_succ hfin hcw htick with ⟨s, _, hsend⟩
      exact ⟨s, hsend⟩
    intro q hq
    exact correct_finishes_of_sends proto hsends hq

/-- Physical crash schedule of `E`: assigns each crashed process its unique physical crash
    cut (via `Nat.find`) and each physically correct process `none`. -/
noncomputable def crashSchedule (E : Execution n P) : Fin n → Option ℕ :=
  fun p =>
    if h : ∃ c, E.event c = Event.crash p then
      some (Nat.find h)
    else
      none

/-- Number of distinct physically crashed processes in `E` (one entry per crashed process
    in `List.finRange n`). -/
noncomputable def crashedCount (E : Execution n P) : ℕ :=
  ((List.finRange n).filterMap (crashSchedule E)).length

theorem crashSchedule_eq_some_iff (E : Execution n P) (p : Fin n) (c : ℕ) :
    crashSchedule E p = some c ↔ E.event c = Event.crash p := by
  unfold crashSchedule
  by_cases h : ∃ c', E.event c' = Event.crash p
  · rw [dite_eq_left h]
    constructor
    · intro heq
      have hEq : Nat.find h = c := Option.some.inj heq
      rw [← hEq]
      exact Nat.find_spec h
    · intro hc
      exact congrArg some (E.crash_unique (Nat.find_spec h) hc)
  · rw [dite_eq_right h]
    constructor
    · intro heq; cases heq
    · intro hc; exact (h ⟨c, hc⟩).elim

theorem crashSchedule_eq_none_iff (E : Execution n P) (p : Fin n) :
    crashSchedule E p = none ↔ Correct E p := by
  unfold crashSchedule
  by_cases h : ∃ c, E.event c = Event.crash p
  · rw [dite_eq_left h]
    constructor
    · intro heq; cases heq
    · intro hcorr
      rcases h with ⟨c, hc⟩
      exact (E.not_alive_of_crash hc (Nat.le_refl c) (hcorr c)).elim
  · rw [dite_eq_right h]
    constructor
    · intro _
      by_contra hnc
      exact h (E.exists_crash_of_not_correct hnc)
    · intro _; rfl

/-- Generic `List.filterMap` length comparison used to bound `StoppingConsensus.events`
    (which filters `List.finRange n` by `schedule proto`) against `crashedCount E`
    (which filters `List.finRange n` by `crashSchedule E`). -/
private lemma filterMap_length_le_of_isSome_imp {α β γ : Type*}
    (l : List α) (f : α → Option β) (g : α → Option γ)
    (h : ∀ x ∈ l, (f x).isSome → (g x).isSome) :
    (l.filterMap f).length ≤ (l.filterMap g).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have htl : (tl.filterMap f).length ≤ (tl.filterMap g).length :=
      ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    cases hfa : f a <;> cases hga : g a <;> simp [hfa, hga] at ha ⊢ <;> omega

/-- A first missing finish in `proto` implies an actual physical crash in `E`. -/
theorem crashed_of_schedule_some {E : Execution n P} (proto : Protocol E)
    {p : Fin n} {k : ℕ} (hs : schedule proto p = some k) :
    ∃ c, E.event c = Event.crash p := by
  have hnc : ¬ Correct E p := by
    intro hcorr
    rcases correct_finishes proto k p hcorr with ⟨c, hc⟩
    have hnone := finish_none_of_schedule_eq_some proto hs
    rw [hnone] at hc
    cases hc
  exact E.exists_crash_of_not_correct hnc

/-- The extracted logical stopping budget never exceeds the number of distinct physically
    crashed processes in `E`. -/
theorem events_length_le_crashedCount {E : Execution n P} (proto : Protocol E) :
    (StoppingConsensus.events (schedule proto)).length ≤ crashedCount E := by
  unfold StoppingConsensus.events crashedCount
  apply filterMap_length_le_of_isSome_imp
  intro p _ hsched
  cases hs : schedule proto p with
  | none =>
    rw [hs] at hsched
    cases hsched
  | some k =>
    rcases crashed_of_schedule_some proto hs with ⟨c, hc⟩
    have hcs : crashSchedule E p = some c := (crashSchedule_eq_some_iff E p c).mpr hc
    simp [hcs]

/-! ### Observed Decisions and Uniform Binary Consensus Guarantees -/

/-- Decision observed at process `q` by cut `k` after `f + 1` rounds (i.e. once `q` has
    actually finished round `f` at some cut `c ≤ k`). Decisions are computed using
    `StoppingConsensus.decideValue false` and remain visible at all subsequent cuts even if
    `q` later crashes. -/
noncomputable def observedDecision {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (f k : ℕ) (q : Fin n) : Option Bool :=
  match proto.finish f q with
  | some c =>
      if c ≤ k then
        some (StoppingConsensus.decideValue false (actualState proto input (f + 1) q))
      else
        none
  | none => none

/-- Once `q` finishes round `f` at cut `c ≤ k`, its decision is observed at cut `k`. -/
theorem observedDecision_of_finish {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) {f c k : ℕ} {q : Fin n}
    (hfin : proto.finish f q = some c) (hck : c ≤ k) :
    observedDecision proto input f k q =
      some (StoppingConsensus.decideValue false (actualState proto input (f + 1) q)) := by
  unfold observedDecision
  rw [hfin]
  dsimp only
  exact ite_eq_left hck

/-- No decision is observed strictly before `q`'s round-`f` finishing cut. -/
theorem observedDecision_none_of_lt {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) {f c k : ℕ} {q : Fin n}
    (hfin : proto.finish f q = some c) (hkc : k < c) :
    observedDecision proto input f k q = none := by
  unfold observedDecision
  rw [hfin]
  dsimp only
  exact ite_eq_right (by omega)

/-- A process that never finishes round `f` never produces an observed decision. -/
theorem observedDecision_none_of_not_finished {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) {f k : ℕ} {q : Fin n}
    (hfin : proto.finish f q = none) :
    observedDecision proto input f k q = none := by
  unfold observedDecision
  rw [hfin]

theorem finish_le_of_observedDecision {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) {f k : ℕ} {q : Fin n} {b : Bool}
    (hdec : observedDecision proto input f k q = some b) :
    ∃ c ≤ k, proto.finish f q = some c ∧
      b = StoppingConsensus.decideValue false (actualState proto input (f + 1) q) := by
  unfold observedDecision at hdec
  cases hfin : proto.finish f q with
  | none =>
    rw [hfin] at hdec
    cases hdec
  | some c =>
    rw [hfin] at hdec
    dsimp only at hdec
    by_cases hck : c ≤ k
    · rw [ite_eq_left hck] at hdec
      exact ⟨c, hck, rfl, (Option.some.inj hdec).symm⟩
    · rw [ite_eq_right hck] at hdec
      cases hdec

/-- Any observed decision matches `StoppingConsensus.decision` on the extracted schedule. -/
theorem decision_of_observedDecision {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout)
    {f k : ℕ} {q : Fin n} {b : Bool}
    (hdec : observedDecision proto input f k q = some b) :
    StoppingConsensus.decision input (schedule proto) (partialSends proto) false f q = some b := by
  rcases finish_le_of_observedDecision proto input hdec with ⟨c, _, hfin, hb⟩
  have hlive : StoppingConsensus.live (schedule proto) (f + 1) q = true :=
    (live_succ_iff proto f q).mpr ⟨c, hfin⟩
  have hstate : actualState proto input (f + 1) q =
      StoppingConsensus.run input (schedule proto) (partialSends proto) (f + 1) q :=
    congrFun (actual_state_eq_run proto input hsafe (f + 1)) q
  unfold StoppingConsensus.decision
  rw [ite_eq_left hlive, ← hstate, ← hb]

/-- Irrevocability: once a decision is observed at cut `k₁`, the same decision remains
    observed at every later cut `k₂ ≥ k₁`, even if `q` crashes in the meantime. -/
theorem decision_irrevocable {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) {f k₁ k₂ : ℕ} {q : Fin n} {b : Bool}
    (hdec : observedDecision proto input f k₁ q = some b)
    (hle : k₁ ≤ k₂) :
    observedDecision proto input f k₂ q = some b := by
  rcases finish_le_of_observedDecision proto input hdec with ⟨c, hck₁, hfin, hb⟩
  rw [observedDecision_of_finish proto input hfin (Nat.le_trans hck₁ hle), ← hb]

/-- Uniform agreement: under `P.SafeTimeout` and at most `f` distinct physically crashed
    processes, any two processes that observe decisions (at possibly different cuts,
    including processes that subsequently crash) decide the same bit. -/
theorem uniform_agreement {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout)
    {f : ℕ} (hbudget : crashedCount E ≤ f)
    {k₁ k₂ : ℕ} {u v : Fin n} {a b : Bool}
    (hu : observedDecision proto input f k₁ u = some a)
    (hv : observedDecision proto input f k₂ v = some b) :
    a = b := by
  have hsched : (StoppingConsensus.events (schedule proto)).length ≤ f :=
    Nat.le_trans (events_length_le_crashedCount proto) hbudget
  have hdu := decision_of_observedDecision proto input hsafe hu
  have hdv := decision_of_observedDecision proto input hsafe hv
  exact StoppingConsensus.agreement input (schedule proto) (partialSends proto)
    false f hsched u v a b hdu hdv

/-- Unanimous validity: if every process has input `val`, any observed decision equals `val`. -/
theorem unanimous_validity {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout)
    {f k : ℕ} {q : Fin n} {val b : Bool}
    (hall : ∀ i : Fin n, input i = val)
    (hdec : observedDecision proto input f k q = some b) :
    b = val := by
  rcases finish_le_of_observedDecision proto input hdec with ⟨c, _, hfin, _⟩
  have hlive : StoppingConsensus.live (schedule proto) (f + 1) q = true :=
    (live_succ_iff proto f q).mpr ⟨c, hfin⟩
  have h1 := decision_of_observedDecision proto input hsafe hdec
  have h2 := StoppingConsensus.unanimous_validity
    input (schedule proto) (partialSends proto) false val hall f q hlive
  exact Option.some.inj (h1.symm.trans h2)

/-- Input validity (binary): any decided bit must be the input of some process.
    If no process has input `b`, then every `Bool` input equals `!b`, contradicting
    `unanimous_validity`. -/
theorem input_validity {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout)
    {f k : ℕ} {q : Fin n} {b : Bool}
    (hdec : observedDecision proto input f k q = some b) :
    ∃ i : Fin n, input i = b := by
  by_contra hno
  have hall : ∀ i : Fin n, input i = !b := by
    intro i
    have hne : input i ≠ b := fun h => hno ⟨i, h⟩
    cases hi : input i <;> cases hb : b <;> simp_all
  have hEq : b = !b := unanimous_validity proto input hsafe hall hdec
  cases b <;> cases hEq

/-- Termination for correct processes: every physically correct process finishes round `f`
    at an actual cut `c` and observes a decision at every cut `k ≥ c`. -/
theorem correct_decides {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (f : ℕ) {q : Fin n} (hq : Correct E q) :
    ∃ c b, proto.finish f q = some c ∧
      ∀ k, c ≤ k → observedDecision proto input f k q = some b := by
  rcases correct_finishes proto f q hq with ⟨c, hfin⟩
  refine ⟨c, StoppingConsensus.decideValue false (actualState proto input (f + 1) q), hfin, ?_⟩
  intro k hck
  exact observedDecision_of_finish proto input hfin hck

end

end DistributedAlgorithms.IOA.TimedRoundConsensus

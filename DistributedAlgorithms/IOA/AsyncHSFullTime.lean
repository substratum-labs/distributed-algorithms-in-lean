import DistributedAlgorithms.IOA.AsyncHSWireTime

namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Side Packet)
open scoped NNReal

section FullTime

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}
variable {r : Path (Config n) (Act n)} {time : Nat → ℝ≥0}
variable {bound : (tasks uid).Task → Option Duration}

/-- Per-hop pending-to-delivery latency bound `Δ` for Async HS: whenever a
packet `m` is pending in `e.1`'s outgoing buffer on edge `e` at step `a`,
it is delivered on `e` by `time a + Δ`. -/
def PendingHopCap (r : Path (Config n) (Act n)) (time : Nat → ℝ≥0) (Δ : ℝ≥0) : Prop :=
  ∀ e a m, m ∈ (node (r.stateAt a) e.1).pending e.2 →
    ∃ j ≥ a, ∃ t, r.events.get? j = some (.receive e m, t) ∧ time (j + 1) ≤ time a + Δ

/-- Per-packet wire delivery cap `d`: every physically sent packet on edge `e`
is delivered on `e` within `d` time units of its send. -/
def WireDeliveryCap (r : Path (Config n) (Act n)) (time : Nat → ℝ≥0) (d : ℝ≥0) : Prop :=
  ∀ e k m t, r.events.get? k = some (.send e m, t) →
    ∃ j > k, ∃ u, r.events.get? j = some (.receive e m, u) ∧ time (j + 1) ≤ time (k + 1) + d

/-- Queue-drain deadline: a packet at position `< Q` in a live node's pending
buffer on edge `e` is physically sent within `Q * ell` time units. -/
theorem hs_pending_send_deadline (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    {e : Edge n} {ell : Duration}
    (cap : bound (hsSendTask uid e) = some ell)
    (live : ∀ h, (node (r.stateAt h) e.1).stopped = false) :
    ∀ {k m} {pref suf : List Packet},
      (node (r.stateAt k) e.1).pending e.2 = pref ++ m :: suf →
      ∃ j ≥ k, ∃ t, r.events.get? j = some (.send e m, t) ∧
        time (j + 1) ≤ time k + ((pref.length + 1 : Nat) : ℝ≥0) * ell.val := by
  intro k m pref
  induction pref generalizing k with
  | nil =>
    intro suf hq
    obtain ⟨j, jk, t, _, sent, deadline, _⟩ :=
      hs_send_head_deadline run clock cap (fun h _ => live h) hq
    exact ⟨j, jk, t, sent, by simpa using deadline⟩
  | cons hd tl ih =>
    intro suf hq
    obtain ⟨j1, kj1, _, extra, _, dead1, nextQ⟩ :=
      hs_send_head_deadline run clock cap (fun h _ => live h) hq
    have nextEq : (node (r.stateAt (j1 + 1)) e.1).pending e.2 = tl ++ m :: (suf ++ extra) := by
      simpa [List.append_assoc] using nextQ
    obtain ⟨j2, j1j2, t2, sent2, dead2⟩ := ih nextEq
    refine ⟨j2, kj1.trans ((Nat.le_succ j1).trans j1j2), t2, sent2, ?_⟩
    calc time (j2 + 1)
        ≤ time (j1 + 1) + ((tl.length + 1 : Nat) : ℝ≥0) * ell.val := dead2
      _ ≤ (time k + ell.val) + ((tl.length + 1 : Nat) : ℝ≥0) * ell.val :=
          add_le_add_left dead1 _
      _ = time k + (((hd :: tl).length + 1 : Nat) : ℝ≥0) * ell.val := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- Bridge from concrete task-deadline send cap `ell`, per-packet `WireDeliveryCap d`,
and local pending-buffer bound `Q` to `PendingHopCap r time (Q * ell + d)`. -/
theorem pendingHopCap_of_wireCap (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    {ell : Duration} {d : ℝ≥0} {Q : Nat}
    (sendCap : ∀ e, bound (hsSendTask uid e) = some ell)
    (live : NoStops r)
    (qBound : ∀ k (e : Edge n), ((node (r.stateAt k) e.1).pending e.2).length ≤ Q)
    (wireCap : WireDeliveryCap r time d) :
    PendingHopCap r time ((Q : ℝ≥0) * ell.val + d) := by
  intro e a m hmem
  obtain ⟨pref, suf, hsplit⟩ := List.append_of_mem hmem
  have lenLe : pref.length + 1 ≤ Q := by
    have hlen := qBound a e
    rw [hsplit, List.length_append, List.length_cons] at hlen
    omega
  obtain ⟨j1, aj1, t1, sent1, dead1⟩ :=
    hs_pending_send_deadline run clock (sendCap e) (fun h => never_stopped run live e.1 h) hsplit
  obtain ⟨j2, j1j2, t2, recv2, dead2⟩ := wireCap e j1 m t1 sent1
  refine ⟨j2, aj1.trans (j1j2.le), t2, recv2, ?_⟩
  have hcast : ((pref.length + 1 : Nat) : ℝ≥0) * ell.val ≤ (Q : ℝ≥0) * ell.val :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lenLe) zero_le
  calc time (j2 + 1)
      ≤ time (j1 + 1) + d := dead2
    _ ≤ (time a + ((pref.length + 1 : Nat) : ℝ≥0) * ell.val) + d := add_le_add_left dead1 _
    _ ≤ (time a + (Q : ℝ≥0) * ell.val) + d := add_le_add_left (add_le_add_right hcast _) _
    _ = time a + ((Q : ℝ≥0) * ell.val + d) := by rw [add_assoc]

/-- Timed outbound probe traversal for `top`: `h + 1` hops take at most `(h + 1) * Δ`. -/
theorem timed_maximum_probe_hop
    (distinct : Function.Injective uid) (run : r.IsExecution (network uid))
    (live : NoStops r) {Δ : ℝ≥0} (hopCap : PendingHopCap r time Δ)
    {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side}
    (launched : Packet.out (uid top) phase dir (2^phase - 1) ∈ (node (r.stateAt a) top).pending dir)
    (h : Nat) (withinRing : h < n) (withinPhase : h < 2^phase) :
    ∃ k ≥ a, ∃ t,
      r.events.get? k = some
        (.receive (HS.directedOffset top dir h, dir) (.out (uid top) phase dir (2^phase - 1 - h)), t) ∧
      time (k + 1) ≤ time a + ((h + 1 : Nat) : ℝ≥0) * Δ := by
  induction h with
  | zero =>
    obtain ⟨k, ak, t, recv, dead⟩ := hopCap (top, dir) a _ launched
    refine ⟨k, ak, t, by simpa [HS.directedOffset_zero] using recv, by simpa using dead⟩
  | succ h ih =>
    obtain ⟨k, ak, t, received, deadK⟩ := ih (by omega) (by omega)
    have dest : topology.target (HS.directedOffset top dir h, dir) =
        HS.directedOffset top dir (h + 1) := HS.directedOffset_forward _ _ _ (by omega)
    have update := receive_node (run.2 _ _ _ received)
    have active := never_stopped run live (HS.directedOffset top dir (h + 1)) k
    rw [dest] at update
    have notOwn : uid top ≠ uid (HS.directedOffset top dir (h + 1)) :=
      fun eq => HS.directedOffset_ne top dir (h + 1) (by omega) withinRing (distinct eq.symm)
    have larger : ¬ uid top < uid (HS.directedOffset top dir (h + 1)) :=
      Nat.not_lt_of_ge (maximal _)
    have remains : 2^phase - 1 - h ≠ 0 := by omega
    have pending : Packet.out (uid top) phase dir (2^phase - 1 - (h + 1)) ∈
        (node (r.stateAt (k + 1)) (HS.directedOffset top dir (h + 1))).pending dir := by
      rw [Path.poststate received, update]
      have arithmetic : 2^phase - 1 - h - 1 = 2^phase - 1 - (h + 1) := by omega
      simp [incoming, active, HS.receive, notOwn, larger, remains, appendOut, arithmetic]
    obtain ⟨j, kj, u, delivered, deadJ⟩ := hopCap (HS.directedOffset top dir (h + 1), dir) (k + 1) _ pending
    refine ⟨j, by omega, u, delivered, ?_⟩
    calc time (j + 1)
        ≤ time (k + 1) + Δ := deadJ
      _ ≤ (time a + ((h + 1 : Nat) : ℝ≥0) * Δ) + Δ := add_le_add_left deadK _
      _ = time a + (((h + 1) + 1 : Nat) : ℝ≥0) * Δ := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring

/-- Timed long-phase election for `top`: when `n ≤ 2^phase`, election occurs
within `n * Δ` time units of launch. -/
theorem timed_maximum_long_probe_elects
    (distinct : Function.Injective uid) (run : r.IsExecution (network uid))
    (live : NoStops r) {Δ : ℝ≥0} (hopCap : PendingHopCap r time Δ)
    {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side} (long : n ≤ 2^phase)
    (launched : Packet.out (uid top) phase dir (2^phase - 1) ∈ (node (r.stateAt a) top).pending dir) :
    ∃ k ≥ a, (node (r.stateAt k) top).search.elected = true ∧
      time k ≤ time a + (n : ℝ≥0) * Δ := by
  have proper : n - 1 < n := by have := NeZero.ne n; omega
  obtain ⟨k, ak, t, received, dead⟩ :=
    timed_maximum_probe_hop distinct run live hopCap maximal launched (n - 1) proper (by omega)
  have dest : topology.target (HS.directedOffset top dir (n - 1), dir) = top := by
    change HS.route (HS.directedOffset top dir (n - 1)) dir = top
    rw [HS.directedOffset_forward _ _ _ proper, show n - 1 + 1 = n by omega]
    cases dir <;> simp [HS.directedOffset]
  have update := receive_node (run.2 _ _ _ received)
  rw [dest] at update
  refine ⟨k + 1, by omega, ?_, ?_⟩
  · rw [Path.poststate received, update]
    simp [incoming, never_stopped run live top k, HS.receive]
  · simpa [show n - 1 + 1 = n by omega] using dead

/-- Timed reply return traversal: `h + 1` return hops take at most `(h + 1) * Δ`. -/
theorem timed_reply_returns
    (distinct : Function.Injective uid) (run : r.IsExecution (network uid))
    (live : NoStops r) {Δ : ℝ≥0} (hopCap : PendingHopCap r time Δ)
    {origin : Fin n} {phase : Nat} {dir : HS.Side}
    (h : Nat) (proper : h + 1 < n) {a : Nat}
    (waiting : Packet.reply (uid origin) phase dir ∈
      (node (r.stateAt a) (HS.directedOffset origin dir (h + 1))).pending dir.reverse) :
    ∃ k ≥ a, ∃ t,
      r.events.get? k = some
        (.receive (HS.directedOffset origin dir 1, dir.reverse) (.reply (uid origin) phase dir), t) ∧
      time (k + 1) ≤ time a + ((h + 1 : Nat) : ℝ≥0) * Δ := by
  induction h generalizing a with
  | zero =>
    obtain ⟨k, ak, t, recv, dead⟩ := hopCap (HS.directedOffset origin dir 1, dir.reverse) a _ waiting
    exact ⟨k, ak, t, recv, by simpa using dead⟩
  | succ h ih =>
    obtain ⟨k, ak, t, received, deadK⟩ :=
      hopCap (HS.directedOffset origin dir (h + 1 + 1), dir.reverse) a _ waiting
    have dest : topology.target (HS.directedOffset origin dir (h + 1 + 1), dir.reverse) =
        HS.directedOffset origin dir (h + 1) :=
      HS.directedOffset_backward _ _ _ (by omega)
    have active := never_stopped run live (HS.directedOffset origin dir (h + 1)) k
    have notOwn : uid origin ≠ uid (HS.directedOffset origin dir (h + 1)) :=
      fun eq => HS.directedOffset_ne origin dir (h + 1) (by omega) (by omega) (distinct eq.symm)
    have update := receive_node (run.2 _ _ _ received)
    rw [dest] at update
    have next : Packet.reply (uid origin) phase dir ∈
        (node (r.stateAt (k + 1)) (HS.directedOffset origin dir (h + 1))).pending dir.reverse := by
      rw [Path.poststate received, update]
      simp [incoming, active, HS.receive, notOwn, appendOut]
    obtain ⟨j, kj, u, delivered, deadJ⟩ := ih (by omega) next
    refine ⟨j, by omega, u, delivered, ?_⟩
    calc time (j + 1)
        ≤ time (k + 1) + ((h + 1 : Nat) : ℝ≥0) * Δ := deadJ
      _ ≤ (time a + Δ) + ((h + 1 : Nat) : ℝ≥0) * Δ := add_le_add_left deadK _
      _ = time a + (((h + 1) + 1 : Nat) : ℝ≥0) * Δ := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring

/-- Timed short-phase round-trip for `top`: outbound + turnaround + return
takes at most `2 ^ (phase + 1) * Δ`. -/
theorem timed_maximum_short_probe_replies
    (distinct : Function.Injective uid) (run : r.IsExecution (network uid))
    (live : NoStops r) {Δ : ℝ≥0} (hopCap : PendingHopCap r time Δ)
    {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side} (short : 2^phase < n)
    (launched : Packet.out (uid top) phase dir (2^phase - 1) ∈ (node (r.stateAt a) top).pending dir) :
    ∃ k ≥ a, ∃ t,
      r.events.get? k = some
        (.receive (HS.directedOffset top dir 1, dir.reverse) (.reply (uid top) phase dir), t) ∧
      time (k + 1) ≤ time a + ((2^(phase + 1) : Nat) : ℝ≥0) * Δ := by
  have pos := Nat.two_pow_pos phase
  obtain ⟨k, ak, t, received, deadOut⟩ :=
    timed_maximum_probe_hop distinct run live hopCap maximal launched (2^phase - 1) (by omega) (by omega)
  have dest : topology.target (HS.directedOffset top dir (2^phase - 1), dir) =
      HS.directedOffset top dir (2^phase) := by
    change HS.route (HS.directedOffset top dir (2^phase - 1)) dir = _
    rw [HS.directedOffset_forward _ _ _ (by omega), show 2^phase - 1 + 1 = 2^phase by omega]
  have active := never_stopped run live (HS.directedOffset top dir (2^phase)) k
  have notOwn : uid top ≠ uid (HS.directedOffset top dir (2^phase)) :=
    fun eq => HS.directedOffset_ne top dir _ pos short (distinct eq.symm)
  have larger : ¬ uid top < uid (HS.directedOffset top dir (2^phase)) :=
    Nat.not_lt_of_ge (maximal _)
  have update := receive_node (run.2 _ _ _ received)
  rw [dest] at update
  have pending : Packet.reply (uid top) phase dir ∈
      (node (r.stateAt (k + 1)) (HS.directedOffset top dir (2^phase))).pending dir.reverse := by
    rw [Path.poststate received, update]
    simp [incoming, active, HS.receive, notOwn, larger, appendOut]
  have waiting : Packet.reply (uid top) phase dir ∈
      (node (r.stateAt (k + 1)) (HS.directedOffset top dir (2^phase - 1 + 1))).pending dir.reverse := by
    rw [show 2^phase - 1 + 1 = 2^phase by omega]
    exact pending
  obtain ⟨j, kj, u, returned, deadBack⟩ :=
    timed_reply_returns distinct run live hopCap (2^phase - 1) (by omega) waiting
  refine ⟨j, by omega, u, returned, ?_⟩
  have hpow : (2^phase - 1 + 1) + (2^phase - 1 + 1) = 2^(phase + 1) := by
    rw [pow_succ]; omega
  calc time (j + 1)
      ≤ time (k + 1) + ((2^phase - 1 + 1 : Nat) : ℝ≥0) * Δ := deadBack
    _ ≤ (time a + ((2^phase - 1 + 1 : Nat) : ℝ≥0) * Δ) + ((2^phase - 1 + 1 : Nat) : ℝ≥0) * Δ :=
        add_le_add_left deadOut _
    _ = time a + ((2^(phase + 1) : Nat) : ℝ≥0) * Δ := by
        rw [add_assoc, ← add_mul, ← Nat.cast_add, hpow]

private theorem successor_launch_before (run : r.IsExecution (network uid))
    {i : Fin n} {phase a b : Nat}
    (current : (node (r.stateAt a) i).search.phase = phase) (later : a ≤ b)
    (past : phase < (node (r.stateAt b) i).search.phase) :
    ∃ k ≤ b, launchedAt (uid := uid) r i (phase + 1) k := by
  induction later with
  | refl => omega
  | @step j order ind =>
    by_cases already : phase < (node (r.stateAt j) i).search.phase
    · obtain ⟨k, kj, lk⟩ := ind already
      exact ⟨k, kj.trans (Nat.le_succ j), lk⟩
    have same : (node (r.stateAt j) i).search.phase = phase := by
      have mono := phase_mono run i order
      omega
    cases hit : r.events.get? j with
    | none => simp [Path.stateAt, hit, same] at past
    | some pair =>
      obtain ⟨label, t⟩ := pair
      rw [Path.poststate hit] at past
      rcases phase_step (run.2 _ _ _ hit) i with ⟨unchanged, _, _, _⟩ | ⟨_, _, next, new⟩
      · omega
      · have phaseNext := next.trans (congrArg (· + 1) same)
        refine ⟨j + 1, le_rfl, ?_⟩
        unfold launchedAt
        rw [Path.poststate hit]
        exact ⟨phaseNext, phaseNext ▸ new⟩

private def sideAck (s : Local) : HS.Side → Bool
  | .left => s.search.leftAck
  | .right => s.search.rightAck

private theorem ack_stays_or_advances_local (run : r.IsExecution (network uid))
    {i : Fin n} {d : HS.Side} {a b : Nat} (order : a ≤ b)
    {phase : Nat} (same : (node (r.stateAt a) i).search.phase = phase)
    (marked : sideAck (node (r.stateAt a) i) d = true) :
    phase < (node (r.stateAt b) i).search.phase ∨
      sideAck (node (r.stateAt b) i) d = true := by
  induction order with
  | refl => exact Or.inr marked
  | @step j ord ih =>
    rcases ih with advanced | still
    · exact Or.inl (lt_of_lt_of_le advanced (phase_mono run i (Nat.le_succ j)))
    · cases hit : r.events.get? j with
      | none =>
        have stEq : r.stateAt (j + 1) = r.stateAt j := by simp [Path.stateAt, hit]
        exact Or.inr (stEq ▸ still)
      | some pair =>
        obtain ⟨act, t⟩ := pair
        have stEq : r.stateAt (j + 1) = t := by simp [Path.stateAt, hit]
        rw [stEq]
        rcases phase_step (run.2 j act t hit) i with ⟨_, keepL, keepR, _⟩ | ⟨_, _, next, _⟩
        · right
          cases d with
          | left => exact keepL still
          | right => exact keepR still
        · left
          have mono := phase_mono run i ord
          omega

private theorem return_ack_local (run : r.IsExecution (network uid)) (live : NoStops r)
    {i : Fin n} {phase k : Nat} {d : HS.Side} {t : Config n}
    (same : (node (r.stateAt k) i).search.phase = phase)
    (hit : r.events.get? k = some (.receive (HS.directedOffset i d 1, d.reverse) (.reply (uid i) phase d), t)) :
    (node (r.stateAt (k + 1)) i).search.phase = phase ∧
      sideAck (node (r.stateAt (k + 1)) i) d = true := by
  have dest : topology.target (HS.directedOffset i d 1, d.reverse) = i := by
    change HS.route (HS.directedOffset i d 1) d.reverse = i
    have h0 := HS.directedOffset_backward i d 0 (by have := NeZero.ne n; omega)
    simpa [HS.directedOffset_zero] using h0
  have update := receive_node (run.2 _ _ _ hit)
  rw [dest] at update
  have active := never_stopped run live i k
  rw [Path.poststate hit, update]
  cases d <;> simp [sideAck, incoming, active, HS.receive, same]

/-- Timed short-phase progress for `top`: a launched short phase `phase`
(`2^phase < n`) reaches either election or `launchedAt r top (phase + 1)`
within `2^(phase + 1) * Δ + ell` time units. -/
theorem timed_short_phase_progress
    (distinct : Function.Injective uid) (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    (live : NoStops r) {Δ : ℝ≥0} (hopCap : PendingHopCap r time Δ)
    {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {ell : Duration} (advCap : bound (hsAdvanceTask uid top) = some ell)
    {phase a : Nat} (short : 2^phase < n)
    (launched : launchedAt (uid := uid) r top phase a) :
    ∃ k, time k ≤ time a + ((2^(phase + 1) : Nat) : ℝ≥0) * Δ + ell.val ∧
      ((node (r.stateAt k) top).search.elected = true ∨
        launchedAt (uid := uid) r top (phase + 1) k) := by
  obtain ⟨j, aj, _, leftHit, deadL⟩ :=
    timed_maximum_short_probe_replies distinct run live hopCap maximal short (launched.2 .left)
  obtain ⟨m, am, _, rightHit, deadR⟩ :=
    timed_maximum_short_probe_replies distinct run live hopCap maximal short (launched.2 .right)
  let b := max (j + 1) (m + 1)
  have ab : a ≤ b := le_trans (by omega : a ≤ j + 1) (Nat.le_max_left ..)
  have timeB : time b ≤ time a + ((2^(phase + 1) : Nat) : ℝ≥0) * Δ := by
    dsimp only [b]
    rcases le_total (j + 1) (m + 1) with hjm | hmj
    · rw [max_eq_right hjm]; exact deadR
    · rw [max_eq_left hmj]; exact deadL
  by_cases advanced : phase < (node (r.stateAt b) top).search.phase
  · obtain ⟨k, kb, lk⟩ := successor_launch_before run launched.1 ab advanced
    refine ⟨k, le_trans (clock.mono kb) (le_trans timeB (le_add_of_nonneg_right zero_le)), Or.inr lk⟩
  · by_cases elec : (node (r.stateAt b) top).search.elected = true
    · exact ⟨b, le_trans timeB (le_add_of_nonneg_right zero_le), Or.inl elec⟩
    · have jb : j + 1 ≤ b := Nat.le_max_left ..
      have mb : m + 1 ≤ b := Nat.le_max_right ..
      have sameJ : (node (r.stateAt j) top).search.phase = phase := by
        have h1 := phase_mono run top aj
        have h2 := phase_mono run top (le_trans (Nat.le_succ j) jb)
        have hL := launched.1
        omega
      have sameM : (node (r.stateAt m) top).search.phase = phase := by
        have h1 := phase_mono run top am
        have h2 := phase_mono run top (le_trans (Nat.le_succ m) mb)
        have hL := launched.1
        omega
      have ackL := return_ack_local run live sameJ leftHit
      have ackR := return_ack_local run live sameM rightHit
      have stayL := ack_stays_or_advances_local run jb ackL.1 ackL.2
      have stayR := ack_stays_or_advances_local run mb ackR.1 ackR.2
      have isReady : ready (node (r.stateAt b) top) :=
        ⟨stayL.resolve_left advanced, stayR.resolve_left advanced, Bool.eq_false_iff.mpr elec⟩
      obtain ⟨c, bc, deadAdv, stepAdv | elecAdv⟩ :=
        hs_advance_or_elected_deadline run clock advCap (fun h _ => never_stopped run live top h) isReady
      · obtain ⟨t, ev⟩ := stepAdv
        have timeC : time (c + 1) ≤ time a + ((2^(phase + 1) : Nat) : ℝ≥0) * Δ + ell.val :=
          le_trans deadAdv (add_le_add_left timeB _)
        by_cases advNow : phase < (node (r.stateAt (c + 1)) top).search.phase
        · obtain ⟨k, kc, lk⟩ := successor_launch_before run launched.1 (ab.trans (bc.trans (Nat.le_succ c))) advNow
          exact ⟨k, le_trans (clock.mono kc) timeC, Or.inr lk⟩
        · -- Internal advance at `c` strictly increments phase, contradicting `¬ advNow`.
          exfalso
          have sameC : (node (r.stateAt c) top).search.phase = phase := by
            have h1 := phase_mono run top (ab.trans bc)
            have h2 := phase_mono run top (show c ≤ c + 1 from Nat.le_succ c)
            have hL := launched.1
            omega
          rcases phase_step (run.2 c _ t ev) top with ⟨unchanged, _, _, _⟩ | ⟨_, _, next, _⟩
          · obtain ⟨⟨lA, rA, unE⟩, upd⟩ := (advance_node (run.2 c _ t ev)).2
            simp [upd, nextPhase, HS.finish, lA, rA, unE] at unchanged
          · rw [Path.poststate ev] at advNow
            omega
      · exact ⟨c + 1, le_trans deadAdv (add_le_add_left timeB _), Or.inl elecAdv⟩

private theorem initial_launch_local (run : r.IsExecution (network uid)) (i : Fin n) :
    launchedAt (uid := uid) r i 0 0 := by
  unfold launchedAt
  change (node r.start i).search.phase = 0 ∧
    ∀ d, Packet.out (uid i) 0 d (2^0 - 1) ∈ (node r.start i).pending d
  rw [initial_node run.1]
  refine ⟨rfl, fun d => ?_⟩
  cases d <;> simp [initial, appendOut, HS.probes]

private theorem reported_has_announcement_local (run : r.IsExecution (network uid))
    {i : Fin n} {k : Nat} (rep : (node (r.stateAt k) i).reported = true) :
    ∃ j < k, AnnounceAt r i j := by
  induction k with
  | zero =>
    change (node r.start i).reported = true at rep
    rw [initial_node run.1] at rep
    simp [initial] at rep
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have stEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hit]
      obtain ⟨j, jk, ann⟩ := ih (stEq ▸ rep)
      exact ⟨j, Nat.lt_succ_of_lt jk, ann⟩
    | some pair =>
      obtain ⟨a, t⟩ := pair
      rw [Path.poststate hit] at rep
      by_cases already : (node (r.stateAt k) i).reported = true
      · obtain ⟨j, jk, ann⟩ := ih already
        exact ⟨j, Nat.lt_succ_of_lt jk, ann⟩
      · have step := run.2 k a t hit
        cases a with
        | invoke _ x => exact x.elim
        | respond l u =>
          cases u
          by_cases li : l = i
          · subst li; exact ⟨k, Nat.lt_succ_self k, t, hit⟩
          · have unchanged : (node t i).reported = (node (r.stateAt k) i).reported := by
              have mi := step.2 (.inl i)
              have npart : (process uid i).role (.respond l ()) = .absent := by
                simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, li]
              have heq : t (.inl i) = r.stateAt k (.inl i) := by
                simpa [Participates, PointToPoint.family, endpoints, npart] using mi
              exact congrArg Local.reported heq
            exact (already (unchanged ▸ rep)).elim
        | send _ _ =>
          exfalso
          have mi := step.2 (.inl i)
          unfold Participates at mi
          split at mi
          · exact already ((congrArg Local.reported mi).symm.trans rep)
          · obtain ⟨_, _, _, _, ht⟩ := mi
            exact already ((congrArg Local.reported ht).symm.trans rep)
        | receive _ msg =>
          exfalso
          have mi := step.2 (.inl i)
          unfold Participates at mi
          split at mi
          · exact already ((congrArg Local.reported mi).symm.trans rep)
          · obtain ⟨_, ht⟩ := mi
            have keepRep : ∀ s0 : Local, (incoming (uid i) s0 msg).reported = s0.reported := by
              intro s0; unfold incoming; split <;> rfl
            have : (node t i).reported = (node (r.stateAt k) i).reported := by
              change (t (.inl i)).reported = _; rw [ht]; exact keepRep _
            exact already (this.symm.trans rep)
        | internal _ u =>
          cases u
          exfalso
          have mi := step.2 (.inl i)
          unfold Participates at mi
          split at mi
          · exact already ((congrArg Local.reported mi).symm.trans rep)
          · obtain ⟨_, _, _, ht⟩ := mi
            have : (node t i).reported = (node (r.stateAt k) i).reported := by
              change (t (.inl i)).reported = _; rw [ht]; rfl
            exact already (this.symm.trans rep)
        | stop _ =>
          exfalso
          have mi := step.2 (.inl i)
          unfold Participates at mi
          split at mi
          · exact already ((congrArg Local.reported mi).symm.trans rep)
          · obtain ⟨_, ht⟩ := mi
            exact already ((congrArg Local.reported ht).symm.trans rep)

/-- §15.1.2 End-to-end `O(n * (ℓ + d))` elapsed-time bound for asynchronous
Hirschberg–Sinclair leader election: under per-hop latency cap `Δ` (e.g.
`Q * ell + d` from `pendingHopCap_of_wireCap`) and local task deadlines `ell`
on `advancePhase` and `announce`, the maximum-UID node `top` announces its
election by `time 0 + (5 * n) * Δ + (Nat.clog 2 n + 1) * ell`. -/
theorem hs_maximum_announces_within_linear_time
    (distinct : Function.Injective uid) (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    (live : NoStops r) {Δ : ℝ≥0} (hopCap : PendingHopCap r time Δ)
    {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {ell : Duration}
    (advCap : bound (hsAdvanceTask uid top) = some ell)
    (annCap : bound (hsAnnounceTask uid top) = some ell) :
    ∃ j, AnnounceAt r top j ∧
      time (j + 1) ≤ time 0 + (5 * n : ℝ≥0) * Δ + ((Nat.clog 2 n + 1 : Nat) : ℝ≥0) * ell.val := by
  have reachPhase : ∀ p ≤ Nat.clog 2 n, ∃ k,
      time k ≤ time 0 + (((Finset.range p).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
        (p : ℝ≥0) * ell.val ∧
      ((node (r.stateAt k) top).search.elected = true ∨ launchedAt (uid := uid) r top p k) := by
    intro p
    induction p with
    | zero =>
      intro _
      exact ⟨0, by simp, Or.inr (initial_launch_local run top)⟩
    | succ p ih =>
      intro hle
      obtain ⟨k, deadK, elecK | launchK⟩ := ih (Nat.le_of_succ_le hle)
      · refine ⟨k, ?_, Or.inl elecK⟩
        have hsum : (Finset.range p).sum (fun i => 2^(i + 1)) ≤
            (Finset.range (p + 1)).sum (fun i => 2^(i + 1)) := by
          rw [Finset.sum_range_succ]; exact Nat.le_add_right ..
        calc time k
            ≤ time 0 + (((Finset.range p).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ + (p : ℝ≥0) * ell.val := deadK
          _ ≤ time 0 + (((Finset.range (p + 1)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ + ((p + 1 : Nat) : ℝ≥0) * ell.val := by
              gcongr
              exact Nat.le_succ p
      · have short : 2^p < n := by
          by_contra hge
          have hclog : Nat.clog 2 n ≤ p := Nat.clog_le_of_le_pow (Nat.le_of_not_gt hge)
          omega
        obtain ⟨k', deadNext, res⟩ :=
          timed_short_phase_progress distinct run clock live hopCap maximal advCap short launchK
        refine ⟨k', ?_, res⟩
        calc time k'
            ≤ time k + ((2^(p + 1) : Nat) : ℝ≥0) * Δ + ell.val := deadNext
          _ ≤ (time 0 + (((Finset.range p).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ + (p : ℝ≥0) * ell.val) +
                ((2^(p + 1) : Nat) : ℝ≥0) * Δ + ell.val := by gcongr
          _ = time 0 + (((Finset.range (p + 1)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
                ((p + 1 : Nat) : ℝ≥0) * ell.val := by
              rw [Finset.sum_range_succ, Nat.cast_add, add_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              ring
  obtain ⟨k, deadK, elecOrLaunch⟩ := reachPhase (Nat.clog 2 n) le_rfl
  have electedBy : ∃ m, (node (r.stateAt m) top).search.elected = true ∧
      time m ≤ time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
    have hopBound := hs_top_per_side_hops_le_five_n n
    rcases elecOrLaunch with elecK | launchK
    · refine ⟨k, elecK, ?_⟩
      have hle : (Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) ≤ 5 * n :=
        le_trans (Nat.le_add_right _ n) hopBound
      calc time k
          ≤ time 0 + (((Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
              (Nat.clog 2 n : ℝ≥0) * ell.val := deadK
        _ ≤ time 0 + ((5 * n : Nat) : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            gcongr
        _ = time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            simp [Nat.cast_mul]
    · have long : n ≤ 2^(Nat.clog 2 n) := Nat.le_pow_clog (by decide : 1 < 2) n
      obtain ⟨m, _, elecM, deadM⟩ :=
        timed_maximum_long_probe_elects distinct run live hopCap maximal long (launchK.2 .left)
      refine ⟨m, elecM, ?_⟩
      calc time m
          ≤ time k + (n : ℝ≥0) * Δ := deadM
        _ ≤ (time 0 + (((Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
              (Nat.clog 2 n : ℝ≥0) * ell.val) + (n : ℝ≥0) * Δ := add_le_add_left deadK _
        _ = time 0 + (((Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) + n : Nat) : ℝ≥0) * Δ +
              (Nat.clog 2 n : ℝ≥0) * ell.val := by
            rw [Nat.cast_add, add_mul]; ring
        _ ≤ time 0 + ((5 * n : Nat) : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            gcongr
        _ = time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            simp [Nat.cast_mul]
  obtain ⟨m, elecM, deadM⟩ := electedBy
  by_cases rep : (node (r.stateAt m) top).reported = true
  · obtain ⟨j, jm, annJ⟩ := reported_has_announcement_local run rep
    refine ⟨j, annJ, ?_⟩
    calc time (j + 1)
        ≤ time m := clock.mono jm
      _ ≤ time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := deadM
      _ ≤ time 0 + (5 * n : ℝ≥0) * Δ + ((Nat.clog 2 n + 1 : Nat) : ℝ≥0) * ell.val := by
          gcongr
          omega
  · have unrep : (node (r.stateAt m) top).reported = false := Bool.eq_false_iff.mpr rep
    obtain ⟨j, _, t, hit, deadAnn⟩ :=
      hs_announce_deadline run clock annCap (fun h _ => never_stopped run live top h) elecM unrep
    refine ⟨j, ⟨t, hit⟩, ?_⟩
    calc time (j + 1)
        ≤ time m + ell.val := deadAnn
      _ ≤ (time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val) + ell.val :=
          add_le_add_left deadM _
      _ = time 0 + (5 * n : ℝ≥0) * Δ + ((Nat.clog 2 n + 1 : Nat) : ℝ≥0) * ell.val := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]


end FullTime

end DistributedAlgorithms.AsyncHS


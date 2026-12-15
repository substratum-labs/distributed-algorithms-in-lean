import DistributedAlgorithms.HSElection
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-! Actual message bound for synchronous Hirschberg–Sinclair execution.

Counts the full `flight` list length at every round boundary (including `start`),
charging all single-hop transmissions to an unspent-hop potential funded only by
initial phase-0 probes and actual phase-advance launches. -/
namespace DistributedAlgorithms.HS

open scoped BigOperators

/-! ### Ring geometry and exact reply distance -/

private theorem directedOffset_lap {n : Nat} [NeZero n] (m : Fin n) (side : Side) :
    directedOffset m side n = m := by
  cases side <;> simp [directedOffset]

private theorem directedOffset_one {n : Nat} [NeZero n] (m : Fin n) (side : Side) :
    route m side = directedOffset m side 1 := by
  have h := directedOffset_forward m side 0 (Nat.pos_of_ne_zero (NeZero.ne n))
  simpa [directedOffset_zero] using h

private theorem advance_injective_in_lap {n : Nat} [NeZero n] (i : Fin n) {d e : Nat}
    (hd : d < n) (he : e < n) (same : Ring.advance i d = Ring.advance i e) : d = e := by
  have noLt {a b : Nat} (hlt : a < b) (hb : b < n)
      (eq : Ring.advance i a = Ring.advance i b) : False := by
    apply Ring.before_lap_ne (Ring.advance i a) (k := b - a) (by omega) (by omega)
    rw [Ring.advance_add, show a + (b - a) = b by omega, ← eq]
  rcases Nat.lt_trichotomy d e with hlt | rfl | hgt
  · exact (noLt hlt he same).elim
  · rfl
  · exact (noLt hgt hd same.symm).elim

private theorem directedOffset_injective_in_lap {n : Nat} [NeZero n] (i : Fin n) (side : Side)
    {d e : Nat} (hd : d < n) (he : e < n)
    (same : directedOffset i side d = directedOffset i side e) : d = e := by
  cases side with
  | right => exact advance_injective_in_lap i hd he same
  | left =>
    by_cases h0 : d = 0
    · subst d
      rw [directedOffset_zero] at same
      by_cases e0 : e = 0
      · exact e0.symm
      · exact (directedOffset_ne i .left e (by omega) he same.symm).elim
    · by_cases e0 : e = 0
      · subst e
        rw [directedOffset_zero] at same
        exact (directedOffset_ne i .left d (by omega) hd same).elim
      · have eq : n - d = n - e :=
          advance_injective_in_lap i (by omega) (by omega) same
        omega

/-- Exact distance along `side` from the origin of `id` to `atNode` within one lap. -/
noncomputable def replyDistance {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (id : Nat) (atNode : Fin n) (side : Side) : Nat := by
  classical
  exact if h : ∃ d, d < n ∧ ∃ origin, ids origin = id ∧ directedOffset origin side d = atNode
    then Nat.find h else 0

theorem replyDistance_eq {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) {id d : Nat} {origin atNode : Fin n}
    {side : Side} (hd : d < n) (owner : ids origin = id)
    (pos : directedOffset origin side d = atNode) :
    replyDistance ids id atNode side = d := by
  classical
  have hex : ∃ t, t < n ∧ ∃ i, ids i = id ∧ directedOffset i side t = atNode :=
    ⟨d, hd, origin, owner, pos⟩
  unfold replyDistance
  rw [dite_eq_left hex]
  obtain ⟨hbound, i, hid, harr⟩ := Nat.find_spec hex
  have hi : i = origin := inj (hid.trans owner.symm)
  rw [hi] at harr
  exact directedOffset_injective_in_lap origin side hbound hd (harr.trans pos.symm)

/-! ### Flight and qualification invariants -/

/-- Node `origin` beats every node at offsets `1 .. radius` along `side`, and `radius < n`. -/
def Dominates {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (origin : Fin n) (side : Side) (radius : Nat) : Prop :=
  radius < n ∧ ∀ j, 0 < j → j ≤ radius → ids (directedOffset origin side j) < ids origin

/-- Provenance invariant for each packet currently in flight.
Outbound probes track elapsed distance `d` (`1 ≤ d ≤ n`, `d + remaining = 2 ^ k`)
and certify strictly smaller IDs at all preceding offsets `1 .. d - 1`.
Replies track exact remaining distance `d < 2 ^ k` and certify full-radius dominance. -/
def FlightPacketInv {n : Nat} [NeZero n] (ids : Fin n → Nat) (tr : Transit n) : Prop :=
  match tr.packet with
  | .out id k side remaining =>
      ∃ origin : Fin n, ∃ d : Nat,
        ids origin = id ∧
        0 < d ∧ d ≤ n ∧
        d + remaining = 2 ^ k ∧
        tr.destination = directedOffset origin side d ∧
        ∀ j, 0 < j → j < d → ids (directedOffset origin side j) < ids origin
  | .reply id k side =>
      ∃ origin : Fin n, ∃ d : Nat,
        ids origin = id ∧
        d < 2 ^ k ∧
        tr.destination = directedOffset origin side d ∧
        Dominates ids origin side (2 ^ k)

/-- Local qualification invariant: current-phase acks and all prior completed phases
certify dominance at their respective radii. -/
def Qualified {n : Nat} [NeZero n] (ids : Fin n → Nat) (i : Fin n) (s : Local) : Prop :=
  (s.leftAck = true → Dominates ids i .left (2 ^ s.phase)) ∧
  (s.rightAck = true → Dominates ids i .right (2 ^ s.phase)) ∧
  ∀ k, k < s.phase → Dominates ids i .left (2 ^ k) ∧ Dominates ids i .right (2 ^ k)

/-- Combined configuration invariant for `execute ids`. -/
def ExecInv {n : Nat} [NeZero n] (ids : Fin n → Nat) (c : Config n) : Prop :=
  (∀ tr ∈ c.flight, FlightPacketInv ids tr) ∧
  (∀ i : Fin n, Qualified ids i (c.nodes i))

private theorem mem_of_mem_inbox {n : Nat} {flight : List (Transit n)} {i : Fin n} {p : Packet}
    (h : p ∈ inbox flight i) : Transit.mk i p ∈ flight := by
  simp only [inbox, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨⟨dest, pkt⟩, ⟨hmem, rfl⟩, rfl⟩ := h
  exact hmem

private theorem mem_send_iff {n : Nat} [NeZero n] {i : Fin n} {out : Outbox} {tr : Transit n}
    (h : tr ∈ send i out) : ∃ port p, (port, p) ∈ out ∧ tr = ⟨route i port, p⟩ := by
  simp only [send, List.mem_map] at h
  obtain ⟨⟨port, p⟩, hmem, rfl⟩ := h
  exact ⟨port, p, hmem, rfl⟩

private theorem receive_phase (own : Nat) (s : Local) (p : Packet) :
    (receive own s p).1.phase = s.phase := by
  cases p with
  | out => simp only [receive]; repeat' (first | rfl | split)
  | reply _ _ side => cases side <;> simp only [receive] <;> repeat' (first | rfl | split)

private theorem receiveAll_phase (own : Nat) (s : Local) (ps : List Packet) :
    (receiveAll own s ps).1.phase = s.phase := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact (ih _).trans (receive_phase own s p)

private theorem flightPacketInv_probe {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (origin : Fin n) (k : Nat) (port : Side) (p : Packet)
    (hmem : (port, p) ∈ probes (ids origin) k) :
    FlightPacketInv ids ⟨route origin port, p⟩ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  simp only [probes, List.mem_cons, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hnil
  · exact ⟨origin, 1, rfl, by omega, by omega, by omega, directedOffset_one origin .left,
      fun j hj1 hj2 => by omega⟩
  · exact ⟨origin, 1, rfl, by omega, by omega, by omega, directedOffset_one origin .right,
      fun j hj1 hj2 => by omega⟩
  · simp at hnil

private theorem receive_flightPacketInv {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (i : Fin n) (s : Local) (p q : Packet) (port : Side)
    (hp : FlightPacketInv ids ⟨i, p⟩)
    (hq : (port, q) ∈ (receive (ids i) s p).2) :
    FlightPacketInv ids ⟨route i port, q⟩ := by
  cases p with
  | out id k side remaining =>
    obtain ⟨origin, d, hown, hdpos, hdle, hsum, hpos, hdom⟩ := hp
    change i = _ at hpos
    simp only [receive] at hq
    split at hq
    · simp at hq
    · rename_i hne
      split at hq
      · simp at hq
      · rename_i hnotlt
        split at hq
        · rename_i hrem
          simp only [List.mem_singleton, Prod.mk.injEq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          have hdlt : d < n := by
            by_cases hdn : d = n
            · exfalso
              apply hne
              rw [← hown, hpos, hdn, directedOffset_lap]
            · omega
          have hlt : ids i < ids origin := by omega
          have hpow : d = 2 ^ k := by omega
          refine ⟨origin, d - 1, hown, by omega, ?_, ?_⟩
          · rw [hpos]
            have hb := directedOffset_backward origin side (d - 1) (by omega)
            simpa [show d - 1 + 1 = d by omega] using hb
          · refine ⟨by omega, fun j hj1 hj2 => ?_⟩
            by_cases hjd : j = d
            · rw [hjd, ← hpos]; exact hlt
            · exact hdom j hj1 (by omega)
        · rename_i hrem
          simp only [List.mem_singleton, Prod.mk.injEq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          have hdlt : d < n := by
            by_cases hdn : d = n
            · exfalso
              apply hne
              rw [← hown, hpos, hdn, directedOffset_lap]
            · omega
          have hlt : ids i < ids origin := by omega
          refine ⟨origin, d + 1, hown, by omega, by omega, by omega, ?_, ?_⟩
          · rw [hpos, directedOffset_forward origin _ d hdlt]
          · intro j hj1 hj2
            by_cases hjd : j = d
            · rw [hjd, ← hpos]; exact hlt
            · exact hdom j hj1 (by omega)
  | reply id k side =>
    obtain ⟨origin, d, hown, hdlt, hpos, hdom⟩ := hp
    change i = _ at hpos
    simp only [receive] at hq
    split at hq
    · split at hq
      · cases side <;> simp at hq
      · simp at hq
    · rename_i hne
      simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have hdpos : 0 < d := by
        by_cases hd0 : d = 0
        · exfalso
          apply hne
          rw [← hown, hpos, hd0, directedOffset_zero]
        · omega
      have hdn : d < n := by have := hdom.1; omega
      refine ⟨origin, d - 1, hown, by omega, ?_, hdom⟩
      rw [hpos]
      have hb := directedOffset_backward origin side (d - 1) (by omega)
      simpa [show d - 1 + 1 = d by omega] using hb

private theorem receive_qualified {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) (i : Fin n) (s : Local) (p : Packet)
    (hp : FlightPacketInv ids ⟨i, p⟩) (hq : Qualified ids i s) :
    Qualified ids i (receive (ids i) s p).1 := by
  cases p with
  | out id k side remaining =>
    simp only [receive]
    split
    · exact hq
    · split
      · exact hq
      · split <;> exact hq
  | reply id k side =>
    simp only [receive]
    split
    · rename_i hown
      split
      · rename_i hphase
        obtain ⟨origin, _, hid, _, _, hdom⟩ := hp
        have horig : origin = i := inj (hid.trans hown)
        rw [horig, hphase] at hdom
        cases side with
        | left => exact ⟨fun _ => hdom, hq.2.1, hq.2.2⟩
        | right => exact ⟨hq.1, fun _ => hdom, hq.2.2⟩
      · exact hq
    · exact hq

private theorem receiveAll_inv {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) (i : Fin n) (s : Local) (ps : List Packet)
    (hps : ∀ p ∈ ps, FlightPacketInv ids ⟨i, p⟩) (hq : Qualified ids i s) :
    Qualified ids i (receiveAll (ids i) s ps).1 ∧
    ∀ port q, (port, q) ∈ (receiveAll (ids i) s ps).2 →
      FlightPacketInv ids ⟨route i port, q⟩ := by
  induction ps generalizing s with
  | nil => exact ⟨hq, fun _ _ h => by simp [receiveAll] at h⟩
  | cons p ps ih =>
    have hp : FlightPacketInv ids ⟨i, p⟩ := hps p (by simp)
    have hps' : ∀ q ∈ ps, FlightPacketInv ids ⟨i, q⟩ := fun q hq' => hps q (by simp [hq'])
    have hq1 := receive_qualified inj i s p hp hq
    obtain ⟨hq2, hout2⟩ := ih (receive (ids i) s p).1 hps' hq1
    refine ⟨hq2, fun port q hmem => ?_⟩
    simp only [receiveAll, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact receive_flightPacketInv ids i s p q port hp h1
    · exact hout2 port q h2

private theorem finish_inv {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (i : Fin n) (s : Local) (hq : Qualified ids i s) :
    Qualified ids i (finish (ids i) s).1 ∧
    ∀ port q, (port, q) ∈ (finish (ids i) s).2 →
      FlightPacketInv ids ⟨route i port, q⟩ := by
  simp only [finish]
  split
  · rename_i hgo
    simp only [Bool.and_eq_true] at hgo
    obtain ⟨⟨hL, hR⟩, _⟩ := hgo
    refine ⟨⟨fun h => by simp at h, fun h => by simp at h, ?_⟩, ?_⟩
    · intro k hk
      dsimp only at hk
      by_cases hkeq : k = s.phase
      · subst hkeq
        exact ⟨hq.1 hL, hq.2.1 hR⟩
      · exact hq.2.2 k (by omega)
    · intro port q hmem
      exact flightPacketInv_probe ids i (s.phase + 1) port q hmem
  · exact ⟨hq, fun _ _ h => by simp at h⟩

private theorem execInv_start {n : Nat} [NeZero n] (ids : Fin n → Nat) :
    ExecInv ids (start ids) := by
  refine ⟨?_, ?_⟩
  · intro tr hmem
    simp only [start, List.mem_flatMap, List.mem_finRange, true_and] at hmem
    obtain ⟨i, hi⟩ := hmem
    obtain ⟨port, p, hp, rfl⟩ := mem_send_iff hi
    exact flightPacketInv_probe ids i 0 port p hp
  · intro i
    exact ⟨fun h => by simp [start, initial] at h,
           fun h => by simp [start, initial] at h,
           fun k hk => by simp [start, initial] at hk⟩

private theorem execInv_step {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) {c : Config n} (hc : ExecInv ids c) :
    ExecInv ids (step ids c) := by
  have hnode (i : Fin n) :
      Qualified ids i (localRound (ids i) (c.nodes i) (inbox c.flight i)).1 ∧
      ∀ port q, (port, q) ∈ (localRound (ids i) (c.nodes i) (inbox c.flight i)).2 →
        FlightPacketInv ids ⟨route i port, q⟩ := by
    have hps : ∀ p ∈ inbox c.flight i, FlightPacketInv ids ⟨i, p⟩ :=
      fun p hp => hc.1 ⟨i, p⟩ (mem_of_mem_inbox hp)
    have hq0 : Qualified ids i { c.nodes i with announced := false } := hc.2 i
    obtain ⟨hq1, hout1⟩ := receiveAll_inv inj i { c.nodes i with announced := false }
      (inbox c.flight i) hps hq0
    obtain ⟨hq2, hout2⟩ := finish_inv ids i _ hq1
    refine ⟨hq2, fun port q hmem => ?_⟩
    simp only [localRound, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hout1 port q h1
    · exact hout2 port q h2
  refine ⟨?_, fun i => (hnode i).1⟩
  intro tr hmem
  simp only [step, List.mem_flatMap, List.mem_finRange, true_and] at hmem
  obtain ⟨i, hi⟩ := hmem
  obtain ⟨port, q, hq, rfl⟩ := mem_send_iff hi
  exact (hnode i).2 port q hq

/-- Every reachable configuration of `execute ids` preserves flight provenance and
local dominance qualifications. -/
theorem execInv_execute {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) (t : Nat) :
    ExecInv ids (execute ids t) := by
  induction t with
  | zero => exact execInv_start ids
  | succ t ih => exact execInv_step inj ih

/-! ### Unspent-hop potential and per-step conservation -/

/-- Unspent hops of a packet arriving at `dest`, including `1` for this flight. -/
noncomputable def packetFuel {n : Nat} [NeZero n] (ids : Fin n → Nat) (dest : Fin n) :
    Packet → Nat
  | .out _ k _ remaining => 2 ^ k + remaining + 1
  | .reply id _ side => replyDistance ids id dest side + 1

/-- Unspent hops of a transit element in flight. -/
noncomputable def transitFuel {n : Nat} [NeZero n] (ids : Fin n → Nat) (tr : Transit n) : Nat :=
  packetFuel ids tr.destination tr.packet

/-- Total unspent hops of an outbox emitted by node `i`. -/
noncomputable def outboxFuel {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (i : Fin n) (out : Outbox) : Nat :=
  ((send i out).map (transitFuel ids)).sum

/-- Total unspent hops across all packets currently in `c.flight`. -/
noncomputable def potential {n : Nat} [NeZero n] (ids : Fin n → Nat) (c : Config n) : Nat :=
  (c.flight.map (transitFuel ids)).sum

/-- Total non-initial launch fuel credited to a node that has reached `phase`. -/
def nodeLaunchCredit : Nat → Nat
  | 0 => 0
  | k + 1 => nodeLaunchCredit k + 8 * 2 ^ k

/-- Total non-initial launch fuel credited across all nodes in configuration `c`. -/
def totalLaunchCredit {n : Nat} (c : Config n) : Nat :=
  ∑ i : Fin n, nodeLaunchCredit (c.nodes i).phase

private theorem outboxFuel_nil {n : Nat} [NeZero n] (ids : Fin n → Nat) (i : Fin n) :
    outboxFuel ids i [] = 0 := rfl

private theorem outboxFuel_append {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (i : Fin n) (a b : Outbox) :
    outboxFuel ids i (a ++ b) = outboxFuel ids i a + outboxFuel ids i b := by
  simp [outboxFuel, send, List.map_append, List.sum_append]

private theorem outboxFuel_singleton {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (i : Fin n) (port : Side) (p : Packet) :
    outboxFuel ids i [(port, p)] = packetFuel ids (route i port) p := by
  simp [outboxFuel, send, transitFuel]

private theorem outboxFuel_probes {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (i : Fin n) (k : Nat) :
    outboxFuel ids i (probes (ids i) k) = 4 * 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  simp only [outboxFuel, probes, send, transitFuel, packetFuel,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem receive_fuel_le {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) (i : Fin n) (s : Local) (p : Packet)
    (hp : FlightPacketInv ids ⟨i, p⟩) :
    outboxFuel ids i (receive (ids i) s p).2 + 1 ≤ packetFuel ids i p := by
  cases p with
  | out id k side remaining =>
    obtain ⟨origin, d, hown, hdpos, hdle, hsum, hpos, _⟩ := hp
    change i = _ at hpos
    simp only [receive]
    split
    · simp only [outboxFuel_nil, packetFuel]; omega
    · rename_i hne
      split
      · simp only [outboxFuel_nil, packetFuel]; omega
      · rename_i hnotlt
        split
        · rename_i hrem
          have hdlt : d < n := by
            by_cases hdn : d = n
            · exfalso
              apply hne
              rw [← hown, hpos, hdn, directedOffset_lap]
            · omega
          have hback : directedOffset origin side (d - 1) = route i side.reverse := by
            rw [hpos]
            have hb := directedOffset_backward origin side (d - 1) (by omega)
            simpa [show d - 1 + 1 = d by omega] using hb.symm
          have hdist : replyDistance ids id (route i side.reverse) side = d - 1 :=
            replyDistance_eq inj (by omega) hown hback
          simp only [outboxFuel_singleton, packetFuel, hdist]
          omega
        · rename_i hrem
          simp only [outboxFuel_singleton, packetFuel]
          omega
  | reply id k side =>
    obtain ⟨origin, d, hown, hdlt, hpos, hdom⟩ := hp
    change i = _ at hpos
    simp only [receive]
    split
    · split
      · cases side <;> simp only [outboxFuel_nil, packetFuel] <;> omega
      · simp only [outboxFuel_nil, packetFuel]; omega
    · rename_i hne
      have hdpos : 0 < d := by
        by_cases hd0 : d = 0
        · exfalso
          apply hne
          rw [← hown, hpos, hd0, directedOffset_zero]
        · omega
      have hdn : d < n := by have := hdom.1; omega
      have hdist_cur : replyDistance ids id i side = d :=
        replyDistance_eq inj hdn hown hpos.symm
      have hback : directedOffset origin side (d - 1) = route i side.reverse := by
        rw [hpos]
        have hb := directedOffset_backward origin side (d - 1) (by omega)
        simpa [show d - 1 + 1 = d by omega] using hb.symm
      have hdist_next : replyDistance ids id (route i side.reverse) side = d - 1 :=
        replyDistance_eq inj (by omega) hown hback
      simp only [outboxFuel_singleton, packetFuel, hdist_cur, hdist_next]
      omega

private theorem receiveAll_fuel_le {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) (i : Fin n) (s : Local) (ps : List Packet)
    (hps : ∀ p ∈ ps, FlightPacketInv ids ⟨i, p⟩) :
    outboxFuel ids i (receiveAll (ids i) s ps).2 + ps.length ≤
      (ps.map (packetFuel ids i)).sum := by
  induction ps generalizing s with
  | nil => simp [receiveAll, outboxFuel_nil]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, FlightPacketInv ids ⟨i, q⟩ := fun q hq => hps q (by simp [hq])
    have h1 := receive_fuel_le inj i s p hp
    have h2 := ih (receive (ids i) s p).1 hps'
    simp only [receiveAll, outboxFuel_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem finish_launch_credit {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (i : Fin n) (s : Local) :
    outboxFuel ids i (finish (ids i) s).2 + nodeLaunchCredit s.phase =
      nodeLaunchCredit (finish (ids i) s).1.phase := by
  simp only [finish]
  split
  · dsimp only
    rw [outboxFuel_probes]
    have hpow : 4 * 2 ^ (s.phase + 1) = 8 * 2 ^ s.phase := by
      rw [Nat.pow_succ]
      omega
    rw [hpow, nodeLaunchCredit]
    omega
  · simp [outboxFuel_nil]

/-! ### List/Finset sum helpers -/

private theorem sum_finRange {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n)]
  congr 1
  ext i
  simp

private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_const_one {α : Type} (l : List α) :
    (l.map fun _ => (1 : Nat)).sum = l.length := by
  simp [List.map_const']

private theorem sum_ite_eq_single {α : Type} [Fintype α] [DecidableEq α] (a : α) (v : Nat) :
    (∑ x : α, if a = x then v else 0) = v := by
  rw [← Finset.sum_erase_add _ (fun x => if a = x then v else 0) (Finset.mem_univ a)]
  have hzero : (∑ x ∈ Finset.univ.erase a, if a = x then v else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ a := (Finset.mem_erase.mp hx).1
    simp [Ne.symm hne]
  simp [hzero]

private theorem inbox_cons_map_sum {n : Nat} (tr : Transit n) (rest : List (Transit n))
    (i : Fin n) (w : Fin n → Packet → Nat) :
    ((inbox (tr :: rest) i).map (w i)).sum =
      (if tr.destination = i then w tr.destination tr.packet else 0) +
        ((inbox rest i).map (w i)).sum := by
  cases hbeq : (tr.destination == i)
  · have hne : tr.destination ≠ i := by
      intro eq
      rw [eq] at hbeq
      simp at hbeq
    simp [inbox, hbeq, hne]
  · have heq : tr.destination = i := beq_iff_eq.mp hbeq
    subst heq
    simp [inbox]

private theorem sum_inbox_weight {n : Nat} (flight : List (Transit n))
    (w : Fin n → Packet → Nat) :
    ∑ i : Fin n, ((inbox flight i).map (w i)).sum =
      (flight.map fun tr => w tr.destination tr.packet).sum := by
  induction flight with
  | nil => simp [inbox]
  | cons tr rest ih =>
    simp_rw [inbox_cons_map_sum]
    rw [Finset.sum_add_distrib, sum_ite_eq_single, ih]
    simp

/-! ### Prefix message accounting -/

private theorem potential_start {n : Nat} [NeZero n] (ids : Fin n → Nat) :
    potential ids (start ids) = 4 * n := by
  unfold potential start
  rw [sum_map_flatMap, sum_finRange]
  have hnode (i : Fin n) : ((send i (probes (ids i) 0)).map (transitFuel ids)).sum = 4 := by
    simpa [outboxFuel] using outboxFuel_probes ids i 0
  simp [hnode, Nat.mul_comm]

private theorem step_potential_le {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) {c : Config n} (hc : ExecInv ids c) :
    c.flight.length + potential ids (step ids c) + totalLaunchCredit c ≤
      potential ids c + totalLaunchCredit (step ids c) := by
  have hperNode (i : Fin n) :
      (inbox c.flight i).length +
        outboxFuel ids i (localRound (ids i) (c.nodes i) (inbox c.flight i)).2 +
        nodeLaunchCredit (c.nodes i).phase ≤
      ((inbox c.flight i).map (packetFuel ids i)).sum +
        nodeLaunchCredit ((step ids c).nodes i).phase := by
    let s0 : Local := { c.nodes i with announced := false }
    let r := receiveAll (ids i) s0 (inbox c.flight i)
    have hps : ∀ p ∈ inbox c.flight i, FlightPacketInv ids ⟨i, p⟩ :=
      fun p hp => hc.1 ⟨i, p⟩ (mem_of_mem_inbox hp)
    have hrec := receiveAll_fuel_le inj i s0 (inbox c.flight i) hps
    have hphase : r.1.phase = (c.nodes i).phase := receiveAll_phase (ids i) s0 (inbox c.flight i)
    have hfin := finish_launch_credit ids i r.1
    rw [hphase] at hfin
    change (inbox c.flight i).length + outboxFuel ids i (r.2 ++ (finish (ids i) r.1).2) +
        nodeLaunchCredit (c.nodes i).phase ≤
      ((inbox c.flight i).map (packetFuel ids i)).sum +
        nodeLaunchCredit (finish (ids i) r.1).1.phase
    rw [outboxFuel_append]
    change outboxFuel ids i r.2 + (inbox c.flight i).length ≤ _ at hrec
    omega
  have hsum :
      (∑ i : Fin n,
        ((inbox c.flight i).length +
          outboxFuel ids i (localRound (ids i) (c.nodes i) (inbox c.flight i)).2 +
          nodeLaunchCredit (c.nodes i).phase)) ≤
      ∑ i : Fin n,
        (((inbox c.flight i).map (packetFuel ids i)).sum +
          nodeLaunchCredit ((step ids c).nodes i).phase) :=
    Finset.sum_le_sum fun i _ => hperNode i
  simp only [Finset.sum_add_distrib] at hsum
  have hlen : ∑ i : Fin n, (inbox c.flight i).length = c.flight.length := by
    have h := sum_inbox_weight c.flight (fun _ _ => 1)
    simp_rw [sum_map_const_one] at h
    exact h
  have hpot_cur : ∑ i : Fin n, ((inbox c.flight i).map (packetFuel ids i)).sum =
      potential ids c :=
    sum_inbox_weight c.flight (packetFuel ids)
  have hpot_next : ∑ i : Fin n,
      outboxFuel ids i (localRound (ids i) (c.nodes i) (inbox c.flight i)).2 =
      potential ids (step ids c) := by
    simp only [potential, step, outboxFuel]
    rw [sum_map_flatMap, sum_finRange]
  rw [hlen, hpot_next, hpot_cur] at hsum
  exact hsum

/-- Total single-hop transmissions across boundaries `0, 1, ..., T - 1`. -/
def prefixMessages {n : Nat} [NeZero n] (ids : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => prefixMessages ids t + (execute ids t).flight.length

/-- Total single-hop transmissions across boundaries `0, 1, ..., T`,
counting the full `flight` list length at every boundary including `start`. -/
def messageCount {n : Nat} [NeZero n] (ids : Fin n → Nat) : Nat → Nat
  | 0 => (execute ids 0).flight.length
  | t + 1 => messageCount ids t + (execute ids (t + 1)).flight.length

theorem messageCount_eq_prefixMessages_succ {n : Nat} [NeZero n] (ids : Fin n → Nat) (T : Nat) :
    messageCount ids T = prefixMessages ids (T + 1) := by
  induction T with
  | zero => simp [messageCount, prefixMessages]
  | succ T ih => simp [messageCount, prefixMessages, ih]

theorem messageCount_eq_sum {n : Nat} [NeZero n] (ids : Fin n → Nat) (T : Nat) :
    messageCount ids T = ∑ t ∈ Finset.range (T + 1), (execute ids t).flight.length := by
  induction T with
  | zero =>
    rw [Finset.sum_range_succ]
    simp [messageCount]
  | succ T ih =>
    rw [messageCount, ih, ← Finset.sum_range_succ]

/-- Messages sent before boundary `T` plus remaining in-flight fuel are bounded by
the initial phase-0 budget (`4 * n`) plus actual non-initial launch credit. -/
theorem prefixMessages_add_potential_le {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) (T : Nat) :
    prefixMessages ids T + potential ids (execute ids T) ≤
      4 * n + totalLaunchCredit (execute ids T) := by
  induction T with
  | zero =>
    simp [prefixMessages, execute, potential_start]
  | succ T ih =>
    have hstep := step_potential_le inj (execInv_execute inj T)
    simp only [prefixMessages, execute] at ih ⊢
    omega

/-! ### Launcher packing and phase aggregation -/

private theorem cancel_advance {n : Nat} [NeZero n] {i j : Fin n} {a : Nat}
    (ha : a ≤ n) (same : Ring.advance i a = Ring.advance j a) : i = j := by
  have rot := congrArg (fun x => Ring.advance x (n - a)) same
  simpa [Ring.advance_add, show a + (n - a) = n by omega] using rot

/-- The clockwise distance between two qualifying launchers exceeds their previous radius. -/
private theorem dominating_clockwise_gt {n : Nat} [NeZero n] {ids : Fin n → Nat}
    {i j : Fin n} {radius d : Nat}
    (hdi : Dominates ids i .right radius)
    (hdj : Dominates ids j .left radius)
    (hreach : Ring.advance i d = j) (hpos : 0 < d) :
    radius < d := by
  by_cases hle : d ≤ radius
  · have hdn : d < n := by have := hdi.1; omega
    have h1 : ids j < ids i := by
      have hf := hdi.2 d hpos hle
      simpa [directedOffset, hreach] using hf
    have hback : directedOffset j .left d = i := by
      change Ring.advance j (n - d) = i
      rw [← hreach, Ring.advance_add, show d + (n - d) = n by omega, Ring.advance_lap]
    have h2 : ids i < ids j := by
      have hr := hdj.2 d hpos hle
      simpa [hback] using hr
    omega
  · omega

private theorem ordered_arc_injective {n : Nat} [NeZero n] {ids : Fin n → Nat}
    {i j : Fin n} {a b radius : Nat}
    (ha : a ≤ radius) (hba : b ≤ a)
    (first : Dominates ids i .right radius)
    (second : Dominates ids j .left radius)
    (overlap : Ring.advance i a = Ring.advance j b) : i = j ∧ a = b := by
  have proper := first.1
  have hreach : Ring.advance i (a - b) = j := by
    apply cancel_advance (a := b) (by omega)
    rw [Ring.advance_add, show (a - b) + b = a by omega, overlap]
  by_cases heq : a = b
  · exact ⟨by simpa [heq] using hreach, heq⟩
  · have hgt := dominating_clockwise_gt first second hreach (by omega)
    omega

/-- Packing bound: nodes dominating `radius` on both sides injectively map
`(launcher, offset ≤ radius)` into `Fin n`, so `members.card * (radius + 1) ≤ n`. -/
theorem qualified_card_bound {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (members : Finset (Fin n)) (radius : Nat)
    (hqual : ∀ i ∈ members, Dominates ids i .left radius ∧ Dominates ids i .right radius) :
    members.card * (radius + 1) ≤ n := by
  let domain := members ×ˢ Finset.range (radius + 1)
  let place (p : Fin n × Nat) : Fin n := Ring.advance p.1 p.2
  have hinj : Set.InjOn place (↑domain : Set (Fin n × Nat)) := by
    intro ⟨i, a⟩ hi ⟨j, b⟩ hj hoverlap
    have hi' := Finset.mem_product.mp hi
    have hj' := Finset.mem_product.mp hj
    have qa := hqual i hi'.1
    have qb := hqual j hj'.1
    have ha : a ≤ radius := Nat.le_of_lt_succ (Finset.mem_range.mp hi'.2)
    have hb : b ≤ radius := Nat.le_of_lt_succ (Finset.mem_range.mp hj'.2)
    by_cases horder : b ≤ a
    · obtain ⟨hij, hab⟩ := ordered_arc_injective ha horder qa.2 qb.1 hoverlap
      exact Prod.ext hij hab
    · obtain ⟨hji, hba⟩ := ordered_arc_injective hb (by omega) qb.2 qa.1 hoverlap.symm
      exact (Prod.ext hji hba).symm
  have hsize := Finset.card_le_univ (domain.image place)
  rw [Finset.card_image_iff.mpr hinj] at hsize
  simpa [domain] using hsize

/-- Nodes that have launched phase `k + 1` by configuration `c` (equivalently `k < phase`). -/
def launchers {n : Nat} (c : Config n) (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i => k < (c.nodes i).phase

/-- At most `n / (2 ^ k + 1)` nodes launch phase `k + 1` by boundary `T`. -/
theorem launchers_card_bound {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) (T k : Nat) :
    (launchers (execute ids T) k).card * (2 ^ k + 1) ≤ n := by
  apply qualified_card_bound (ids := ids) (launchers (execute ids T) k) (2 ^ k)
  intro i hi
  have hlt : k < ((execute ids T).nodes i).phase := (Finset.mem_filter.mp hi).2
  exact ((execInv_execute inj T).2 i).2.2 k hlt

/-- No node advances past a covering phase exponent `m` (`n ≤ 2 ^ m`). -/
theorem phase_le_of_cover {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) {m : Nat} (hcov : n ≤ 2 ^ m) (T : Nat) (i : Fin n) :
    ((execute ids T).nodes i).phase ≤ m := by
  by_cases h : ((execute ids T).nodes i).phase ≤ m
  · exact h
  · exfalso
    have hlt : m < ((execute ids T).nodes i).phase := by omega
    have hdom := ((execInv_execute inj T).2 i).2.2 m hlt
    have hshort : 2 ^ m < n := hdom.1.1
    omega

private theorem nodeLaunchCredit_eq_sum (p : Nat) :
    nodeLaunchCredit p = ∑ k ∈ Finset.range p, 8 * 2 ^ k := by
  induction p with
  | zero => simp [nodeLaunchCredit]
  | succ p ih =>
    rw [nodeLaunchCredit, ih, ← Finset.sum_range_succ]

private theorem nodeLaunchCredit_eq_sum_ite {p m : Nat} (hle : p ≤ m) :
    nodeLaunchCredit p = ∑ k ∈ Finset.range m, if k < p then 8 * 2 ^ k else 0 := by
  rw [nodeLaunchCredit_eq_sum, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hk => ⟨by omega, hk⟩, fun hk => hk.2⟩

/-- Aggregating actual non-initial launches by phase bounds total launch credit by `8 * n * m`
for any covering exponent `m` (`n ≤ 2 ^ m`). -/
theorem totalLaunchCredit_le {n : Nat} [NeZero n] {ids : Fin n → Nat}
    (inj : Function.Injective ids) {m : Nat} (hcov : n ≤ 2 ^ m) (T : Nat) :
    totalLaunchCredit (execute ids T) ≤ 8 * n * m := by
  have hrewrite :
      totalLaunchCredit (execute ids T) =
        ∑ k ∈ Finset.range m, (launchers (execute ids T) k).card * (8 * 2 ^ k) := by
    unfold totalLaunchCredit
    have hnode (i : Fin n) :
        nodeLaunchCredit ((execute ids T).nodes i).phase =
          ∑ k ∈ Finset.range m, if k < ((execute ids T).nodes i).phase then 8 * 2 ^ k else 0 :=
      nodeLaunchCredit_eq_sum_ite (phase_le_of_cover inj hcov T i)
    simp_rw [hnode]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter]
    simp [launchers]
  rw [hrewrite]
  calc
    ∑ k ∈ Finset.range m, (launchers (execute ids T) k).card * (8 * 2 ^ k)
        ≤ ∑ _k ∈ Finset.range m, 8 * n := by
      apply Finset.sum_le_sum
      intro k _
      have hpack := launchers_card_bound inj T k
      have hbound : (launchers (execute ids T) k).card * 2 ^ k ≤ n :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ (2 ^ k))) hpack
      calc
        (launchers (execute ids T) k).card * (8 * 2 ^ k)
            = 8 * ((launchers (execute ids T) k).card * 2 ^ k) := by ac_rfl
        _ ≤ 8 * n := Nat.mul_le_mul_left 8 hbound
    _ = 8 * n * m := by simp [Nat.mul_comm]

/-! ### Main logarithmic message bounds -/

/-- Any initialized synchronous HS execution prefix strictly before boundary `T` sends
at most `4 * n + 8 * n * Nat.clog 2 n` single-hop messages. -/
theorem prefixMessages_le_logarithmic {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (T : Nat) :
    prefixMessages ids T ≤ 4 * n + 8 * n * Nat.clog 2 n := by
  have hcov : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have h1 := prefixMessages_add_potential_le inj T
  have h2 := totalLaunchCredit_le inj hcov T
  omega

/-- Main bound: for any initialized synchronous HS execution prefix through boundary `T`
(counting `(execute ids t).flight.length` for every `t ∈ {0, ..., T}`, including `start`),
at most `4 * n + 8 * n * Nat.clog 2 n` single-hop transmissions occur. -/
theorem messageCount_le_logarithmic {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (T : Nat) :
    messageCount ids T ≤ 4 * n + 8 * n * Nat.clog 2 n := by
  rw [messageCount_eq_prefixMessages_succ]
  exact prefixMessages_le_logarithmic ids inj (T + 1)

/-- Equivalent `Finset.sum` form of `messageCount_le_logarithmic` over boundaries `0 .. T`. -/
theorem flight_sum_le_logarithmic {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (T : Nat) :
    ∑ t ∈ Finset.range (T + 1), (execute ids t).flight.length ≤
      4 * n + 8 * n * Nat.clog 2 n := by
  rw [← messageCount_eq_sum]
  exact messageCount_le_logarithmic ids inj T

end DistributedAlgorithms.HS

import DistributedAlgorithms.HS

/-! Lemmas about actual packet propagation in the HS execution. -/
namespace DistributedAlgorithms.HS

/-- A state-independent send caused by one receipt survives the entire batch. -/
theorem receiveAll_emits_of_mem (own : Nat) (s : Local) (ps : List Packet)
    (p : Packet) (out : Side × Packet) (hp : p ∈ ps)
    (hemits : ∀ s, out ∈ (receive own s p).2) :
    out ∈ (receiveAll own s ps).2 := by
  induction ps generalizing s with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    simp only [receiveAll, List.mem_append]
    rcases hp with rfl | hp
    · exact Or.inl (hemits s)
    · exact Or.inr (ih _ hp)

/-- A batch send is retained when the round finishes. -/
theorem localRound_emits_of_mem (own : Nat) (s : Local) (ps : List Packet)
    (p : Packet) (out : Side × Packet) (hp : p ∈ ps)
    (hemits : ∀ s, out ∈ (receive own s p).2) :
    out ∈ (localRound own s ps).2 := by
  simp only [localRound, List.mem_append]
  exact Or.inl (receiveAll_emits_of_mem own _ ps p out hp hemits)

/-- A packet in flight appears in its destination's inbox. -/
theorem inbox_contains {n : Nat} (flight : List (Transit n)) (i : Fin n) (p : Packet)
    (h : Transit.mk i p ∈ flight) : p ∈ inbox flight i := by
  simp only [inbox, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨⟨i, p⟩, ⟨h, rfl⟩, rfl⟩

/-- A send in one node's round is present in the next configuration. -/
theorem step_contains_send {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (port : Side) (p : Packet)
    (h : (port, p) ∈ (localRound (ids i) (c.nodes i) (inbox c.flight i)).2) :
    Transit.mk (route i port) p ∈ (step ids c).flight := by
  simp only [step, List.mem_flatMap, List.mem_finRange, true_and, send, List.mem_map]
  exact ⟨i, (port, p), h, rfl⟩

/-- Any state-independent reaction to an actual packet is sent next round. -/
theorem step_contains_reaction {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (p : Packet) (port : Side) (q : Packet)
    (hp : Transit.mk i p ∈ c.flight)
    (hemits : ∀ s, (port, q) ∈ (receive (ids i) s p).2) :
    Transit.mk (route i port) q ∈ (step ids c).flight := by
  apply step_contains_send
  exact localRound_emits_of_mem _ _ _ _ _ (inbox_contains _ _ _ hp) hemits

/-- A larger outgoing probe advances one hop, despite all other receipts. -/
theorem step_forwards_out {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (id k rem : Nat) (side : Side)
    (hlt : ids i < id)
    (hp : Transit.mk i (.out id k side (rem + 1)) ∈ c.flight) :
    Transit.mk (route i side) (.out id k side rem) ∈ (step ids c).flight := by
  apply step_contains_reaction ids c i _ side _ hp
  intro s
  simp [receive, Nat.ne_of_gt hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]

/-- A larger probe at its boundary sends a reply towards its origin. -/
theorem step_replies_at_boundary {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (id k : Nat) (side : Side)
    (hlt : ids i < id)
    (hp : Transit.mk i (.out id k side 0) ∈ c.flight) :
    Transit.mk (route i side.reverse) (.reply id k side) ∈ (step ids c).flight := by
  apply step_contains_reaction ids c i _ side.reverse _ hp
  intro s
  simp [receive, Nat.ne_of_gt hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]

/-- A reply is forwarded independently of the intermediate node's state. -/
theorem step_forwards_reply {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (id k : Nat) (side : Side)
    (hne : id ≠ ids i)
    (hp : Transit.mk i (.reply id k side) ∈ c.flight) :
    Transit.mk (route i side.reverse) (.reply id k side) ∈ (step ids c).flight := by
  apply step_contains_reaction ids c i _ side.reverse _ hp
  intro s
  simp [receive, hne]

/-- An actual right-going maximum probe persists for each pre-return hop. -/
theorem maximum_out_right_path {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k budget : Nat)
    (launch : Transit.mk (Ring.advance m 1) (.out (ids m) k .right budget) ∈
      (execute ids t).flight) :
    ∀ d, d < n → d ≤ budget →
      Transit.mk (Ring.advance m (d + 1)) (.out (ids m) k .right (budget - d)) ∈
        (execute ids (t + d)).flight := by
  intro d
  induction d with
  | zero =>
    intro _ _
    simpa using launch
  | succ d ih =>
    intro hdn hdb
    have hprev : d < n := by omega
    have hbudget : d ≤ budget := by omega
    have hp := ih hprev hbudget
    have hne : Ring.advance m (d + 1) ≠ m :=
      Ring.before_lap_ne m (by omega) (by omega)
    have hlt : ids (Ring.advance m (d + 1)) < ids m := by
      have hle := maximum (Ring.advance m (d + 1))
      have hid : ids (Ring.advance m (d + 1)) ≠ ids m := fun h => hne (inj h)
      omega
    have hp' : Transit.mk (Ring.advance m (d + 1))
        (.out (ids m) k .right ((budget - (d + 1)) + 1)) ∈
        (execute ids (t + d)).flight := by
      simpa [show budget - d = (budget - (d + 1)) + 1 by omega] using hp
    have hf := step_forwards_out ids (execute ids (t + d)) _ (ids m) k
      (budget - (d + 1)) .right hlt hp'
    simpa [execute, route, Ring.advance_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf

/-- A sufficiently long actual maximum probe reaches its origin after one lap. -/
theorem maximum_out_right_returns {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k budget : Nat) (hbudget : n - 1 ≤ budget)
    (launch : Transit.mk (Ring.advance m 1) (.out (ids m) k .right budget) ∈
      (execute ids t).flight) :
    Transit.mk m (.out (ids m) k .right (budget - (n - 1))) ∈
      (execute ids (t + (n - 1))).flight := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h := maximum_out_right_path ids inj m maximum t k budget launch (n - 1) (by omega) hbudget
  simpa [show n - 1 + 1 = n by omega] using h

/-- Position at a directed distance from the origin. -/
def directedOffset {n : Nat} [NeZero n] (m : Fin n) (side : Side) (d : Nat) : Fin n :=
  match side with
  | .right => Ring.advance m d
  | .left => Ring.advance m (n - d)

theorem directedOffset_zero {n : Nat} [NeZero n] (m : Fin n) (side : Side) :
    directedOffset m side 0 = m := by
  cases side <;> simp [directedOffset]

theorem directedOffset_forward {n : Nat} [NeZero n] (m : Fin n) (side : Side)
    (d : Nat) (hd : d < n) :
    route (directedOffset m side d) side = directedOffset m side (d + 1) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases side with
  | right => simp [directedOffset, route, Ring.advance_add]
  | left =>
    simp only [directedOffset, route, Ring.prev, Ring.advance_add]
    have h : n - d = (n - (d + 1)) + 1 := by omega
    rw [h, show (n - (d + 1) + 1) + (n - 1) = (n - (d + 1)) + n by omega,
      ← Ring.advance_add, Ring.advance_lap]

theorem directedOffset_backward {n : Nat} [NeZero n] (m : Fin n) (side : Side)
    (d : Nat) (hd : d < n) :
    route (directedOffset m side (d + 1)) side.reverse = directedOffset m side d := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases side with
  | right => simp [directedOffset, route, Side.reverse]
  | left =>
    simp only [directedOffset, route, Side.reverse, Ring.advance_add]
    congr 1
    omega

theorem directedOffset_ne {n : Nat} [NeZero n] (m : Fin n) (side : Side)
    (d : Nat) (hpos : 0 < d) (hlt : d < n) : directedOffset m side d ≠ m := by
  cases side with
  | right => exact Ring.before_lap_ne m hpos hlt
  | left => exact Ring.before_lap_ne m (by omega) (by omega)

/-- Every outbound hop of an actual short probe is present in flight. -/
theorem maximum_out_directed_path {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k budget : Nat) (side : Side)
    (launch : Transit.mk (directedOffset m side 1) (.out (ids m) k side budget) ∈
      (execute ids t).flight) :
    ∀ d, d + 1 < n → d ≤ budget →
      Transit.mk (directedOffset m side (d + 1)) (.out (ids m) k side (budget - d)) ∈
        (execute ids (t + d)).flight := by
  intro d
  induction d with
  | zero =>
    intro _ _
    simpa using launch
  | succ d ih =>
    intro hn hb
    have hp := ih (by omega) (by omega)
    have hne := directedOffset_ne m side (d + 1) (by omega) (by omega)
    have hlt : ids (directedOffset m side (d + 1)) < ids m := by
      have hle := maximum (directedOffset m side (d + 1))
      have hid : ids (directedOffset m side (d + 1)) ≠ ids m := fun h => hne (inj h)
      omega
    have hp' : Transit.mk (directedOffset m side (d + 1))
        (.out (ids m) k side ((budget - (d + 1)) + 1)) ∈
        (execute ids (t + d)).flight := by
      simpa [show budget - d = (budget - (d + 1)) + 1 by omega] using hp
    have hf := step_forwards_out ids (execute ids (t + d)) _ (ids m) k
      (budget - (d + 1)) side hlt hp'
    simpa [execute, directedOffset_forward m side (d + 1) (by omega), Nat.add_assoc] using hf

/-- A reply at a directed offset returns to the origin in that many rounds. -/
theorem maximum_reply_directed_returns {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (side : Side) (k : Nat) :
    ∀ d, d < n → ∀ t,
      Transit.mk (directedOffset m side d) (.reply (ids m) k side) ∈
        (execute ids t).flight →
      Transit.mk m (.reply (ids m) k side) ∈ (execute ids (t + d)).flight := by
  intro d
  induction d with
  | zero =>
    intro _ t hp
    simpa [directedOffset_zero] using hp
  | succ d ih =>
    intro hd t hp
    have hne : ids m ≠ ids (directedOffset m side (d + 1)) := by
      intro h
      exact directedOffset_ne m side (d + 1) (by omega) (by omega) (inj h.symm)
    have hf := step_forwards_reply ids (execute ids t) _ (ids m) k side hne hp
    have hp' : Transit.mk (directedOffset m side d) (.reply (ids m) k side) ∈
        (execute ids (t + 1)).flight := by
      simpa [execute, directedOffset_backward m side d (by omega)] using hf
    have result := ih (by omega) (t + 1) hp'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result

/-- A short actual probe produces its corresponding reply at the origin. -/
theorem maximum_short_probe_reply {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k r : Nat) (side : Side) (hr : 0 < r) (hrn : r < n)
    (launch : Transit.mk (directedOffset m side 1) (.out (ids m) k side (r - 1)) ∈
      (execute ids t).flight) :
    Transit.mk m (.reply (ids m) k side) ∈ (execute ids (t + 2 * r - 1)).flight := by
  have hp := maximum_out_directed_path ids inj m maximum t k (r - 1) side launch
    (r - 1) (by omega) (by omega)
  have hp' : Transit.mk (directedOffset m side r) (.out (ids m) k side 0) ∈
      (execute ids (t + (r - 1))).flight := by
    simpa [show r - 1 + 1 = r by omega] using hp
  have hne := directedOffset_ne m side r hr hrn
  have hlt : ids (directedOffset m side r) < ids m := by
    have hle := maximum (directedOffset m side r)
    have hid : ids (directedOffset m side r) ≠ ids m := fun h => hne (inj h)
    omega
  have hb := step_replies_at_boundary ids (execute ids (t + (r - 1))) _ (ids m) k side hlt hp'
  have hb' : Transit.mk (directedOffset m side (r - 1)) (.reply (ids m) k side) ∈
      (execute ids (t + r)).flight := by
    have geom : route (directedOffset m side r) side.reverse =
        directedOffset m side (r - 1) := by
      simpa [show r - 1 + 1 = r by omega] using
        directedOffset_backward m side (r - 1) (by omega)
    rw [geom] at hb
    simpa [show t + r = (t + (r - 1)) + 1 by omega, execute] using hb
  have hret := maximum_reply_directed_returns ids inj m side k (r - 1) (by omega) (t + r) hb'
  have heq : t + r + (r - 1) = t + 2 * r - 1 := by omega
  simpa [heq] using hret

/-- Both freshly emitted short phase probes yield their replies simultaneously. -/
theorem maximum_short_phase_replies {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k : Nat) (short : 2 ^ k < n)
    (leftLaunch : Transit.mk (route m .left) (.out (ids m) k .left (2 ^ k - 1)) ∈
      (execute ids t).flight)
    (rightLaunch : Transit.mk (route m .right) (.out (ids m) k .right (2 ^ k - 1)) ∈
      (execute ids t).flight) :
    Transit.mk m (.reply (ids m) k .left) ∈ (execute ids (t + 2 * (2 ^ k) - 1)).flight ∧
    Transit.mk m (.reply (ids m) k .right) ∈ (execute ids (t + 2 * (2 ^ k) - 1)).flight := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
  constructor
  · apply maximum_short_probe_reply ids inj m maximum t k (2 ^ k) .left hp short
    simpa [directedOffset, route, Ring.prev] using leftLaunch
  · apply maximum_short_probe_reply ids inj m maximum t k (2 ^ k) .right hp short
    simpa [directedOffset, route] using rightLaunch

end DistributedAlgorithms.HS

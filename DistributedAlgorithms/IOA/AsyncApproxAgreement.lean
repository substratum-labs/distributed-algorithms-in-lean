import DistributedAlgorithms.IOA.AsyncApproxAgreementNetwork
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! # The asynchronous approximate agreement protocol with Byzantine faults

Dolev, Lynch, Pinter, Stark and Weihl (1986), §4, Algorithm A. A local
deadline is computed from the first, untrimmed view. A process broadcasts its
terminal value and returns when it reaches that deadline. That packet acts as
its response in every remaining round. There is no bound on the input reals,
the faulty inputs, or the elapsed time between correct steps. The timed recurrence records the
sender step of each transmission and the resulting observed state. It uses
an authenticated ingress interface and has no raw receive-event trace.
-/

namespace DistributedAlgorithms.IOA.AsyncApproxAgreement

noncomputable section

variable {n f : ℕ}

structure Protocol (n f : ℕ) where
  net : Network n f
  input : Fin n → ℝ
  epsilon : ℝ
  positive : 0 < epsilon

namespace Protocol

variable (P : Protocol n f)

include P in
theorem waitingSize : 4*f < n-f := by have := P.net.resilience; omega

include P in
theorem population : n ≤ n-f+f := by have := P.net.resilience; omega

include P in
theorem waitingPositive : 0 < n-f := by have := P.waitingSize; omega

def initial : Network.Frame n where
  time q := if h : q ∉ P.net.bad then P.net.next q h 0 else 0
  value := P.input

def initView (q : Fin n) : View n (n-f) := P.net.view 0 P.initial q

def initWidth (q : Fin n) : ℝ := (P.initView q).width P.waitingPositive

private theorem deadline_exists (q : Fin n) (hf : 0 < f) :
    ∃ k : ℕ, P.initWidth q ≤ P.epsilon * (samples (n-f) f : ℝ)^k := by
  have hc : (1 : ℝ) < samples (n-f) f := by
    exact_mod_cast (show 1 < samples (n-f) f from two_le_samples P.waitingSize hf)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (P.initWidth q / P.epsilon) hc
  exact ⟨k, by
    have h := (div_lt_iff₀ P.positive).mp hk
    simpa only [mul_comm] using h.le⟩

/-- With no faults, do one ordinary update after the initialization exchange.
Otherwise use the least round count justified by this receiver's initial view. -/
def deadline (q : Fin n) : ℕ :=
  if hf : 0 < f then Nat.find (P.deadline_exists q hf) else 1

theorem deadline_spec (q : Fin n) (hf : 0 < f) :
    P.initWidth q ≤ P.epsilon * (samples (n-f) f : ℝ)^(P.deadline q) := by
  simpa only [deadline, dite_eq_left hf] using Nat.find_spec (P.deadline_exists q hf)

theorem deadline_min (q : Fin n) (hf : 0 < f) {k : ℕ}
    (early : k < P.deadline q) :
    P.epsilon * (samples (n-f) f : ℝ)^k < P.initWidth q := by
  rw [deadline, dite_eq_left hf] at early
  exact lt_of_not_ge (Nat.find_min (P.deadline_exists q hf) early)

/-- Number 0 is the initial exchange. The frame at `deadline + 1` is the
terminal send, retained in later frames with its original timestamp. -/
def frame : ℕ → Network.Frame n
  | 0 => P.initial
  | r+1 =>
    let prev := frame r
    { time := fun q => if h : q ∉ P.net.bad ∧ r ≤ P.deadline q
        then P.net.close r prev q h.1 else prev.time q
      value := fun q => if q ∉ P.net.bad ∧ r ≤ P.deadline q then
          let view := P.net.view r prev q
          if r = 0 then initialEstimate P.waitingSize view.value
          else approximate P.waitingSize view.value
        else prev.value q }

theorem frame_zero : P.frame 0 = P.initial := rfl

theorem value_one {q : Fin n} (hq : q ∉ P.net.bad) :
    (P.frame 1).value q = initialEstimate P.waitingSize (P.initView q).value := by
  simp [frame, initView, hq]

theorem value_update {q : Fin n} (hq : q ∉ P.net.bad) {r : ℕ}
    (hr : 0 < r) (active : r ≤ P.deadline q) :
    (P.frame (r+1)).value q =
      approximate P.waitingSize (P.net.view r (P.frame r) q).value := by
  simp [frame, hq, active, Nat.ne_of_gt hr]

theorem frame_holds {q : Fin n} {r : ℕ} (halted : P.deadline q < r) :
    (P.frame (r+1)).time q = (P.frame r).time q ∧
    (P.frame (r+1)).value q = (P.frame r).value q := by
  simp [frame, Nat.not_le_of_lt halted]

/-- Progress occurs at a receiver step after a full, received quorum.
The strictly later step and delivery witnesses are derived from network fairness. -/
theorem round_progress {q : Fin n} (hq : q ∉ P.net.bad) {r : ℕ}
    (active : r ≤ P.deadline q) :
    (P.frame r).time q < (P.frame (r+1)).time q ∧
    P.net.actor ((P.frame (r+1)).time q) = q ∧
    ∀ i : Fin (n-f), ∃ t < (P.frame (r+1)).time q,
      P.net.packets r (P.frame r) q ((P.net.view r (P.frame r) q).sender i) =
      some (t, (P.net.view r (P.frame r) q).value i) := by
  simpa only [frame, dite_eq_left (And.intro hq active)] using
    P.net.close_progress r (P.frame r) q hq

theorem live_send_actor {q : Fin n} (hq : q ∉ P.net.bad) (r : ℕ) :
    P.net.actor ((P.frame r).time q) = q := by
  induction r with
  | zero => simpa [frame, initial, hq] using (P.net.next_spec q hq 0).2
  | succ r ih =>
    by_cases active : r ≤ P.deadline q
    · exact (P.round_progress hq active).2.1
    · rw [(P.frame_holds (Nat.lt_of_not_ge active)).1]
      exact ih

/-- The recurrence's local output becomes visible at the terminal send.
`observe` reads that recorded output at or after its timestamp. -/
def terminalTime (q : Fin n) : ℕ := (P.frame (P.deadline q + 1)).time q

def decision (q : Fin n) : ℝ := (P.frame (P.deadline q + 1)).value q

def observe (q : Fin n) (t : ℕ) : Option ℝ :=
  if q ∉ P.net.bad ∧ P.terminalTime q ≤ t then some (P.decision q) else none

theorem terminal_persistence (q : Fin n) {r : ℕ} (hr : P.deadline q + 1 ≤ r) :
    (P.frame r).time q = P.terminalTime q ∧ (P.frame r).value q = P.decision q := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ r hr ih =>
    obtain ⟨ht, hv⟩ := P.frame_holds (show P.deadline q < r by omega)
    exact ⟨ht.trans ih.1, hv.trans ih.2⟩

/-- A tagged round broadcast is replaced only by the same terminal
broadcast at its original send step, after the source's stopping round. -/
theorem receive_provenance {p : Fin n} (hp : p ∉ P.net.bad) (q : Fin n) (r : ℕ) :
    let r' := min r (P.deadline p + 1)
    let send := (P.frame r').time p
    ∃ t > send,
      P.net.actor send = p ∧
      P.net.packets r (P.frame r) q p = some (t, (P.frame r').value p) := by
  dsimp only
  obtain ⟨t, ht, packet⟩ := P.net.packet_of_good r (P.frame r) q p hp
  by_cases early : r ≤ P.deadline p + 1
  · simpa only [min_eq_left early] using
      (show ∃ t > (P.frame r).time p,
        P.net.actor ((P.frame r).time p) = p ∧
        P.net.packets r (P.frame r) q p = some (t, (P.frame r).value p) from
        ⟨t, ht, P.live_send_actor hp r, packet⟩)
  · have holds := P.terminal_persistence p (show P.deadline p + 1 ≤ r by omega)
    rw [min_eq_right (by omega)]
    rw [holds.1] at ht
    rw [holds.2] at packet
    exact ⟨t, ht, P.live_send_actor hp _, packet⟩

/-- Round 0 preserves the correct input hull. -/
theorem initialized_valid {lo hi : ℝ}
    (bounds : ∀ p ∉ P.net.bad, lo ≤ P.input p ∧ P.input p ≤ hi)
    {q : Fin n} (hq : q ∉ P.net.bad) :
    lo ≤ (P.frame 1).value q ∧ (P.frame 1).value q ≤ hi := by
  rw [P.value_one hq]
  exact initialEstimate_bounds _ P.waitingSize
    (P.net.view_consistent 0 P.initial q) P.net.budget bounds

/-- Initialization fits every correct observer's full initial view. -/
theorem initialized_in_local_view (p q : Fin n) (hp : p ∉ P.net.bad) :
    (P.initView q).lower P.waitingPositive ≤ (P.frame 1).value p ∧
    (P.frame 1).value p ≤ (P.initView q).upper P.waitingPositive := by
  rw [P.value_one hp]
  exact initialEstimate_in_cross_view _ _ P.waitingSize
    (P.net.view_consistent 0 P.initial p) (P.net.view_consistent 0 P.initial q)
    P.net.budget P.population

/-- Round after round, every correct estimate (including an earlier terminal
value) stays in an interval already containing all correct estimates. -/
theorem hull_step {r : ℕ} (hr : 0 < r) {lo hi : ℝ}
    (bounds : ∀ p ∉ P.net.bad, lo ≤ (P.frame r).value p ∧ (P.frame r).value p ≤ hi)
    {q : Fin n} (hq : q ∉ P.net.bad) :
    lo ≤ (P.frame (r+1)).value q ∧ (P.frame (r+1)).value q ≤ hi := by
  by_cases active : r ≤ P.deadline q
  · rw [P.value_update hq hr active]
    exact approximate_bounds _ P.waitingSize (P.net.view_consistent r _ q) P.net.budget bounds
  · rw [(P.frame_holds (Nat.lt_of_not_ge active)).2]
    exact bounds q hq

theorem hull_nested {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) {lo hi : ℝ}
    (bounds : ∀ p ∉ P.net.bad, lo ≤ (P.frame r).value p ∧ (P.frame r).value p ≤ hi)
    {q : Fin n} (hq : q ∉ P.net.bad) :
    lo ≤ (P.frame s).value q ∧ (P.frame s).value q ≤ hi := by
  induction s, hrs using Nat.le_induction generalizing q with
  | base => exact bounds q hq
  | succ k hk ih =>
    exact P.hull_step (hr.trans_le hk) (fun p hp => ih hp) hq

theorem output_valid {lo hi : ℝ}
    (bounds : ∀ p ∉ P.net.bad, lo ≤ P.input p ∧ P.input p ≤ hi)
    {q : Fin n} (hq : q ∉ P.net.bad) :
    lo ≤ P.decision q ∧ P.decision q ≤ hi :=
  P.hull_nested (by decide) (Nat.succ_le_succ (Nat.zero_le _))
    (fun _ h => P.initialized_valid bounds h) hq

theorem first_output {q : Fin n} (hq : q ∉ P.net.bad) :
    P.net.actor (P.terminalTime q) = q ∧
    (∀ t < P.terminalTime q, P.observe q t = none) ∧
    (∀ t ≥ P.terminalTime q, P.observe q t = some (P.decision q)) := by
  refine ⟨P.live_send_actor hq _, ?_, ?_⟩ <;> intro t ht
  · simp [observe, Nat.not_le_of_lt ht]
  · simp [observe, hq, ht]

/-- Finite populations have a global cutoff by which every correct actor
has announced its result, though the algorithm does not know this cutoff. -/
theorem all_correct_finish :
    ∃ t, ∀ q ∉ P.net.bad, P.observe q t = some (P.decision q) := by
  refine ⟨P.net.good.sup P.terminalTime, ?_⟩
  intro q hq
  exact (P.first_output hq).2.2 _ (Finset.le_sup (Network.mem_good.mpr hq))

theorem good_nonempty : P.net.good.Nonempty := by
  obtain ⟨p, hp⟩ := P.net.correct_exists
  exact ⟨p, Network.mem_good.mpr hp⟩

def earliest : ℕ := P.net.good.inf' P.good_nonempty P.deadline

theorem earliest_le {q : Fin n} (hq : q ∉ P.net.bad) : P.earliest ≤ P.deadline q :=
  Finset.inf'_le _ (Network.mem_good.mpr hq)

theorem earliest_attained : ∃ q ∉ P.net.bad, P.earliest = P.deadline q := by
  obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_inf' P.good_nonempty P.deadline
  exact ⟨q, Network.mem_good.mp hq, he⟩

def lower (r : ℕ) : ℝ := P.net.good.inf' P.good_nonempty (P.frame r).value

def upper (r : ℕ) : ℝ := P.net.good.sup' P.good_nonempty (P.frame r).value

def width (r : ℕ) : ℝ := P.upper r - P.lower r

theorem frame_bounds (r : ℕ) {q : Fin n} (hq : q ∉ P.net.bad) :
    P.lower r ≤ (P.frame r).value q ∧ (P.frame r).value q ≤ P.upper r :=
  ⟨Finset.inf'_le _ (Network.mem_good.mpr hq),
    Finset.le_sup' _ (Network.mem_good.mpr hq)⟩

private theorem width_pair (r : ℕ) :
    ∃ p ∉ P.net.bad, ∃ q ∉ P.net.bad,
      P.width r = (P.frame r).value p - (P.frame r).value q := by
  obtain ⟨p, hp, he₁⟩ := Finset.exists_mem_eq_sup' P.good_nonempty (P.frame r).value
  obtain ⟨q, hq, he₂⟩ := Finset.exists_mem_eq_inf' P.good_nonempty (P.frame r).value
  exact ⟨p, Network.mem_good.mp hp, q, Network.mem_good.mp hq, by
    simp [width, upper, lower, he₁, he₂]⟩

theorem width_initial_le (q : Fin n) : P.width 1 ≤ P.initWidth q := by
  obtain ⟨p, hp, p', hp', he⟩ := P.width_pair 1
  rw [he]
  exact sub_le_sub (P.initialized_in_local_view p q hp).2
    (P.initialized_in_local_view p' q hp').1

theorem width_contracts (hf : 0 < f) {r : ℕ} (hr : 0 < r) (live : r ≤ P.earliest) :
    P.width (r+1) ≤ P.width r / (samples (n-f) f : ℝ) := by
  obtain ⟨p, hp, q, hq, he⟩ := P.width_pair (r+1)
  rw [he, P.value_update hp hr (live.trans (P.earliest_le hp)),
    P.value_update hq hr (live.trans (P.earliest_le hq))]
  exact approximate_sub_le _ _ P.waitingSize hf (P.net.view_consistent r _ p)
    (P.net.view_consistent r _ q) P.net.budget P.population (fun _ h => P.frame_bounds r h)

theorem iterated_contraction (hf : 0 < f) (q : Fin n) {k : ℕ} (hk : k ≤ P.earliest) :
    P.width (k+1) ≤ P.initWidth q / (samples (n-f) f : ℝ)^k := by
  induction k with
  | zero => simpa using P.width_initial_le q
  | succ k ih =>
    have cpos : (0 : ℝ) ≤ samples (n-f) f := Nat.cast_nonneg _
    have old := ih (Nat.le_of_succ_le hk)
    calc
      P.width (k+1+1) ≤ P.width (k+1) / (samples (n-f) f : ℝ) :=
        P.width_contracts hf (Nat.zero_lt_succ k) hk
      _ ≤ (P.initWidth q / (samples (n-f) f : ℝ)^k) / (samples (n-f) f : ℝ) :=
        div_le_div_of_nonneg_right old cpos
      _ = _ := by rw [div_div, pow_succ]

theorem exact_fault_free {P : Protocol n 0} {p q : Fin n}
    (hp : p ∉ P.net.bad) (hq : q ∉ P.net.bad) : P.decision p = P.decision q := by
  have hd (x : Fin n) : P.deadline x = 1 := by simp [deadline]
  unfold decision
  rw [hd p, hd q, P.value_update hp (by decide) (by rw [hd]),
    P.value_update hq (by decide) (by rw [hd])]
  exact no_fault_approximate_eq _ _ P.waitingPositive
    (P.net.view_consistent 1 (P.frame 1) p) (P.net.view_consistent 1 (P.frame 1) q)
    P.net.budget (by simp)

/-- At the first terminal frame, the views have contracted far enough for the
receiver with the earliest deadline. All later updates keep that same hull. -/
theorem earliest_width : P.width (P.earliest + 1) ≤ P.epsilon := by
  by_cases hf : 0 < f
  · obtain ⟨q, _, hq⟩ := P.earliest_attained
    apply (P.iterated_contraction hf q le_rfl).trans
    have cpos : (0 : ℝ) < samples (n-f) f := by exact_mod_cast Nat.zero_lt_succ _
    apply (div_le_iff₀ (pow_pos cpos _)).mpr
    rw [hq]
    exact P.deadline_spec q hf
  · have z : f = 0 := by omega
    have t (q : Fin n) : P.deadline q = 1 := by simp [deadline, hf]
    obtain ⟨q, _, hq⟩ := P.earliest_attained
    have he : P.earliest = 1 := hq.trans (t q)
    obtain ⟨p, hp, p', hp', hw⟩ := P.width_pair 2
    rw [show P.earliest + 1 = 2 by omega, hw, P.value_update hp (by decide) (by rw [t]),
      P.value_update hp' (by decide) (by rw [t])]
    have b : P.net.bad.card ≤ 0 := by simpa [z] using P.net.budget
    have cap : n ≤ n-f := by omega
    have same := no_fault_approximate_eq _ _ P.waitingPositive
      (P.net.view_consistent 1 (P.frame 1) p)
      (P.net.view_consistent 1 (P.frame 1) p') b cap
    obtain rfl := z
    rw [same, sub_self]
    exact P.positive.le

theorem outputs_close {p q : Fin n} (hp : p ∉ P.net.bad) (hq : q ∉ P.net.bad) :
    |P.decision p - P.decision q| ≤ P.epsilon := by
  have left := P.hull_nested (r := P.earliest+1) (Nat.zero_lt_succ _)
    (Nat.succ_le_succ (P.earliest_le hp)) (fun _ => P.frame_bounds _) hp
  have right := P.hull_nested (r := P.earliest+1) (Nat.zero_lt_succ _)
    (Nat.succ_le_succ (P.earliest_le hq)) (fun _ => P.frame_bounds _) hq
  have wide := P.earliest_width
  change P.upper (P.earliest+1) - P.lower (P.earliest+1) ≤ P.epsilon at wide
  change P.lower _ ≤ P.decision p ∧ P.decision p ≤ P.upper _ at left
  change P.lower _ ≤ P.decision q ∧ P.decision q ≤ P.upper _ at right
  exact abs_le.mpr ⟨by linarith [left.1, right.2], by linarith [left.2, right.1]⟩

/-- Algorithm A terminates with pairwise ε-close outputs in the actual
correct input hull, even when correct actors return at different times. -/
theorem solves_approximate_agreement :
    (∀ q ∉ P.net.bad, ∃ lo ∉ P.net.bad, ∃ hi ∉ P.net.bad,
      P.input lo ≤ P.decision q ∧ P.decision q ≤ P.input hi ∧
      (∀ t < P.terminalTime q, P.observe q t = none) ∧
      (∀ t ≥ P.terminalTime q, P.observe q t = some (P.decision q))) ∧
    ∀ p ∉ P.net.bad, ∀ q ∉ P.net.bad, |P.decision p - P.decision q| ≤ P.epsilon := by
  refine ⟨?_, fun _ hp _ hq => P.outputs_close hp hq⟩
  intro q hq
  obtain ⟨lo, hlo, low⟩ := Finset.exists_mem_eq_inf' P.good_nonempty P.input
  obtain ⟨hi, hhi, high⟩ := Finset.exists_mem_eq_sup' P.good_nonempty P.input
  have bound (p : Fin n) (hp : p ∉ P.net.bad) : P.input lo ≤ P.input p ∧ P.input p ≤ P.input hi :=
    ⟨low ▸ Finset.inf'_le P.input (Network.mem_good.mpr hp),
      high ▸ Finset.le_sup' P.input (Network.mem_good.mpr hp)⟩
  exact ⟨lo, Network.mem_good.mp hlo, hi, Network.mem_good.mp hhi,
    (P.output_valid bound hq).1, (P.output_valid bound hq).2, (P.first_output hq).2⟩

end Protocol

end

end DistributedAlgorithms.IOA.AsyncApproxAgreement

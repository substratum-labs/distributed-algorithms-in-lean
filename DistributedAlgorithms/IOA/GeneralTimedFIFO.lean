import DistributedAlgorithms.IOA.GeneralTimed

/-! Timed FIFO channel modeled as a general timed automaton following Lynch,
*Distributed Algorithms*, §23.2.1.

For a fixed nonnegative delay bound `d` (including `d = 0`), `send m` is input-enabled
and enqueues `(m, clock + d)`, `receive m` removes a matching head entry, discrete steps
preserve `clock`, and positive waits advance `clock` without exceeding any queued deadline. -/

namespace DistributedAlgorithms.IOA.GeneralTimedFIFO

open DistributedAlgorithms.IOA.GeneralTimed

/-- A queued message paired with its inclusive delivery deadline. -/
structure Packet (M : Type) where
  payload : M
  deadline : Real

/-- Channel state: current local clock and FIFO queue of pending packets. -/
structure State (M : Type) where
  clock : Real
  queue : List (Packet M)

/-- Visible channel actions: input `send` and output `receive`. -/
inductive Action (M : Type) where
  | send (msg : M)
  | receive (msg : M)

/-- Signature roles: both `send` (input) and `receive` (output) are visible. -/
def role {M : Type} : Action M → Role
  | .send _ => .input
  | .receive _ => .output

/-- Initial states have clock `0` and an empty queue. -/
def initial {M : Type} (s : State M) : Prop :=
  s.clock = 0 ∧ s.queue = []

/-- Discrete transitions preserve `clock`: `send m` is input-enabled and appends
`{ payload := m, deadline := s.clock + d }`, while `receive m` removes a matching head. -/
def Discrete {M : Type} (d : Real) (s : State M) (a : Action M) (t : State M) : Prop :=
  match a with
  | .send m =>
      t = { clock := s.clock, queue := s.queue ++ [{ payload := m, deadline := s.clock + d }] }
  | .receive m =>
      ∃ deadline rest,
        s.queue = { payload := m, deadline := deadline } :: rest ∧
        t = { clock := s.clock, queue := rest }

/-- Positive-duration time passage preserves `queue` and advances `clock` while keeping
the new clock at or below every queued deadline (inclusive). -/
def Delay {M : Type} (s : State M) (δ : Real) (t : State M) : Prop :=
  0 < δ ∧
  (∀ p ∈ s.queue, s.clock + δ ≤ p.deadline) ∧
  t = { clock := s.clock + δ, queue := s.queue }

/-- Consecutive delays compose additively. -/
theorem delay_add {M : Type} {s t u : State M} {δ₁ δ₂ : Real}
    (h₁ : Delay s δ₁ t) (h₂ : Delay t δ₂ u) :
    Delay s (δ₁ + δ₂) u := by
  rcases h₁ with ⟨hpos₁, _, ht⟩
  rcases h₂ with ⟨hpos₂, hdead₂, hu⟩
  refine ⟨by linarith, ?_, ?_⟩
  · -- The second delay already bounds `t.clock + δ₂ = s.clock + δ₁ + δ₂` by each deadline.
    intro p hp
    have hp' : p ∈ t.queue := by
      rw [ht]
      exact hp
    have h := hdead₂ p hp'
    rw [ht] at h
    dsimp only at h
    linarith
  · rw [ht] at hu
    dsimp only at hu
    rw [add_assoc] at hu
    exact hu

/-- Any delay can be split at any strictly intermediate positive duration. -/
theorem delay_split {M : Type} {s t : State M} {δ e : Real}
    (h : Delay s δ t) (he : 0 < e) (hlt : e < δ) :
    ∃ u, Delay s e u ∧ Delay u (δ - e) t := by
  rcases h with ⟨_, hdead, ht⟩
  refine ⟨{ clock := s.clock + e, queue := s.queue }, ?_, ?_⟩
  · -- Since `e < δ`, every deadline above `s.clock + δ` is also above `s.clock + e`.
    refine ⟨he, ?_, rfl⟩
    intro p hp
    have h := hdead p hp
    linarith
  · refine ⟨by linarith, ?_, ?_⟩
    · intro p hp
      dsimp only at hp ⊢
      have h := hdead p hp
      linarith
    · dsimp only
      have hclk : s.clock + e + (δ - e) = s.clock + δ := by linarith
      rw [hclk, ht]

/-- The timed FIFO channel as a `GeneralTimed.Automaton`. -/
def automaton (M : Type) (d : Real) : GeneralTimed.Automaton (State M) (Action M) where
  role := GeneralTimedFIFO.role
  initial := GeneralTimedFIFO.initial
  initialized := ⟨{ clock := 0, queue := [] }, rfl, rfl⟩
  discrete := Discrete d
  discrete_labeled := by
    intro s a t _
    cases a with
    | send _ =>
      dsimp only [GeneralTimedFIFO.role]
      intro h
      cases h
    | receive _ =>
      dsimp only [GeneralTimedFIFO.role]
      intro h
      cases h
  delay := Delay
  delay_pos := fun h => h.1
  delay_add := delay_add
  delay_split := delay_split

/-- Input-enabledness: `send m` is enabled from every state for any `d` (including `d = 0`). -/
theorem send_enabled {M : Type} (d : Real) (s : State M) (m : M) :
    ∃ t, Step (automaton M d) s (.act (.send m)) t :=
  ⟨{ clock := s.clock, queue := s.queue ++ [{ payload := m, deadline := s.clock + d }] }, rfl⟩

/-! ### Reachability and state invariants -/

/-- Appending a single step to the end of a finite execution. -/
theorem execution_snoc {S Act : Type} {A : GeneralTimed.Automaton S Act} {s t u : S}
    {events : List (Event Act)} {event : Event Act}
    (exec : GeneralTimed.Execution A s events t) (step : Step A t event u) :
    GeneralTimed.Execution A s (events ++ [event]) u := by
  have aux : ∀ {s t events}, GeneralTimed.Execution A s events t →
      Step A t event u → GeneralTimed.Execution A s (events ++ [event]) u := by
    intro s t events hex
    induction hex with
    | nil _ =>
      intro hstep
      exact .cons hstep (.nil _)
    | cons first _ ih =>
      intro hstep
      exact .cons first (ih hstep)
  exact aux exec step

/-- A state is reachable if it is reached by some finite run from an initial state. -/
def Reachable {M : Type} (d : Real) (t : State M) : Prop :=
  ∃ s events, FiniteRun (automaton M d) s events t

theorem Reachable.initial {M : Type} {d : Real} {s : State M}
    (h : initial s) : Reachable d s :=
  ⟨s, [], h, .nil s⟩

theorem Reachable.step {M : Type} {d : Real} {s t : State M} {e : Event (Action M)}
    (hr : Reachable d s) (hstep : Step (automaton M d) s e t) : Reachable d t := by
  dsimp only [Reachable, FiniteRun] at hr
  rcases hr with ⟨s₀, events, hs₀, hexec⟩
  exact ⟨s₀, events ++ [e], hs₀, execution_snoc hexec hstep⟩

theorem Reachable.discrete {M : Type} {d : Real} {s t : State M} {a : Action M}
    (hr : Reachable d s) (hdisc : Discrete d s a t) : Reachable d t :=
  hr.step (e := .act a) hdisc

theorem Reachable.delay {M : Type} {d : Real} {s t : State M} {δ : Real}
    (hr : Reachable d s) (hdelay : Delay s δ t) : Reachable d t :=
  hr.step (e := .wait δ) hdelay

/-- Induction principle characterizing `Reachable` by initial, discrete, and delay steps. -/
theorem Reachable.induction {M : Type} {d : Real} {P : State M → Prop}
    (hinit : ∀ s, GeneralTimedFIFO.initial s → P s)
    (hdisc : ∀ s a t, Discrete d s a t → P s → P t)
    (hdelay : ∀ s δ t, Delay s δ t → P s → P t)
    {s : State M} (hr : Reachable d s) : P s := by
  dsimp only [Reachable, FiniteRun] at hr
  rcases hr with ⟨s₀, events, hs₀, hexec⟩
  have hstep : ∀ {u v} (e : Event (Action M)),
      Step (automaton M d) u e v → P u → P v := by
    intro u v e he hPu
    cases e with
    | act a => exact hdisc u a v he hPu
    | wait δ => exact hdelay u δ v he hPu
  have aux : ∀ {u v events}, GeneralTimed.Execution (automaton M d) u events v → P u → P v := by
    intro u v events hex
    induction hex with
    | nil _ => exact id
    | cons step _ ih => exact fun hPu => ih (hstep _ step hPu)
  exact aux hexec (hinit s₀ hs₀)

/-- Every state along an infinite run is reachable. -/
theorem reachable_of_infiniteRun {M : Type} {d : Real}
    (r : InfiniteRun (automaton M d)) (k : Nat) :
    Reachable d (r.state k) := by
  induction k with
  | zero => exact Reachable.initial r.initial
  | succ k ih => exact ih.step (r.step k)

/-- Invariant: every queued packet has a deadline at least the current clock. -/
def DeadlinesValid {M : Type} (s : State M) : Prop :=
  ∀ p ∈ s.queue, s.clock ≤ p.deadline

/-- Every reachable state satisfies `DeadlinesValid` whenever `0 ≤ d` (including `d = 0`). -/
theorem Reachable.deadlinesValid {M : Type} {d : Real} (hd : 0 ≤ d) {s : State M}
    (hr : Reachable d s) : DeadlinesValid s := by
  refine hr.induction ?_ ?_ ?_
  · -- Initially the queue is empty.
    intro s hinit p hp
    rw [hinit.2] at hp
    simp at hp
  · intro s a t hdisc hs
    cases a with
    | send m =>
      -- Existing packets stay valid and the newly appended packet has deadline `s.clock + d ≥ s.clock`.
      dsimp only [Discrete] at hdisc
      rw [hdisc]
      intro p hp
      dsimp only at hp ⊢
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hs p hp
      · dsimp only
        linarith
    | receive m =>
      -- Removing the head preserves validity of the remaining suffix.
      dsimp only [Discrete] at hdisc
      rcases hdisc with ⟨deadline, rest, hq, ht⟩
      rw [ht]
      intro p hp
      dsimp only at hp ⊢
      exact hs p (by rw [hq]; simp [hp])
  · -- Delay transitions explicitly require `s.clock + δ ≤ p.deadline` for every queued packet.
    intro s δ t hdelay _
    dsimp only [Delay] at hdelay
    rcases hdelay with ⟨_, hdead, ht⟩
    rw [ht]
    intro p hp
    dsimp only at hp ⊢
    exact hdead p hp

/-- In every infinite run, the state clock equals total elapsed time at each boundary. -/
theorem clock_eq_elapsed {M : Type} {d : Real}
    (r : InfiniteRun (automaton M d)) (k : Nat) :
    (r.state k).clock = elapsed r.event k := by
  induction k with
  | zero =>
    exact r.initial.1
  | succ k ih =>
    have hstep := r.step k
    cases hev : r.event k with
    | act a =>
      rw [hev] at hstep
      simp only [elapsed, hev, Event.duration, add_zero]
      cases a with
      | send m =>
        dsimp only [Step, automaton, Discrete] at hstep
        rw [hstep]
        exact ih
      | receive m =>
        dsimp only [Step, automaton, Discrete] at hstep
        rcases hstep with ⟨_, _, _, ht⟩
        rw [ht]
        exact ih
    | wait δ =>
      rw [hev] at hstep
      dsimp only [Step, automaton, Delay] at hstep
      rcases hstep with ⟨_, _, ht⟩
      simp only [elapsed, hev, Event.duration]
      rw [ht]
      dsimp only
      rw [ih]

/-- At every boundary of an infinite run with `0 ≤ d`, every queued deadline is at least `clock`. -/
theorem deadlinesValid_of_infiniteRun {M : Type} {d : Real} (hd : 0 ≤ d)
    (r : InfiniteRun (automaton M d)) (k : Nat) :
    DeadlinesValid (r.state k) :=
  (reachable_of_infiniteRun r k).deadlinesValid hd

/-- At every boundary of an infinite run with `0 ≤ d`, every queued deadline is at least `elapsed`. -/
theorem elapsed_le_deadline {M : Type} {d : Real} (hd : 0 ≤ d)
    (r : InfiniteRun (automaton M d)) {k : Nat} {p : Packet M}
    (hp : p ∈ (r.state k).queue) :
    elapsed r.event k ≤ p.deadline := by
  rw [← clock_eq_elapsed r k]
  exact deadlinesValid_of_infiniteRun hd r k p hp

/-! ### FIFO occurrence tracking and timely delivery -/

/-- The packet appended to the queue by a `send m` step at index `i`. -/
def sentPacket {M : Type} (d : Real) (r : InfiniteRun (automaton M d))
    (i : Nat) (m : M) : Packet M :=
  { payload := m, deadline := elapsed r.event i + d }

/-- `Tracked r pkt k pre j` witnesses that a distinguished FIFO occurrence `pkt`,
located immediately after the prefix `pre` at boundary `k`, stays in the queue across
every step before `j` (with `send`/`wait` preserving `pre` and earlier `receive`s
dropping the head of `pre`) until `pre` becomes empty and step `j` removes `pkt`
from the head of the queue. This uniquely identifies the matching receive even when
duplicate payloads are in flight simultaneously. -/
inductive Tracked {M : Type} {d : Real} (r : InfiniteRun (automaton M d))
    (pkt : Packet M) : Nat → List (Packet M) → Nat → Prop where
  | remove {j : Nat} {post : List (Packet M)} :
      (r.state j).queue = pkt :: post →
      r.event j = .act (.receive pkt.payload) →
      (r.state (j + 1)).queue = post →
      Tracked r pkt j [] j
  | step_send {k j : Nat} {pre post : List (Packet M)} {m : M} :
      (r.state k).queue = pre ++ pkt :: post →
      r.event k = .act (.send m) →
      Tracked r pkt (k + 1) pre j →
      Tracked r pkt k pre j
  | step_wait {k j : Nat} {pre post : List (Packet M)} {δ : Real} :
      (r.state k).queue = pre ++ pkt :: post →
      r.event k = .wait δ →
      Tracked r pkt (k + 1) pre j →
      Tracked r pkt k pre j
  | step_receive_prefix {k j : Nat} {hd : Packet M} {pre post : List (Packet M)} :
      (r.state k).queue = (hd :: pre) ++ pkt :: post →
      r.event k = .act (.receive hd.payload) →
      Tracked r pkt (k + 1) pre j →
      Tracked r pkt k (hd :: pre) j

theorem Tracked.le {M : Type} {d : Real} {r : InfiniteRun (automaton M d)}
    {pkt : Packet M} {k j : Nat} {pre : List (Packet M)}
    (h : Tracked r pkt k pre j) : k ≤ j := by
  induction h with
  | remove => exact Nat.le_refl _
  | step_send _ _ _ ih => omega
  | step_wait _ _ _ ih => omega
  | step_receive_prefix _ _ _ ih => omega

theorem Tracked.event_receive {M : Type} {d : Real} {r : InfiniteRun (automaton M d)}
    {pkt : Packet M} {k j : Nat} {pre : List (Packet M)}
    (h : Tracked r pkt k pre j) : r.event j = .act (.receive pkt.payload) := by
  induction h with
  | remove _ hev _ => exact hev
  | step_send _ _ _ ih => exact ih
  | step_wait _ _ _ ih => exact ih
  | step_receive_prefix _ _ _ ih => exact ih

theorem Tracked.head_at_receive {M : Type} {d : Real} {r : InfiniteRun (automaton M d)}
    {pkt : Packet M} {k j : Nat} {pre : List (Packet M)}
    (h : Tracked r pkt k pre j) :
    ∃ post, (r.state j).queue = pkt :: post ∧ (r.state (j + 1)).queue = post := by
  induction h with
  | remove hq _ hnext => exact ⟨_, hq, hnext⟩
  | step_send _ _ _ ih => exact ih
  | step_wait _ _ _ ih => exact ih
  | step_receive_prefix _ _ _ ih => exact ih

/-- The tracked removal index is uniquely determined by the starting boundary and prefix. -/
theorem Tracked.unique {M : Type} {d : Real} {r : InfiniteRun (automaton M d)}
    {pkt : Packet M} {k j₁ j₂ : Nat} {pre : List (Packet M)}
    (h₁ : Tracked r pkt k pre j₁) (h₂ : Tracked r pkt k pre j₂) :
    j₁ = j₂ := by
  have aux : ∀ {k pre j₁}, Tracked r pkt k pre j₁ →
      ∀ {j₂}, Tracked r pkt k pre j₂ → j₁ = j₂ := by
    intro k pre j₁ h₁
    induction h₁ with
    | remove _ hev₁ _ =>
      intro j₂ h₂
      cases h₂ with
      | remove => rfl
      | step_send _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
      | step_wait _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
    | step_send _ hev₁ _ ih =>
      intro j₂ h₂
      cases h₂ with
      | remove _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
      | step_send _ _ h₂' => exact ih h₂'
      | step_wait _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
      | step_receive_prefix _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
    | step_wait _ hev₁ _ ih =>
      intro j₂ h₂
      cases h₂ with
      | remove _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
      | step_send _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
      | step_wait _ _ h₂' => exact ih h₂'
      | step_receive_prefix _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
    | step_receive_prefix _ hev₁ _ ih =>
      intro j₂ h₂
      cases h₂ with
      | step_send _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
      | step_wait _ hev₂ _ => rw [hev₁] at hev₂; simp at hev₂
      | step_receive_prefix _ _ h₂' => exact ih h₂'
  exact aux h₁ h₂

/-- Bounded segment lemma: if `pkt` sits behind `pre` at index `k` and elapsed time
strictly exceeds `pkt.deadline` by index `k + n`, then `pkt` is removed from the head
of the queue by a tracked receive at some intermediate index `j < k + n`. -/
theorem tracked_within_segment {M : Type} {d : Real} (hd : 0 ≤ d)
    (r : InfiniteRun (automaton M d)) (pkt : Packet M) :
    ∀ (n k : Nat) (pre post : List (Packet M)),
      (r.state k).queue = pre ++ pkt :: post →
      pkt.deadline < elapsed r.event (k + n) →
      ∃ j, j < k + n ∧ Tracked r pkt k pre j := by
  intro n
  induction n with
  | zero =>
    -- Impossible: `pkt` is still queued at `k`, so `elapsed r.event k ≤ pkt.deadline`.
    intro k pre post hq hgt
    have hmem : pkt ∈ (r.state k).queue := by
      rw [hq]
      simp
    have hle : elapsed r.event k ≤ pkt.deadline := elapsed_le_deadline hd r hmem
    simp only [Nat.add_zero] at hgt
    linarith
  | succ n ih =>
    intro k pre post hq hgt
    have hk : k + (n + 1) = (k + 1) + n := by omega
    have hgt' : pkt.deadline < elapsed r.event ((k + 1) + n) := by
      rw [← hk]
      exact hgt
    have hstep := r.step k
    cases hev : r.event k with
    | wait δ =>
      -- A wait preserves the queue and hence preserves `pre`.
      rw [hev] at hstep
      dsimp only [Step, automaton, Delay] at hstep
      rcases hstep with ⟨_, _, ht⟩
      have hnext : (r.state (k + 1)).queue = pre ++ pkt :: post := by
        rw [ht]
        exact hq
      obtain ⟨j, hj_lt, htrack⟩ := ih (k + 1) pre post hnext hgt'
      exact ⟨j, by omega, Tracked.step_wait hq hev htrack⟩
    | act a =>
      rw [hev] at hstep
      cases a with
      | send m =>
        -- A send appends to `post`, leaving `pre` unchanged.
        dsimp only [Step, automaton, Discrete] at hstep
        have hnext :
            (r.state (k + 1)).queue =
              pre ++ pkt :: (post ++ [{ payload := m, deadline := (r.state k).clock + d }]) := by
          rw [hstep]
          dsimp only
          rw [hq]
          simp only [List.append_assoc, List.cons_append]
        obtain ⟨j, hj_lt, htrack⟩ :=
          ih (k + 1) pre (post ++ [{ payload := m, deadline := (r.state k).clock + d }]) hnext hgt'
        exact ⟨j, by omega, Tracked.step_send hq hev htrack⟩
      | receive m =>
        dsimp only [Step, automaton, Discrete] at hstep
        rcases hstep with ⟨dl, rest, hq_rec, ht⟩
        cases pre with
        | nil =>
          -- `pre` is empty, so `pkt` is at the head and this receive removes `pkt` itself.
          have hcons : pkt :: post = { payload := m, deadline := dl } :: rest := by
            simpa using hq.symm.trans hq_rec
          injection hcons with hpkt hrest
          have hm : m = pkt.payload := by rw [hpkt]
          have hev' : r.event k = .act (.receive pkt.payload) := by rw [hev, hm]
          have hnext : (r.state (k + 1)).queue = post := by
            rw [ht]
            exact hrest.symm
          exact ⟨k, by omega, Tracked.remove (by simpa using hq) hev' hnext⟩
        | cons hdP pre' =>
          -- `pre` is nonempty, so this receive removes `hdP` and shrinks `pre` to `pre'`.
          have hcons : hdP :: (pre' ++ pkt :: post) = { payload := m, deadline := dl } :: rest := by
            simpa using hq.symm.trans hq_rec
          injection hcons with hhd hrest
          have hm : m = hdP.payload := by rw [hhd]
          have hev' : r.event k = .act (.receive hdP.payload) := by rw [hev, hm]
          have hnext : (r.state (k + 1)).queue = pre' ++ pkt :: post := by
            rw [ht]
            exact hrest.symm
          obtain ⟨j, hj_lt, htrack⟩ := ih (k + 1) pre' post hnext hgt'
          exact ⟨j, by omega, Tracked.step_receive_prefix hq hev' htrack⟩

/-- Main timely FIFO delivery theorem: in any admissible (time-divergent) infinite run
with nonnegative delay bound `d` (including `d = 0`), every `send m` at index `i` is
removed by a `receive m` of that exact FIFO occurrence at some index `j > i`, with
receive time at most `elapsed r.event i + d`. -/
theorem send_delivered {M : Type} {d : Real} (hd : 0 ≤ d)
    (r : InfiniteRun (automaton M d)) (hadm : r.Admissible)
    {i : Nat} {m : M} (hsend : r.event i = .act (.send m)) :
    ∃ j,
      i < j ∧
      Tracked r (sentPacket d r i m) (i + 1) (r.state i).queue j ∧
      r.event j = .act (.receive m) ∧
      (∃ post,
        (r.state j).queue = sentPacket d r i m :: post ∧
        (r.state (j + 1)).queue = post) ∧
      elapsed r.event j ≤ elapsed r.event i + d := by
  let pkt := sentPacket d r i m
  -- Immediately after step `i`, `pkt` sits behind the pre-send queue `(r.state i).queue`.
  have hq_succ : (r.state (i + 1)).queue = (r.state i).queue ++ pkt :: [] := by
    have hstep := r.step i
    rw [hsend] at hstep
    dsimp only [Step, automaton, Discrete] at hstep
    rw [hstep]
    dsimp only [pkt, sentPacket]
    rw [clock_eq_elapsed r i]
  -- Time divergence supplies some boundary `k` strictly beyond `pkt.deadline`.
  obtain ⟨k, hk⟩ := hadm pkt.deadline
  -- Since `pkt` is queued at `i + 1`, monotonicity of `elapsed` and the deadline invariant force `i + 1 ≤ k`.
  have hle : i + 1 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ i + 1 := by omega
    have hmono : elapsed r.event k ≤ elapsed r.event (i + 1) := r.elapsed_mono hk_le
    have hmem : pkt ∈ (r.state (i + 1)).queue := by
      rw [hq_succ]
      simp
    have hbound : elapsed r.event (i + 1) ≤ pkt.deadline := elapsed_le_deadline hd r hmem
    linarith
  -- Apply the bounded segment lemma on `[i + 1, k]`.
  have hkn : (i + 1) + (k - (i + 1)) = k := by omega
  have hk' : pkt.deadline < elapsed r.event ((i + 1) + (k - (i + 1))) := by
    rw [hkn]
    exact hk
  obtain ⟨j, _, htrack⟩ :=
    tracked_within_segment hd r pkt (k - (i + 1)) (i + 1) (r.state i).queue [] hq_succ hk'
  have hj_gt : i < j := by
    have := htrack.le
    omega
  have hj_ev : r.event j = .act (.receive m) := htrack.event_receive
  obtain ⟨post, hq_j, hq_j_next⟩ := htrack.head_at_receive
  have hmem_j : pkt ∈ (r.state j).queue := by
    rw [hq_j]
    simp
  have hj_time : elapsed r.event j ≤ elapsed r.event i + d :=
    elapsed_le_deadline hd r hmem_j
  exact ⟨j, hj_gt, htrack, hj_ev, ⟨post, hq_j, hq_j_next⟩, hj_time⟩

/-- Uniqueness refinement: each send occurrence at index `i` has a unique matching receive
step `j > i` in an admissible run, even when duplicate payloads coexist in the queue. -/
theorem send_delivered_unique {M : Type} {d : Real} (hd : 0 ≤ d)
    (r : InfiniteRun (automaton M d)) (hadm : r.Admissible)
    {i : Nat} {m : M} (hsend : r.event i = .act (.send m)) :
    ∃! j,
      i < j ∧
      Tracked r (sentPacket d r i m) (i + 1) (r.state i).queue j ∧
      r.event j = .act (.receive m) ∧
      elapsed r.event j ≤ elapsed r.event i + d := by
  obtain ⟨j, hj_gt, htrack, hj_ev, _, hj_time⟩ := send_delivered hd r hadm hsend
  refine ⟨j, ⟨hj_gt, htrack, hj_ev, hj_time⟩, ?_⟩
  rintro j' ⟨_, htrack', _, _⟩
  exact htrack'.unique htrack

end DistributedAlgorithms.IOA.GeneralTimedFIFO

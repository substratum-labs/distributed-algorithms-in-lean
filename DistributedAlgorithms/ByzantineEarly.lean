import DistributedAlgorithms.QuorumReduction

/-!
# Early decision in synchronous Byzantine agreement

Each phase spends two rounds on the candidate reduction of §6.3.3 and a third
round comparing flags and consulting a rotating king. A process keeps its
first decision and goes on sending from its current estimate. Time counts
completed communication rounds, starting with the input configuration at zero.

This is a construction for the Byzantine part of Lynch, *Distributed
Algorithms* (1996), Exercise 6.30, p. 157.
-/
namespace DistributedAlgorithms.ByzantineEarly

variable {n : Nat} {V : Type}

/-- The two fields of a third-round port can be missing independently. An
omitted packet has both fields missing. -/
structure ThirdReport (V : Type) where
  flag : Option Bool
  proposal : Option V
  deriving Repr, DecidableEq

/-- Faulty deliveries for one phase, indexed by receiver and then by sender.
The first two wires use the transport and optional payload of the reduction. -/
structure Ports (n : Nat) (V : Type) where
  firstWire : Fin n → Fin n → Option (Option V)
  secondWire : Fin n → Fin n → Option (Option V)
  thirdWire : Fin n → Fin n → ThirdReport V

structure Execution (n : Nat) (V : Type) where
  input : Fin n → V
  good : Fin n → Bool
  fallback : V
  ports : Nat → Ports n V

def faultCount (good : Fin n → Bool) : Nat :=
  (List.finRange n).countP fun s => !(good s)

/-- Phase zero uses ID zero. The rotation repeats every `n` phases. -/
def cyclicKing (n : Nat) [NeZero n] (p : Nat) : Fin n :=
  Fin.ofNat n p

theorem first_kings_distinct [NeZero n] {d f : Nat} (budget : d ≤ f) (lt : f < n) :
    ((List.range (d+1)).map (cyclicKing n)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp_of_mem
  intro i j hi hj ne eq
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have vals := congrArg Fin.val eq
  change i % n = j % n at vals
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at vals
  exact ne vals

theorem first_good_king [NeZero n] (good : Fin n → Bool) {f : Nat}
    (budget : faultCount good ≤ f) (lt : f < n) :
    ∃ p ≤ faultCount good, good (cyclicKing n p) = true := by
  apply Classical.byContradiction
  intro no
  have sub : (List.range (faultCount good + 1)).map (cyclicKing n) ⊆
      (List.finRange n).filter (fun s => !(good s)) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, ?_⟩
    have hp' := List.mem_range.mp hp
    cases hg : good (cyclicKing n p) with
    | false => rfl
    | true => exact False.elim (no ⟨p, by omega, hg⟩)
  have bound := (first_kings_distinct (n := n) budget lt).length_le_of_subset sub
  simp only [List.length_map, List.length_range, ← List.countP_eq_length_filter] at bound
  change faultCount good + 1 ≤ faultCount good at bound
  omega

structure LocalState (V : Type) where
  estimate : V
  decision : Option V
  deriving Repr, DecidableEq

abbrev State (n : Nat) (V : Type) := Vector (LocalState V) n

def initial (e : Execution n V) : State n V :=
  Vector.ofFn fun q => ⟨e.input q, none⟩

/-- One invocation of the reduction, followed by one simultaneous broadcast. -/
structure Phase (n : Nat) (V : Type) where
  quorum : QuorumReduction.Execution n V
  f : Nat
  king : Fin n
  thirdWire : Fin n → Fin n → ThirdReport V

def phase [NeZero n] (e : Execution n V) (f p : Nat) (s : State n V) : Phase n V :=
  let wires := e.ports p
  { quorum := { input := fun i => s[i].estimate, good := e.good, fallback := e.fallback,
                firstWire := wires.firstWire, secondWire := wires.secondWire }
    f := f, king := cyclicKing n p, thirdWire := wires.thirdWire }

/-- The information a receiver uses at the end of round three. -/
structure LocalView (V : Type) where
  plurality : V
  flags : Nat
  kingMessage : V
  deriving Repr, DecidableEq

def LocalView.adopt (a : LocalView V) (f : Nat) : V :=
  if f + 1 ≤ a.flags then a.plurality else a.kingMessage

def LocalView.event (a : LocalView V) (n f : Nat) : Option V :=
  if n - f ≤ a.flags then some (a.adopt f) else none

/-- The receiver updates its estimate every phase and fills its decision
register on the first threshold event. -/
def LocalView.advance (a : LocalView V) (n f : Nat) (previous : Option V) : LocalState V :=
  ⟨a.adopt f, previous.or (a.event n f)⟩

namespace Phase

variable (h : Phase n V)

abbrev firstRow := QuorumReduction.firstRow h.quorum

variable [DecidableEq V]

abbrev candidate := QuorumReduction.candidate h.quorum h.f
abbrev secondRow := QuorumReduction.secondRow h.quorum h.f
abbrev vote := QuorumReduction.vote h.quorum h.f
abbrev plurality := QuorumReduction.plurality h.quorum h.f

def proposal (s : Fin n) : V := (h.plurality s).getD h.quorum.fallback

/-- The honest broadcast is determined before any third-round port is read. -/
def broadcast (s : Fin n) : ThirdReport V :=
  ⟨some (h.vote s), if s = h.king then some (h.proposal s) else none⟩

def thirdRow (q s : Fin n) : ThirdReport V :=
  if s = q ∨ h.quorum.good s then h.broadcast s else h.thirdWire q s

def flag (q s : Fin n) : Bool := ((h.thirdRow q s).flag).getD false

def flagCount (q : Fin n) : Nat := (List.finRange n).countP (h.flag q)

def kingMessage (q : Fin n) : V := ((h.thirdRow q h.king).proposal).getD h.quorum.fallback

def view (q : Fin n) : LocalView V := ⟨h.proposal q, h.flagCount q, h.kingMessage q⟩

def nextValue (q : Fin n) : V := (h.view q).adopt h.f

/-- A threshold event in this phase, including at a process already decided. -/
def event (q : Fin n) : Option V := (h.view q).event n h.f

theorem broadcast_independent (wire : Fin n → Fin n → ThirdReport V) (s : Fin n) :
    ({ h with thirdWire := wire } : Phase n V).broadcast s = h.broadcast s := rfl

theorem flag_of_good (q s : Fin n) (hs : h.quorum.good s = true) :
    h.flag q s = h.vote s := by
  simp [flag, thirdRow, broadcast, hs]

theorem kingMessage_of_good (q : Fin n) (hk : h.quorum.good h.king = true) :
    h.kingMessage q = h.proposal h.king := by
  simp [kingMessage, thirdRow, broadcast, hk]

theorem event_eq_some (q : Fin n) (v : V) :
    h.event q = some v ↔ n - h.f ≤ h.flagCount q ∧ h.nextValue q = v := by
  change (if n - h.f ≤ h.flagCount q then some (h.nextValue q) else none) = some v ↔ _
  split <;> simp [*]

/-- Count the true broadcasts that every honest receiver must see. -/
def honestTrue : Nat := (List.finRange n).countP fun s => h.quorum.good s && h.vote s

theorem flagCount_bounds (q : Fin n) :
    h.honestTrue ≤ h.flagCount q ∧ h.flagCount q ≤ h.honestTrue + faultCount h.quorum.good := by
  constructor
  · apply List.countP_mono_left
    intro s _ hs
    obtain ⟨good, voted⟩ := Bool.and_eq_true_iff.mp hs
    exact (h.flag_of_good q s good).trans voted
  · have upper (ids : List (Fin n)) : ids.countP (h.flag q) ≤
        ids.countP (fun s => h.quorum.good s && h.vote s) +
        ids.countP (fun s => !(h.quorum.good s)) := by
      induction ids with
      | nil => simp
      | cons s ids ih =>
        cases hg : h.quorum.good s with
        | false => cases hb : h.flag q s <;> simp [hg, hb] <;> omega
        | true => cases hv : h.vote s <;> simp [hg, h.flag_of_good q s hg, hv] <;> omega
    exact upper _

theorem good_voter_of_flags (budget : faultCount h.quorum.good ≤ h.f) (q : Fin n)
    (retain : h.f + 1 ≤ h.flagCount q) : ∃ s, h.quorum.good s = true ∧ h.vote s = true := by
  have upper := (h.flagCount_bounds q).2
  have pos : 0 < h.honestTrue := by omega
  obtain ⟨s, _, hs⟩ := List.countP_pos_iff.mp pos
  exact ⟨s, Bool.and_eq_true_iff.mp hs⟩

/-- At the higher threshold at least `n - f - d` good senders voted true.
They carry every receiver over the lower threshold. -/
theorem strong_flags (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    (q : Fin n) (strong : n - h.f ≤ h.flagCount q) :
    n - h.f - faultCount h.quorum.good ≤ h.honestTrue ∧
      h.f + 1 ≤ h.honestTrue ∧ ∀ r, h.f + 1 ≤ h.flagCount r := by
  have upper := (h.flagCount_bounds q).2
  have enough : h.f + 1 ≤ h.honestTrue := by omega
  exact ⟨by omega, enough, fun r => Nat.le_trans enough (h.flagCount_bounds r).1⟩

private theorem common_plurality (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    (q : Fin n) (retain : h.f + 1 ≤ h.flagCount q) :
    ∃ v, ∀ r, h.plurality r = some v := by
  obtain ⟨s, hs, hv⟩ := h.good_voter_of_flags budget q retain
  obtain ⟨v, _, all⟩ := QuorumReduction.plurality_of_true_voter h.quorum h.f size budget s q hs hv
  exact ⟨v, all⟩

theorem honest_king_aligns (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    (hk : h.quorum.good h.king = true) (q : Fin n) : h.nextValue q = h.proposal h.king := by
  change (if h.f + 1 ≤ h.flagCount q then h.proposal q else h.kingMessage q) = _
  split
  · rename_i retain
    obtain ⟨v, all⟩ := h.common_plurality size budget q retain
    simp [proposal, all]
  · exact h.kingMessage_of_good q hk

/-- One local event fixes every good receiver's new estimate in this phase,
even when the king sends different proposals to different receivers. -/
theorem event_aligns (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    {q : Fin n} {v : V} (emitted : h.event q = some v) (r : Fin n) : h.nextValue r = v := by
  obtain ⟨strong, adopted⟩ := (h.event_eq_some q v).mp emitted
  have retain := (h.strong_flags size budget q strong).2.2
  obtain ⟨w, all⟩ := h.common_plurality size budget q (retain q)
  have kept (s : Fin n) : h.nextValue s = w := by
    change (if h.f + 1 ≤ h.flagCount s then h.proposal s else h.kingMessage s) = w
    simp [retain s, proposal, all]
  exact (kept r).trans ((kept q).symm.trans adopted)

/-- From unanimous honest estimates every good receiver casts a true vote,
finds that same plurality, adopts it, and records a threshold event. -/
theorem unanimous (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    (v : V) (same : ∀ s, h.quorum.good s = true → h.quorum.input s = v)
    (q : Fin n) (hq : h.quorum.good q = true) :
    h.vote q = true ∧ h.plurality q = some v ∧ n - h.f ≤ h.flagCount q ∧
      h.nextValue q = v ∧ h.event q = some v := by
  have both := QuorumReduction.unanimous_vote_plurality h.quorum h.f size budget v same
  have missing : (List.finRange n).countP (fun s => decide (¬ h.flag q s = true)) ≤
      faultCount h.quorum.good := by
    apply List.countP_mono_left
    intro s _ hs
    cases hg : h.quorum.good s with
    | false => rfl
    | true => simp [h.flag_of_good q s hg, (both s hg).1] at hs
  have total := List.length_eq_countP_add_countP (h.flag q) (l := List.finRange n)
  rw [List.length_finRange] at total
  change n = h.flagCount q + _ at total
  have strong : n - h.f ≤ h.flagCount q := by omega
  have retain : h.f + 1 ≤ h.flagCount q := by omega
  have adopted : h.nextValue q = v := by
    change (if h.f + 1 ≤ h.flagCount q then h.proposal q else h.kingMessage q) = v
    simp [retain, proposal, (both q hq).2]
  exact ⟨(both q hq).1, (both q hq).2, strong, adopted, (h.event_eq_some q v).mpr ⟨strong, adopted⟩⟩

end Phase

variable [NeZero n] [DecidableEq V]

/-- Advance all registers once. The vector stores the completed phase, so
later phases can read the resulting estimates directly. -/
def step (e : Execution n V) (f p : Nat) (s : State n V) : State n V :=
  let h := phase e f p s
  Vector.ofFn fun q => (h.view q).advance n f s[q].decision

/-- State after `p` completed phases, at the start of phase `p`. -/
def run (e : Execution n V) (f : Nat) : Nat → State n V
  | 0 => initial e
  | p+1 => step e f p (run e f p)

def phaseAt (e : Execution n V) (f p : Nat) : Phase n V := phase e f p (run e f p)

/-- Latched local decision after `t` completed physical rounds. Only the end
of the third round of a phase can change this register. -/
def decision (e : Execution n V) (f t : Nat) (q : Fin n) : Option V :=
  (run e f (t / 3))[q].decision

theorem run_estimate_succ (e : Execution n V) (f p : Nat) (q : Fin n) :
    (run e f (p+1))[q].estimate = (phaseAt e f p).nextValue q := by
  simp [run, step, LocalView.advance, phaseAt, Phase.nextValue, phase]

theorem run_decision_succ (e : Execution n V) (f p : Nat) (q : Fin n) :
    (run e f (p+1))[q].decision =
      (run e f p)[q].decision.or ((phaseAt e f p).event q) := by
  simp [run, step, LocalView.advance, phaseAt, Phase.event, phase]

private theorem run_none_iff (e : Execution n V) (f p : Nat) (q : Fin n) :
    (run e f p)[q].decision = none ↔ ∀ k < p, (phaseAt e f k).event q = none := by
  induction p with
  | zero => simp [run, initial]
  | succ p ih =>
    rw [run_decision_succ, Option.or_eq_none_iff, ih]
    constructor
    · rintro ⟨before, last⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with earlier | rfl
      · exact before k earlier
      · exact last
    · intro all
      exact ⟨fun k hk => all k (by omega), all p (by omega)⟩

/-- A decision observed after `t` rounds comes from the first local event
among the phases completed by that time. -/
theorem first_event_of_decision (e : Execution n V) (f t : Nat) (q : Fin n) (v : V)
    (seen : decision e f t q = some v) :
    ∃ k < t / 3, (phaseAt e f k).event q = some v ∧ ∀ j < k, (phaseAt e f j).event q = none := by
  have first (p : Nat) (latched : (run e f p)[q].decision = some v) :
      ∃ k < p, (phaseAt e f k).event q = some v ∧ ∀ j < k, (phaseAt e f j).event q = none := by
    induction p with
    | zero => simp [run, initial] at latched
    | succ p ih =>
      rw [run_decision_succ] at latched
      cases old : (run e f p)[q].decision with
      | none => exact ⟨p, by omega, by simpa only [old, Option.none_or] using latched,
          (run_none_iff e f p q).mp old⟩
      | some w =>
        have eq : w = v := by simpa only [old, Option.some_or, Option.some.injEq] using latched
        obtain ⟨k, hk, event, earlier⟩ := ih (eq ▸ old)
        exact ⟨k, by omega, event, earlier⟩
  exact first _ seen

private theorem latch_persists (e : Execution n V) (f : Nat) {p z : Nat} {q : Fin n} {v : V}
    (later : p ≤ z) (seen : (run e f p)[q].decision = some v) :
    (run e f z)[q].decision = some v := by
  induction later with
  | refl => exact seen
  | step _ ih => rw [run_decision_succ, ih seen, Option.some_or]

theorem decision_permanent (e : Execution n V) (f : Nat) {t u : Nat} {q : Fin n} {v : V}
    (later : t ≤ u) (seen : decision e f t q = some v) : decision e f u q = some v :=
  latch_persists e f (Nat.div_le_div_right later) seen

/-- Once a good process has decided, all good estimates at that boundary
coincide with its register. Unanimous phases preserve this invariant. -/
theorem estimates_of_decision (e : Execution n V) {f : Nat} (size : 3*f < n)
    (budget : faultCount e.good ≤ f) (p : Nat) {q : Fin n} {v : V} (_hq : e.good q = true)
    (seen : (run e f p)[q].decision = some v) :
    ∀ r, e.good r = true → (run e f p)[r].estimate = v := by
  induction p with
  | zero => simp [run, initial] at seen
  | succ p ih =>
    rw [run_decision_succ] at seen
    cases old : (run e f p)[q].decision with
    | none =>
      have event : (phaseAt e f p).event q = some v := by simpa only [old, Option.none_or] using seen
      intro r _
      rw [run_estimate_succ]
      exact (phaseAt e f p).event_aligns size budget event r
    | some w =>
      have eq : w = v := by simpa only [old, Option.some_or, Option.some.injEq] using seen
      have same := ih (eq ▸ old)
      intro r hr
      rw [run_estimate_succ]
      obtain ⟨_, _, _, adopted, _⟩ := (phaseAt e f p).unanimous size budget v same r hr
      exact adopted

/-- Good decisions agree even when the two observation times differ. -/
theorem agreement (e : Execution n V) {f : Nat} (size : 3*f < n) (budget : faultCount e.good ≤ f)
    {q r : Fin n} (hq : e.good q = true) (hr : e.good r = true) {t u : Nat} {v w : V}
    (left : decision e f t q = some v) (right : decision e f u r = some w) : v = w := by
  let p := max (t / 3) (u / 3)
  have l := latch_persists e f (show t / 3 ≤ p from Nat.le_max_left ..) left
  have r' := latch_persists e f (show u / 3 ≤ p from Nat.le_max_right ..) right
  exact (estimates_of_decision e size budget p hq l q hq).symm.trans
    (estimates_of_decision e size budget p hr r' q hq)

/-- On an actual run a unanimous phase leaves the value in every good
decision register, including registers that were already set. -/
theorem decided_after_unanimous (e : Execution n V) {f : Nat} (size : 3*f < n)
    (budget : faultCount e.good ≤ f) (p : Nat) (v : V)
    (same : ∀ s, e.good s = true → (run e f p)[s].estimate = v) (q : Fin n) (hq : e.good q = true) :
    (run e f (p+1))[q].decision = some v := by
  obtain ⟨_, _, _, _, event⟩ := (phaseAt e f p).unanimous size budget v same q hq
  rw [run_decision_succ, event]
  cases old : (run e f p)[q].decision with
  | none => rfl
  | some w =>
    have eq := (estimates_of_decision e size budget p hq old q hq).symm.trans (same q hq)
    simp [eq]

theorem honest_unanimity (e : Execution n V) {f : Nat} (size : 3*f < n)
    (budget : faultCount e.good ≤ f) (v : V) (same : ∀ s, e.good s = true → e.input s = v)
    (q : Fin n) (hq : e.good q = true) (t : Nat) (ht : 3 ≤ t) : decision e f t q = some v := by
  have start (s : Fin n) (hs : e.good s = true) : (run e f 0)[s].estimate = v := by
    simpa [run, initial] using same s hs
  have first := decided_after_unanimous e size budget 0 v start q hq
  exact decision_permanent e f (t := 3) ht first

theorem validity (e : Execution n V) {f : Nat} (size : 3*f < n) (budget : faultCount e.good ≤ f)
    (v : V) (same : ∀ s, e.good s = true → e.input s = v) {q : Fin n} (hq : e.good q = true)
    {t : Nat} {w : V} (seen : decision e f t q = some w) : w = v :=
  agreement e size budget hq hq seen (honest_unanimity e size budget v same q hq 3 (by decide))

/-- By phase `d` a good king has aligned the estimates. The following phase
decides unanimously, so every good process has decided by round `3*(d+2)`.
Here `d` counts the actual faulty identities. -/
theorem early_decision (e : Execution n V) {f : Nat} (size : 3*f < n) (budget : faultCount e.good ≤ f) :
    ∃ v, (∀ q, e.good q = true → ∀ t ≥ 3*(faultCount e.good + 2), decision e f t q = some v) ∧
      (∀ q, e.good q = true → ∀ t w, decision e f t q = some w → w = v) := by
  obtain ⟨p, hp, hk⟩ := first_good_king e.good budget (by omega)
  let h := phaseAt e f p
  let v := h.proposal h.king
  have same (q : Fin n) (_ : e.good q = true) : (run e f (p+1))[q].estimate = v := by
    rw [run_estimate_succ]
    exact h.honest_king_aligns size budget hk q
  have doneBy (q : Fin n) (hq : e.good q = true) (t : Nat) (ht : 3*(faultCount e.good + 2) ≤ t) :
      decision e f t q = some v :=
    latch_persists e f (show p + 1 + 1 ≤ t / 3 by omega)
      (decided_after_unanimous e size budget (p+1) v same q hq)
  exact ⟨v, doneBy, fun q hq _ _ seen =>
    agreement e size budget hq hq seen (doneBy q hq _ (Nat.le_refl _))⟩

theorem positive_fault_bound (e : Execution n V) {f : Nat} (size : 3*f < n)
    (budget : faultCount e.good ≤ f) (positive : 1 ≤ faultCount e.good) :
    ∃ v, ∀ q, e.good q = true → ∀ t ≥ 9*faultCount e.good, decision e f t q = some v := by
  obtain ⟨v, doneBy, _⟩ := early_decision e size budget
  exact ⟨v, fun q hq t ht => doneBy q hq t (by omega)⟩

theorem fault_free_bound (e : Execution n V) {f : Nat} (size : 3*f < n) (zero : faultCount e.good = 0) :
    ∃ v, ∀ q, e.good q = true → ∀ t ≥ 6, decision e f t q = some v := by
  obtain ⟨v, doneBy, _⟩ := early_decision e size (by omega)
  exact ⟨v, fun q hq t ht => doneBy q hq t (by omega)⟩

end DistributedAlgorithms.ByzantineEarly

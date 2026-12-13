import DistributedAlgorithms.IOA.AsyncCrashApproximationWait
import DistributedAlgorithms.IOA.AsyncCrashApproximationRanks
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Crash-only asynchronous approximate agreement

The untrimmed median of the first quorum establishes a common initial
range. Subsequent rounds average every `f`-th order statistic. A receiver's
initial view suffices to choose its own stopping round. Its last broadcast
then stands in for all later rounds, even if the sender stops.
-/

namespace DistributedAlgorithms.IOA.CrashApproximation

open AsyncApproxAgreement
open SharedMemory.ReadWriteWaitFree (Cofinal)

noncomputable section

attribute [local instance] Classical.propDecidable

variable {n f : ℕ}

structure Protocol (n f : ℕ) where
  net : Network n
  resilient : 3*f < n
  input : Fin n → ℝ
  tolerance : ℝ
  positive : 0 < tolerance

namespace Protocol

variable (P : Protocol n f)

include P in
theorem quorum_pos : 0 < n-f := by have := P.resilient; omega

include P in
theorem quorum_gap : 2*f < n-f := by have := P.resilient; omega

include P in
theorem quorum_population : n ≤ (n-f) + f := by have := P.resilient; omega

def initial : Network.Frame n where
  time q := P.net.next q 0
  value := P.input

def initView (q : Fin n) : View n (n-f) := P.net.view P.initial q f

/-- Positive fault budgets use the actual sample count. With no omissions
every receiver averages the same full view, so a factor of two also holds. -/
def factor (m f : ℕ) : ℝ :=
  if f = 0 then 2 else (((m-1)/f + 1 : ℕ) : ℝ)

include P in
theorem factor_gt_one : 1 < factor (n-f) f := by
  by_cases h : f = 0
  · simp [factor, h]
  · have hf : 0 < f := Nat.pos_of_ne_zero h
    have hg := P.quorum_gap
    have hdiv := (Nat.le_div_iff_mul_le hf).2
      (show 1 * f ≤ n-f-1 by omega)
    have : 1 < (n-f-1)/f+1 := by omega
    simp only [factor, ite_eq_right h]
    exact_mod_cast this

def initWidth (q : Fin n) : ℝ := (P.initView q).width P.quorum_pos

private theorem deadline_exists (q : Fin n) :
    ∃ k : ℕ, P.initWidth q ≤ P.tolerance * (factor (n-f) f)^k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (P.initWidth q / P.tolerance) P.factor_gt_one
  exact ⟨k, by
    have h := (div_lt_iff₀ P.positive).mp hk
    simpa only [mul_comm] using h.le⟩

def deadline (q : Fin n) : ℕ := Nat.find (P.deadline_exists q)

theorem deadline_spec (q : Fin n) :
    P.initWidth q ≤ P.tolerance * (factor (n-f) f)^(P.deadline q) :=
  Nat.find_spec (P.deadline_exists q)

/-- Round zero broadcasts the input. A missing time means that no
broadcast for the stage exists. The value of such a slot is unobservable. -/
def frame : ℕ → Network.Frame n
  | 0 => P.initial
  | r+1 =>
    let last := frame r
    { time := fun q =>
        if r ≤ P.deadline q then P.net.close last q f else last.time q
      value := fun q =>
        if r ≤ P.deadline q then
          let view := P.net.view last q f
          if r = 0 then lowerMedian P.quorum_pos view.value else approximate f P.quorum_pos view.value
        else last.value q }

theorem frame_time_update {q : Fin n} {r : ℕ} (active : r ≤ P.deadline q) :
    (P.frame (r+1)).time q = P.net.close (P.frame r) q f := by
  simp [frame, active]

theorem frame_value_init (q : Fin n) :
    (P.frame 1).value q = lowerMedian P.quorum_pos (P.initView q).value := by
  simp [frame, initView]

theorem frame_value_update {q : Fin n} {r : ℕ} (pos : 0 < r)
    (active : r ≤ P.deadline q) :
    (P.frame (r+1)).value q = approximate f P.quorum_pos (P.net.view (P.frame r) q f).value := by
  simp [frame, active, Nat.ne_of_gt pos]

theorem frame_hold {q : Fin n} {r : ℕ} (terminal : P.deadline q < r) :
    (P.frame (r+1)).time q = (P.frame r).time q ∧
    (P.frame (r+1)).value q = (P.frame r).value q := by
  simp [frame, Nat.not_le_of_lt terminal]

def terminalTime (q : Fin n) : Option ℕ := (P.frame (P.deadline q + 1)).time q

def decision (q : Fin n) : ℝ := (P.frame (P.deadline q + 1)).value q

/-- The actor emits exactly one decision, at its terminal broadcast. -/
def output (q : Fin n) (t : ℕ) : Option ℝ :=
  if P.terminalTime q = some t then some (P.decision q) else none

theorem keep_terminal (q : Fin n) {r : ℕ} (hr : P.deadline q + 1 ≤ r) :
    (P.frame r).time q = P.terminalTime q ∧ (P.frame r).value q = P.decision q := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    exact ⟨(P.frame_hold (by omega)).1.trans ih.1, (P.frame_hold (by omega)).2.trans ih.2⟩

theorem broadcast_provenance {q : Fin n} {r t : ℕ}
    (send : (P.frame r).time q = some t) :
    P.net.actor t = q ∧ (t : WithTop ℕ) < P.net.cutoff q := by
  induction r with
  | zero => exact (P.net.next_spec send).2
  | succ r ih =>
    by_cases active : r ≤ P.deadline q
    · rw [P.frame_time_update active] at send
      exact ⟨(P.net.close_spec send).1, (P.net.close_spec send).2.1⟩
    · rw [(P.frame_hold (Nat.lt_of_not_ge active)).1] at send
      exact ih send

theorem round_ready {q : Fin n} {r : ℕ}
    (active : r ≤ P.deadline q) (sent : ((P.frame (r+1)).time q).isSome) :
    P.net.Ready (P.frame r) q f := by
  rw [P.frame_time_update active] at sent
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp sent
  exact P.net.close_ready h

theorem live_rounds (S : Finset (Fin n)) (quorum : n-f ≤ S.card)
    (live : ∀ p ∈ S, P.net.cutoff p = ⊤)
    (fair : ∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p)
    (r : ℕ) {q : Fin n} (hq : P.net.cutoff q = ⊤) :
    ((P.frame r).time q).isSome := by
  induction r generalizing q with
  | zero => exact P.net.next_exists hq (fair q hq) 0
  | succ r ih =>
    by_cases active : r ≤ P.deadline q
    · rw [P.frame_time_update active]
      exact P.net.close_progress hq (fair q hq) (ih hq)
        (P.net.ready_of_quorum _ q S quorum fun p hp => ih (live p hp))
    · rw [(P.frame_hold (Nat.lt_of_not_ge active)).1]
      exact ih hq

theorem terminates (budget : (Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤).card ≤ f)
    (fair : ∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p)
    {q : Fin n} (live : P.net.cutoff q = ⊤) :
    ∃ t, P.output q t = some (P.decision q) := by
  classical
  let stopped := Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤
  let S := Finset.univ \ stopped
  have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ stopped)
  change S.card + stopped.card = _ at split
  simp only [Finset.card_univ, Fintype.card_fin] at split
  change stopped.card ≤ f at budget
  have enough : n-f ≤ S.card := by omega
  have survivors : ∀ p ∈ S, P.net.cutoff p = ⊤ := by
    intro p hp
    simpa [stopped] using (Finset.mem_sdiff.mp hp).2
  have existsTime := P.live_rounds S enough survivors
    fair (P.deadline q + 1) live
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp existsTime
  exact ⟨t, ite_eq_left ht⟩


/-- Only values actually broadcast in the indicated stage belong to its hull. -/
def Hull (r : ℕ) (lo hi : ℝ) : Prop :=
  ∀ p, ((P.frame r).time p).isSome →
    lo ≤ (P.frame r).value p ∧ (P.frame r).value p ≤ hi

theorem view_in_hull {q : Fin n} {r : ℕ} {lo hi : ℝ}
    (box : P.Hull r lo hi) (ready : P.net.Ready (P.frame r) q f) (i : Fin (n-f)) :
    lo ≤ (P.net.view (P.frame r) q f).value i ∧
      (P.net.view (P.frame r) q f).value i ≤ hi := by
  obtain ⟨sent, equals⟩ := P.net.ready_provenance ready i
  rw [equals]
  exact box _ sent

theorem view_consistent {q : Fin n} {r : ℕ} (ready : P.net.Ready (P.frame r) q f) :
    (P.net.view (P.frame r) q f).Consistent ∅ (P.frame r).value :=
  fun i _ => (P.net.ready_provenance ready i).2

theorem hull_step {r : ℕ} {lo hi : ℝ} (box : P.Hull r lo hi) :
    P.Hull (r+1) lo hi := by
  intro q sent
  by_cases active : r ≤ P.deadline q
  · have ready := P.round_ready active sent
    cases r with
    | zero =>
      rw [P.frame_value_init]
      exact lowerMedian_bounds P.quorum_pos _ (P.view_in_hull (q := q) (r := 0) box ready)
    | succ r =>
      rw [P.frame_value_update (Nat.succ_pos _) active]
      exact approximate_bounds f P.quorum_pos _ (P.view_in_hull box ready)
  · obtain ⟨ht, hv⟩ := P.frame_hold (Nat.lt_of_not_ge active)
    rw [ht] at sent
    rw [hv]
    exact box q sent

theorem hull_later {r s : ℕ} {lo hi : ℝ} (hrs : r ≤ s) (box : P.Hull r lo hi) :
    P.Hull s lo hi := by
  induction s, hrs using Nat.le_induction with
  | base => exact box
  | succ _ _ ih => exact P.hull_step ih

theorem valid {q : Fin n} {t : ℕ} {v lo hi : ℝ}
    (bounds : ∀ p, lo ≤ P.input p ∧ P.input p ≤ hi) (out : P.output q t = some v) :
    lo ≤ v ∧ v ≤ hi := by
  classical
  unfold output at out
  split at out
  · rename_i ht
    obtain rfl := Option.some.inj out
    apply P.hull_later (Nat.zero_le _) (fun p _ => bounds p) q
    simp [terminalTime] at ht
    simp [ht]
  · contradiction

/-- A completed initialization quorum bounds every estimate that has
completed initialization, even for processes that later stop. -/
theorem initial_hull {q : Fin n} (ready : P.net.Ready P.initial q f) :
    P.Hull 1 ((P.initView q).lower P.quorum_pos) ((P.initView q).upper P.quorum_pos) := by
  intro p sent
  have hp := P.round_ready (q := p) (r := 0) (Nat.zero_le _) sent
  rw [P.frame_value_init]
  exact lowerMedian_in_cross_view _ _ P.quorum_gap
    (P.view_consistent (r := 0) hp) (P.view_consistent (r := 0) ready) P.quorum_population

/-- Diameter of the set of actual broadcasts at one stage. The bound is
vacuous if no pair of broadcasts exists. -/
def Diameter (r : ℕ) (d : ℝ) : Prop :=
  ∀ p q, ((P.frame r).time p).isSome → ((P.frame r).time q).isSome →
    |(P.frame r).value p - (P.frame r).value q| ≤ d

theorem diameter_of_hull {r : ℕ} {lo hi : ℝ} (box : P.Hull r lo hi) :
    P.Diameter r (hi-lo) := by
  intro p q hp hq
  apply abs_le.mpr
  obtain ⟨pl, pu⟩ := box p hp
  obtain ⟨ql, qu⟩ := box q hq
  constructor <;> linarith

private def senders (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => ((P.frame r).time p).isSome

private theorem mem_senders {r : ℕ} {p : Fin n} :
    p ∈ P.senders r ↔ ((P.frame r).time p).isSome := by simp [senders]

private theorem hull_of_diameter {r : ℕ} {d : ℝ} (diam : P.Diameter r d)
    (hasSent : (P.senders r).Nonempty) :
    ∃ lo hi, P.Hull r lo hi ∧ hi-lo ≤ d := by
  obtain ⟨a, ha, amin⟩ := Finset.exists_min_image (P.senders r) (P.frame r).value hasSent
  obtain ⟨b, hb, bmax⟩ := Finset.exists_max_image (P.senders r) (P.frame r).value hasSent
  refine ⟨(P.frame r).value a, (P.frame r).value b, ?_, ?_⟩
  · intro p hp
    exact ⟨amin p (P.mem_senders.mpr hp), bmax p (P.mem_senders.mpr hp)⟩
  · exact (abs_le.mp (diam b a (P.mem_senders.mp hb) (P.mem_senders.mp ha))).2

/-- §21.6, Lemma 21.11. The contraction requires only that the two
broadcasts are ordinary updates. Earlier terminal broadcasts may supply
inputs to either update. -/
theorem contraction {r : ℕ} {d : ℝ} (hr : 0 < r) (diam : P.Diameter r d)
    {p q : Fin n} (ap : r ≤ P.deadline p) (aq : r ≤ P.deadline q)
    (hp : ((P.frame (r+1)).time p).isSome) (hq : ((P.frame (r+1)).time q).isSome) :
    |(P.frame (r+1)).value p - (P.frame (r+1)).value q| ≤ d / factor (n-f) f := by
  have pr := P.round_ready ap hp
  have qr := P.round_ready aq hq
  have hsome := (P.net.ready_provenance pr ⟨0, P.quorum_pos⟩).1
  obtain ⟨lo, hi, box, width⟩ :=
    P.hull_of_diameter diam ⟨_, P.mem_senders.mpr hsome⟩
  rw [P.frame_value_update hr ap, P.frame_value_update hr aq]
  apply le_trans _ (div_le_div_of_nonneg_right width (le_of_lt (by linarith [P.factor_gt_one])))
  by_cases hf : f = 0
  · subst f
    have identical := no_fault_approximate_eq _ _ P.quorum_pos
      (P.view_consistent pr) (P.view_consistent qr) (by simp)
    rw [identical, sub_self, abs_zero]
    exact div_nonneg (sub_nonneg.mpr
      ((P.view_in_hull box pr ⟨0, P.quorum_pos⟩).1.trans
        (P.view_in_hull box pr ⟨0, P.quorum_pos⟩).2))
      (le_of_lt (by linarith [P.factor_gt_one]))
  · have dir := approximate_sub_le_of_bounds _ _ f P.quorum_pos
      (Nat.pos_of_ne_zero hf) (P.view_consistent pr) (P.view_consistent qr)
      P.quorum_population (P.view_in_hull box pr) (P.view_in_hull box qr)
    have rev := approximate_sub_le_of_bounds _ _ f P.quorum_pos
      (Nat.pos_of_ne_zero hf) (P.view_consistent qr) (P.view_consistent pr)
      P.quorum_population (P.view_in_hull box qr) (P.view_in_hull box pr)
    simp only [factor, ite_eq_right hf]
    change |approximate f P.quorum_pos _ - approximate f P.quorum_pos _| ≤
      (hi-lo) / samples (n-f) f
    exact abs_le.mpr ⟨by linarith, dir⟩

theorem diameter_until_terminal (q : Fin n) (ready : P.net.Ready P.initial q f)
    (d : ℕ) (noEarlier : ∀ p, P.deadline p < d → P.terminalTime p = none) :
    P.Diameter (d+1) (P.initWidth q / (factor (n-f) f)^d) := by
  induction d with
  | zero =>
    simpa [initWidth, View.width] using P.diameter_of_hull (P.initial_hull ready)
  | succ d ih =>
    have prev := ih (fun p h => noEarlier p (by omega))
    intro p v hp hv
    have active (i : Fin n) (hi : ((P.frame (d+1+1)).time i).isSome) :
        d+1 ≤ P.deadline i := by
      by_contra! earlier
      rw [(P.keep_terminal i (show P.deadline i + 1 ≤ d+1+1 by omega)).1,
        noEarlier i earlier] at hi
      simp at hi
    simpa only [pow_succ, div_div] using
      P.contraction (Nat.succ_pos _) prev (active p hp) (active v hv) hp hv

theorem agreement {p q : Fin n} {tp tq : ℕ} {v w : ℝ}
    (hp : P.output p tp = some v) (hq : P.output q tq = some w) :
    |v-w| ≤ P.tolerance := by
  classical
  have observed {i : Fin n} {t : ℕ} {x : ℝ} (h : P.output i t = some x) :
      P.terminalTime i = some t ∧ P.decision i = x := by
    unfold output at h
    split at h
    · exact ⟨by assumption, Option.some.inj h⟩
    · contradiction
  obtain ⟨pt, pv⟩ := observed hp
  obtain ⟨qt, qv⟩ := observed hq
  have existsTerminal : ∃ d : ℕ, ∃ i : Fin n, P.deadline i = d ∧ (P.terminalTime i).isSome :=
    ⟨P.deadline p, p, rfl, by simp [pt]⟩
  let first := Nat.find existsTerminal
  obtain ⟨i, hi, it⟩ := Nat.find_spec existsTerminal
  change P.deadline i = first at hi
  have later {j : Fin n} (hj : (P.terminalTime j).isSome) : first ≤ P.deadline j :=
    Nat.find_min' existsTerminal ⟨j, rfl, hj⟩
  have initReady : P.net.Ready P.initial i f := by
    have times : ∀ r, ((P.frame (r+1)).time i).isSome → ((P.frame r).time i).isSome := by
      intro r h
      by_cases active : r ≤ P.deadline i
      · rw [P.frame_time_update active] at h
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨s, _, hs⟩ := (P.net.close_spec ht).2.2.1
        simp [hs]
      · rwa [(P.frame_hold (Nat.lt_of_not_ge active)).1] at h
    have atOne (k : ℕ) (hs : ((P.frame (k+1)).time i).isSome) :
        ((P.frame 1).time i).isSome := by
      induction k with
      | zero => exact hs
      | succ _ ih => exact ih (times _ hs)
    exact P.round_ready (q := i) (r := 0) (Nat.zero_le _) (atOne (P.deadline i) it)
  have diam := P.diameter_until_terminal i initReady first (by
    intro j hj
    cases he : P.terminalTime j with
    | none => rfl
    | some t =>
      exact False.elim (Nat.not_le_of_lt hj (later (by simp [he]))))
  have bound : P.initWidth i / (factor (n-f) f)^first ≤ P.tolerance := by
    apply (div_le_iff₀ (pow_pos (by linarith [P.factor_gt_one]) _)).mpr
    simpa only [hi] using P.deadline_spec i
  have sent : (P.senders (first+1)).Nonempty := ⟨i, P.mem_senders.mpr (by
    rw [← hi]
    exact it)⟩
  obtain ⟨lo, hi', box, width⟩ := P.hull_of_diameter diam sent
  have inBox {j : Fin n} {t : ℕ} (hj : P.terminalTime j = some t) :
      lo ≤ P.decision j ∧ P.decision j ≤ hi' :=
    P.hull_later (Nat.succ_le_succ (later (by simp [hj]))) box j (by
      change (P.terminalTime j).isSome
      simp [hj])
  obtain ⟨pl, pu⟩ := inBox pt
  obtain ⟨ql, qu⟩ := inBox qt
  rw [← pv, ← qv]
  have tight := width.trans bound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lynch §21.6 for `n > 3f`. Safety includes every decision in
the run. The stopping budget and actor fairness occur only in the
termination conjunct. -/
theorem solves_approximate_agreement :
    (∀ lo hi, (∀ p, lo ≤ P.input p ∧ P.input p ≤ hi) →
      ∀ q t v, P.output q t = some v → lo ≤ v ∧ v ≤ hi) ∧
    (∀ p q tp tq v w, P.output p tp = some v → P.output q tq = some w →
      |v-w| ≤ P.tolerance) ∧
    (∀ p tp tq v w, P.output p tp = some v → P.output p tq = some w →
      tp = tq ∧ v = w) ∧
    (∀ (_ : (Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤).card ≤ f),
      (∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p) →
      ∀ q, P.net.cutoff q = ⊤ → ∃ t, P.output q t = some (P.decision q)) := by
  refine ⟨fun _ _ bounds _ _ _ out => P.valid bounds out,
    fun _ _ _ _ _ _ hp hq => P.agreement hp hq, ?_,
    fun budget fair _ live => P.terminates budget fair live⟩
  intro p tp tq v w hp hq
  by_cases ht : P.terminalTime p = some tp
  · by_cases hu : P.terminalTime p = some tq
    · refine ⟨Option.some.inj (ht.symm.trans hu), ?_⟩
      simp only [output, ite_eq_left ht] at hp
      simp only [output, ite_eq_left hu] at hq
      exact Option.some.inj (hp.symm.trans hq)
    · simp [output, hu] at hq
  · simp [output, ht] at hp

end Protocol
end
end DistributedAlgorithms.IOA.CrashApproximation

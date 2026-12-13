import DistributedAlgorithms.IOA.AsyncCrashApproximationWait
import DistributedAlgorithms.IOA.AsyncCrashMajorityApproximationRanks
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! # Approximate agreement with a strict majority

Each broadcast carries an estimate in the open unit interval centered at zero.
A process waits for the first quorum of distinct senders and then broadcasts
the midpoint of its observed range. A local interval certifies decision in
the original real scale. Processes continue serving later rounds after output.
-/

namespace DistributedAlgorithms.IOA.CrashMajorityApproximation

open CrashApproximation
open SharedMemory.ReadWriteWaitFree (Cofinal)

noncomputable section

variable {n f : ℕ}

private abbrev scale := orderIsoIooNegOneOne ℝ

structure Protocol (n f : ℕ) where
  net : Network n
  majority : 2 * f < n
  input : Fin n → ℝ
  tolerance : ℝ
  positive : 0 < tolerance

namespace Protocol

variable (P : Protocol n f)

include P in
theorem quorum_pos : 0 < n - f := by have := P.majority; omega

/-- Estimates of absent packets are unused. The next send, when it exists,
occurs only after the actor receives its quorum for the current round. -/
def frame : ℕ → Network.Frame n
  | 0 => ⟨fun q => P.net.next q 0, fun q => (scale (P.input q)).val⟩
  | r + 1 =>
    let s := frame r
    ⟨fun q => P.net.close s q f,
      fun q => midpoint P.quorum_pos (P.net.view s q f).value⟩

theorem broadcast_provenance {q : Fin n} {r t : ℕ}
    (sent : (P.frame r).time q = some t) :
    P.net.actor t = q ∧ (t : WithTop ℕ) < P.net.cutoff q := by
  cases r with
  | zero => exact (P.net.next_spec sent).2
  | succ r => exact ⟨(P.net.close_spec sent).1, (P.net.close_spec sent).2.1⟩

/-- All earlier local rounds have already sent when an actor broadcasts. -/
theorem earlier_broadcast {q : Fin n} {r s t : ℕ} (order : r < s)
    (sent : (P.frame s).time q = some t) :
    ∃ u < t, (P.frame r).time q = some u := by
  induction s generalizing t with
  | zero => omega
  | succ s ih =>
    obtain ⟨u, hut, hu⟩ := (P.net.close_spec sent).2.2.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ order) with he | hl
    · exact ⟨u, hut, he ▸ hu⟩
    · obtain ⟨v, hvu, hv⟩ := ih hl hu
      exact ⟨v, hvu.trans hut, hv⟩

private theorem ready {q : Fin n} {r : ℕ} (sent : ((P.frame (r + 1)).time q).isSome) :
    P.net.Ready (P.frame r) q f := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp sent
  exact P.net.close_ready h

private theorem live_rounds (S : Finset (Fin n)) (quorum : n - f ≤ S.card)
    (live : ∀ p ∈ S, P.net.cutoff p = ⊤)
    (fair : ∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p)
    (r : ℕ) {q : Fin n} (hq : P.net.cutoff q = ⊤) :
    ((P.frame r).time q).isSome := by
  induction r generalizing q with
  | zero => exact P.net.next_exists hq (fair q hq) 0
  | succ r ih =>
    exact P.net.close_progress hq (fair q hq) (ih hq)
      (P.net.ready_of_quorum _ q S quorum fun p hp => ih (live p hp))

/-- The hull contains only estimates that were actually broadcast. -/
def Hull (r : ℕ) (lo hi : ℝ) : Prop :=
  ∀ q, ((P.frame r).time q).isSome → lo ≤ (P.frame r).value q ∧ (P.frame r).value q ≤ hi

private theorem view_in_hull {q : Fin n} {r : ℕ} {lo hi : ℝ}
    (box : P.Hull r lo hi) (ready : P.net.Ready (P.frame r) q f) (i : Fin (n - f)) :
    lo ≤ (P.net.view (P.frame r) q f).value i ∧
      (P.net.view (P.frame r) q f).value i ≤ hi := by
  obtain ⟨sent, equals⟩ := P.net.ready_provenance ready i
  rw [equals]
  exact box _ sent

theorem hull_step {r : ℕ} {lo hi : ℝ} (box : P.Hull r lo hi) : P.Hull (r + 1) lo hi :=
  fun _ sent => midpoint_bounds P.quorum_pos _ (P.view_in_hull box (P.ready sent))

theorem hull_later {r s : ℕ} {lo hi : ℝ} (hrs : r ≤ s) (box : P.Hull r lo hi) :
    P.Hull s lo hi := by
  induction s, hrs using Nat.le_induction with
  | base => exact box
  | succ _ _ ih => exact P.hull_step ih

/-- Global diameter is bounded independently of the participants' real inputs. -/
def radius (r : ℕ) : ℝ := 2 * (1 / 2) ^ r

theorem radius_nonneg (r : ℕ) : 0 ≤ radius r := by unfold radius; positivity

def Diameter (r : ℕ) : Prop :=
  ∀ p q, ((P.frame r).time p).isSome → ((P.frame r).time q).isSome →
    (P.frame r).value p - (P.frame r).value q ≤ radius r

private theorem view_consistent {q : Fin n} {r : ℕ} (ready : P.net.Ready (P.frame r) q f) :
    (P.net.view (P.frame r) q f).Consistent ∅ (P.frame r).value :=
  fun i _ => (P.net.ready_provenance ready i).2

private theorem hull_of_diameter {r : ℕ} (diam : P.Diameter r)
    (present : ∃ p, ((P.frame r).time p).isSome) :
    ∃ lo hi, P.Hull r lo hi ∧ hi - lo ≤ radius r := by
  classical
  let senders := Finset.univ.filter fun p => ((P.frame r).time p).isSome
  have nonempty : senders.Nonempty := by
    obtain ⟨p, hp⟩ := present
    exact ⟨p, by simp [senders, hp]⟩
  let vals := (P.frame r).value
  refine ⟨senders.inf' nonempty vals, senders.sup' nonempty vals, ?_, ?_⟩
  · intro p hp
    have mem : p ∈ senders := by simp [senders, hp]
    exact ⟨Finset.inf'_le _ mem, Finset.le_sup' _ mem⟩
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' nonempty vals
    obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup' nonempty vals
    rw [hmin, hmax]
    exact diam y x (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2

theorem diameter (r : ℕ) : P.Diameter r := by
  induction r with
  | zero =>
    intro p q _ _
    change (scale (P.input p)).val - (scale (P.input q)).val ≤ radius 0
    have hp := (scale (P.input p)).property.2
    have hq := (scale (P.input q)).property.1
    norm_num [radius]
    linarith
  | succ r ih =>
    intro p q hp hq
    have rp := P.ready hp
    have rq := P.ready hq
    have prior := (P.net.ready_provenance rp ⟨0, P.quorum_pos⟩).1
    obtain ⟨lo, hi, hull, width⟩ := P.hull_of_diameter ih ⟨_, prior⟩
    have resilient := P.majority
    have contraction := midpoint_sub_le _ _ P.quorum_pos
      (show f < n - f by omega) (show n ≤ n - f + f by omega)
      (P.view_consistent rp) (P.view_consistent rq)
      (P.view_in_hull hull rp) (P.view_in_hull hull rq)
    change midpoint P.quorum_pos (P.net.view (P.frame r) p f).value -
      midpoint P.quorum_pos (P.net.view (P.frame r) q f).value ≤ radius (r + 1)
    rw [show radius (r + 1) = radius r / 2 by unfold radius; rw [pow_succ]; ring]
    linarith

theorem later_close {r s : ℕ} (hrs : r ≤ s) {p q : Fin n}
    (hp : ((P.frame r).time p).isSome) (hq : ((P.frame s).time q).isSome) :
    |(P.frame s).value q - (P.frame r).value p| ≤ radius r := by
  obtain ⟨lo, hi, box, width⟩ := P.hull_of_diameter (P.diameter r) ⟨p, hp⟩
  have earlier := box p hp
  have later := P.hull_later hrs box q hq
  exact abs_le.mpr ⟨by linarith [earlier.2, later.1], by linarith [earlier.1, later.2]⟩

/-- Decode the bounded estimate. The default is unused for sent estimates. -/
def decode (x : ℝ) : ℝ :=
  if h : x ∈ Set.Ioo (-1 : ℝ) 1 then scale.symm ⟨x, h⟩ else 0

private theorem decode_mono {x y : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (h : x ≤ y) : decode x ≤ decode y := by
  simpa only [decode, dite_eq_left hx, dite_eq_left hy] using
    scale.symm.monotone (show (⟨x, hx⟩ : Set.Ioo (-1 : ℝ) 1) ≤ ⟨y, hy⟩ from h)

private theorem decode_scale (x : ℝ) : decode (scale x).val = x := by
  simp only [decode, dite_eq_left (scale x).property]
  exact scale.symm_apply_apply x

/-- The output test compares the inverse images of the endpoints of a ball
in the encoded scale. The estimate and round are local to the sender. -/
def Certified (epsilon x d : ℝ) : Prop :=
  x - d ∈ Set.Ioo (-1 : ℝ) 1 ∧ x + d ∈ Set.Ioo (-1 : ℝ) 1 ∧
    decode (x + d) - decode (x - d) ≤ epsilon

def Eligible (q : Fin n) (r : ℕ) : Prop :=
  ((P.frame r).time q).isSome ∧
    Certified P.tolerance ((P.frame r).value q) (radius r)

/-- Emit only at the first broadcast passing the local output test. -/
def output (q : Fin n) (t : ℕ) : Option ℝ := by
  classical
  exact if h : ∃ r, P.Eligible q r then
    let r := Nat.find h
    if (P.frame r).time q = some t then some (decode ((P.frame r).value q)) else none
  else none

theorem output_iff {q : Fin n} {t : ℕ} {v : ℝ} :
    P.output q t = some v ↔
    ∃ r, P.Eligible q r ∧ (∀ s < r, ¬ P.Eligible q s) ∧
      (P.frame r).time q = some t ∧ decode ((P.frame r).value q) = v := by
  classical
  unfold output
  split
  · rename_i h
    constructor
    · intro out
      dsimp only at out
      split at out
      · rename_i sent
        exact ⟨Nat.find h, Nat.find_spec h, fun _ hs => Nat.find_min h hs, sent,
          Option.some.inj out⟩
      · contradiction
    · rintro ⟨r, eligible, first, sent, hv⟩
      have hr := Nat.find_min' h eligible
      have eq : Nat.find h = r := by
        by_contra ne
        exact first _ (lt_of_le_of_ne hr ne) (Nat.find_spec h)
      simp [eq, sent, hv]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨r, eligible, _⟩ => h ⟨r, eligible⟩

theorem integrity {q : Fin n} {t u : ℕ} {v w : ℝ}
    (out : P.output q t = some v) (other : P.output q u = some w) : t = u ∧ v = w := by
  obtain ⟨r, eligible, first, sent, value⟩ := P.output_iff.mp out
  obtain ⟨s, eligible', first', sent', value'⟩ := P.output_iff.mp other
  have eq : r = s := le_antisymm
    (le_of_not_gt fun h => first _ h eligible')
    (le_of_not_gt fun h => first' _ h eligible)
  subst s
  exact ⟨Option.some.inj (sent.symm.trans sent'), value.symm.trans value'⟩

private theorem encoded_hull {lo hi : ℝ} (bounds : ∀ p, lo ≤ P.input p ∧ P.input p ≤ hi) :
    P.Hull 0 (scale lo).val (scale hi).val := by
  intro p _
  exact ⟨scale.monotone (bounds p).1, scale.monotone (bounds p).2⟩

theorem valid {q : Fin n} {t : ℕ} {v lo hi : ℝ}
    (bounds : ∀ p, lo ≤ P.input p ∧ P.input p ≤ hi)
    (out : P.output q t = some v) : lo ≤ v ∧ v ≤ hi := by
  obtain ⟨r, eligible, _, _, value⟩ := P.output_iff.mp out
  have box := P.hull_later (Nat.zero_le r) (P.encoded_hull bounds) q eligible.1
  have inside : (P.frame r).value q ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(scale lo).property.1.trans_le box.1, box.2.trans_lt (scale hi).property.2⟩
  have lower := decode_mono (scale lo).property inside box.1
  have upper := decode_mono inside (scale hi).property box.2
  simpa only [decode_scale, value] using And.intro lower upper

private theorem ordered_agreement {p q : Fin n} {r s : ℕ} (order : r ≤ s)
    (ep : P.Eligible p r) (eq : P.Eligible q s) :
    |decode ((P.frame r).value p) - decode ((P.frame s).value q)| ≤ P.tolerance := by
  let x := (P.frame r).value p
  let y := (P.frame s).value q
  have close : |y - x| ≤ radius r := P.later_close order ep.1 eq.1
  have nonneg := radius_nonneg r
  obtain ⟨low, high, width⟩ := ep.2
  change x - radius r ∈ Set.Ioo (-1 : ℝ) 1 at low
  change x + radius r ∈ Set.Ioo (-1 : ℝ) 1 at high
  have ylo : x - radius r ≤ y := by linarith [(abs_le.mp close).1]
  have yhi : y ≤ x + radius r := by linarith [(abs_le.mp close).2]
  have xlo : x - radius r ≤ x := by linarith
  have xhi : x ≤ x + radius r := by linarith
  have xi : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨low.1.trans_le xlo, xhi.trans_lt high.2⟩
  have yi : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨low.1.trans_le ylo, yhi.trans_lt high.2⟩
  have xl := decode_mono low xi xlo
  have xh := decode_mono xi high xhi
  have yl := decode_mono low yi ylo
  have yh := decode_mono yi high yhi
  change decode (x + radius r) - decode (x - radius r) ≤ P.tolerance at width
  change |decode x - decode y| ≤ P.tolerance
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem agreement {p q : Fin n} {t u : ℕ} {v w : ℝ}
    (out : P.output p t = some v) (other : P.output q u = some w) :
    |v - w| ≤ P.tolerance := by
  obtain ⟨r, ep, _, _, vp⟩ := P.output_iff.mp out
  obtain ⟨s, eq, _, _, vq⟩ := P.output_iff.mp other
  rcases le_total r s with h | h
  · simpa only [vp, vq] using P.ordered_agreement h ep eq
  · rw [abs_sub_comm]
    simpa only [vp, vq] using P.ordered_agreement h eq ep

private theorem continuousOn_decode : ContinuousOn decode (Set.Ioo (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert scale.toHomeomorph.symm.continuous using 1
  funext x
  simp [decode, x.property]

private theorem eventually_certified {epsilon lo hi : ℝ} (positive : 0 < epsilon)
    (hlo : -1 < lo) (hhi : hi < 1) :
    ∃ r, ∀ x ∈ Set.Icc lo hi, Certified epsilon x (radius r) := by
  let a := (lo - 1) / 2
  let b := (hi + 1) / 2
  have ha : -1 < a := by dsimp [a]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have sub : Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have uc : UniformContinuousOn decode (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_decode.mono sub)
  obtain ⟨delta, hd, test⟩ := Metric.uniformContinuousOn_iff.mp uc epsilon positive
  have left : 0 < lo - a := by dsimp [a]; linarith
  have right : 0 < b - hi := by dsimp [b]; linarith
  let eta := min (lo - a) (min (b - hi) (delta / 2))
  have eta_pos : 0 < eta := lt_min left (lt_min right (by linarith))
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < eta / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have small : radius r < eta := by unfold radius; linarith
  have rl := small.trans_le (min_le_left _ _)
  have rr := small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rd := small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, ?_⟩
  intro x hx
  obtain ⟨xl, xh⟩ := hx
  have nonneg := radius_nonneg r
  have lm : x - radius r ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have rm : x + radius r ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have dist_small : dist (x + radius r) (x - radius r) < delta := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have width := test _ rm _ lm dist_small
  rw [Real.dist_eq] at width
  exact ⟨sub lm, sub rm, ((le_abs_self _).trans_lt width).le⟩

theorem terminates (budget : (Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤).card ≤ f)
    (fair : ∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p)
    {q : Fin n} (live : P.net.cutoff q = ⊤) : ∃ t v, P.output q t = some v := by
  classical
  let stopped := Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤
  let S := Finset.univ \ stopped
  have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ stopped)
  change S.card + stopped.card = _ at split
  simp only [Finset.card_univ, Fintype.card_fin] at split
  change stopped.card ≤ f at budget
  have enough : n - f ≤ S.card := by omega
  have survivors : ∀ p ∈ S, P.net.cutoff p = ⊤ := by
    intro p hp
    simpa [stopped] using (Finset.mem_sdiff.mp hp).2
  have nonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨q, Finset.mem_univ _⟩
  let lo := Finset.univ.inf' nonempty P.input
  let hi := Finset.univ.sup' nonempty P.input
  have hull := P.encoded_hull (lo := lo) (hi := hi) fun p =>
    ⟨Finset.inf'_le _ (Finset.mem_univ p), Finset.le_sup' _ (Finset.mem_univ p)⟩
  obtain ⟨r, cert⟩ := eventually_certified P.positive (scale lo).property.1 (scale hi).property.2
  have sent := P.live_rounds S enough survivors fair r live
  have has : ∃ r, P.Eligible q r := ⟨r, sent, cert _ (P.hull_later (Nat.zero_le r) hull q sent)⟩
  have first := Nat.find_spec has
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp first.1
  exact ⟨t, _, P.output_iff.mpr ⟨Nat.find has, first, fun _ hs => Nat.find_min has hs, ht, rfl⟩⟩

/-- Safety applies to every output, including those of actors which crash
later. Progress requires cofinal scheduling of survivors and the crash budget. -/
theorem solves_approximate_agreement :
    (∀ q t v lo hi, (∀ p, lo ≤ P.input p ∧ P.input p ≤ hi) →
      P.output q t = some v → lo ≤ v ∧ v ≤ hi) ∧
    (∀ p q t u v w, P.output p t = some v → P.output q u = some w → |v - w| ≤ P.tolerance) ∧
    (∀ q t u v w, P.output q t = some v → P.output q u = some w → t = u ∧ v = w) ∧
    ((Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤).card ≤ f →
      (∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p) →
      ∀ q, P.net.cutoff q = ⊤ → ∃ t v, P.output q t = some v) :=
  ⟨fun _ _ _ _ _ => P.valid, fun _ _ _ _ _ _ => P.agreement,
    fun _ _ _ _ _ => P.integrity, fun budget fair _ => P.terminates budget fair⟩

end Protocol

end

end DistributedAlgorithms.IOA.CrashMajorityApproximation

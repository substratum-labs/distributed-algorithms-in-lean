import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import DistributedAlgorithms.IOA.EventualDistributedClock

/-!
# Real-time bounds on service cuts

A service-cut trace indexes processor services in their actual order. Independent
services can have the same real timestamp. Deliveries between services are buffered
and attached to the first available cut, with a tie resolved by the execution order.
The index bounds below follow from real-time spacing, service and delivery bounds.
-/

namespace DistributedAlgorithms.IOA.EventualRealTimeCuts

open EventualDistributedClock

/-- Real timestamps and processor identities for a serial enumeration of service
events. Spacing is needed only for pairs of services after stabilization. -/
structure ServiceOrder (n : ℕ) where
  time : ℕ → ℝ
  actor : ℕ → Fin n
  time_mono : Monotone time
  gst : ℝ
  spacing : ℝ
  spacing_pos : 0 < spacing
  same_actor_spacing : ∀ {i j}, gst ≤ time i → i < j → actor i = actor j →
    time i + spacing ≤ time j

/-- Number of slots needed to distinguish services in a real window. -/
noncomputable def ServiceOrder.slotCount {n : ℕ} (O : ServiceOrder n) (duration : ℝ) : ℕ :=
  ⌈duration / O.spacing⌉₊ + 1

/-- Each worker contributes at most one service to each half-open spacing bin.
The inclusive cut interval can therefore be injected into worker/bin pairs. -/
theorem ServiceOrder.cutGap_lt {n : ℕ} (O : ServiceOrder n) {i j : ℕ} {duration : ℝ}
    (hgst : O.gst ≤ O.time i) (hij : i ≤ j) (hspan : O.time j ≤ O.time i + duration) :
    j - i < n * O.slotCount duration := by
  let offset := fun k => (O.time k - O.time i) / O.spacing
  let slot := fun k => ⌊offset k⌋₊
  have hoff (k : ℕ) (hk : i ≤ k) : 0 ≤ offset k :=
    div_nonneg (sub_nonneg.mpr (O.time_mono hk)) O.spacing_pos.le
  have hlt {a b : ℕ} (hi : i ≤ a) (hab : a < b) (heq : O.actor a = O.actor b) :
      slot a < slot b := by
    have hs := O.same_actor_spacing (hgst.trans (O.time_mono hi)) hab heq
    have hd : offset a + 1 ≤ offset b := by
      change (O.time a - O.time i) / O.spacing + 1 ≤
        (O.time b - O.time i) / O.spacing
      rw [← div_self (ne_of_gt O.spacing_pos), ← add_div]
      apply div_le_div_of_nonneg_right _ O.spacing_pos.le
      linarith
    have hlow : (slot a : ℝ) ≤ offset a := Nat.floor_le (hoff a hi)
    have hhigh : offset b < (slot b : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show (slot a : ℝ) < (slot b : ℝ) by linarith)
  have hcount := Finset.card_le_card_of_injOn
    (s := Finset.Icc i j)
    (t := (Finset.univ : Finset (Fin n)) ×ˢ Finset.range (O.slotCount duration))
    (fun k => (O.actor k, slot k))
    (by
      intro k hk
      have h := Finset.mem_Icc.mp hk
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
      apply (Nat.floor_lt (hoff k h.1)).mpr
      have hd : offset k ≤ duration / O.spacing := by
        apply div_le_div_of_nonneg_right _ O.spacing_pos.le
        have := O.time_mono h.2
        linarith
      have hc := Nat.le_ceil (duration / O.spacing)
      simp only [ServiceOrder.slotCount, Nat.cast_add, Nat.cast_one]
      linarith)
    (by
      intro a ha b hb heq
      have ha' := (Finset.mem_Icc.mp ha).1
      have hb' := (Finset.mem_Icc.mp hb).1
      have hp := congrArg Prod.fst heq
      have hslot := congrArg Prod.snd heq
      rcases lt_trichotomy a b with h | h | h
      · exact ((hlt ha' h hp).ne hslot).elim
      · exact h
      · exact ((hlt hb' h hp.symm).ne hslot.symm).elim)
  rw [Nat.card_Icc, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_range] at hcount
  omega

/-- Real-time constraints for a clock execution. A post-stabilization send
has a real arrival before its deadline. Every service strictly after that arrival
sees the delivery in its earlier cut or at its own cut. As with the clock protocol,
an earlier send may be delayed arbitrarily. -/
structure RealTiming {n f : ℕ} (E : Execution n f) where
  order : ServiceOrder n
  gstCut : ℕ
  gstCut_time : order.gst ≤ order.time gstCut
  service_actor : ∀ i p, E.service i p ↔ order.actor i = p
  serviceBound : ℝ
  deliveryBound : ℝ
  serviceBound_pos : 0 < serviceBound
  deliveryBound_nonneg : 0 ≤ deliveryBound
  service_window : ∀ t p, order.gst ≤ t → E.survives p →
    ∃ i, t < order.time i ∧ order.time i ≤ t + serviceBound ∧ E.service i p
  delivered_in_time : ∀ i p q, order.gst ≤ order.time i → E.sent i p q →
    E.survives q → ∃ d arrival, E.delivered i d p q ∧
      order.time i ≤ arrival ∧ arrival ≤ order.time i + deliveryBound ∧
      (∀ j, arrival < order.time j → d ≤ j)

theorem RealTiming.gst_le_time {n f : ℕ} {E : Execution n f}
    (R : RealTiming E) {i : ℕ} (hi : R.gstCut ≤ i) :
    R.order.gst ≤ R.order.time i :=
  R.gstCut_time.trans (R.order.time_mono hi)

/-- The slot budget for a real service window gives a positive discrete bound. -/
noncomputable def RealTiming.procBound {n f : ℕ} {E : Execution n f} (R : RealTiming E) : ℕ :=
  n * R.order.slotCount R.serviceBound + 1

/-- An arrival can be attached no later than the first subsequent servicing
receiver, so the discrete budget includes a service window. -/
noncomputable def RealTiming.msgBound {n f : ℕ} {E : Execution n f} (R : RealTiming E) : ℕ :=
  n * R.order.slotCount (R.deliveryBound + R.serviceBound) + 1

theorem RealTiming.index_after_arrival {n f : ℕ} {E : Execution n f}
    (R : RealTiming E) {i : ℕ} {q : Fin n} {arrival : ℝ}
    (hi : R.gstCut ≤ i) (hq : E.survives q)
    (ha : R.order.time i ≤ arrival) (hd : arrival ≤ R.order.time i + R.deliveryBound) :
    ∃ j, arrival < R.order.time j ∧ j ≤ i + R.msgBound ∧ E.service j q := by
  obtain ⟨j, ht, hu, hs⟩ := R.service_window arrival q ((R.gst_le_time hi).trans ha) hq
  have hij : i ≤ j := by
    by_contra! h
    exact (not_lt_of_ge ((R.order.time_mono h.le).trans ha)) ht
  have hgap := R.order.cutGap_lt (R.gst_le_time hi) hij
    (show R.order.time j ≤ R.order.time i + (R.deliveryBound + R.serviceBound) by
      linarith)
  dsimp [RealTiming.msgBound]
  exact ⟨j, ht, by omega, hs⟩

/-- Convert real stabilization, timing and spacing to the clock's cut assumptions.
No bound on the number of delivery events is required. -/
noncomputable def RealTiming.toClockTiming {n f : ℕ} {E : Execution n f}
    (R : RealTiming E) : EventualTiming E where
  gst := R.gstCut
  procBound := R.procBound
  msgBound := R.msgBound
  procBound_pos := by dsimp [RealTiming.procBound]; omega
  msgBound_pos := by dsimp [RealTiming.msgBound]; omega
  survivor_service := by
    intro i p hi hp
    obtain ⟨j, ht, hu, hs⟩ := R.service_window (R.order.time i) p (R.gst_le_time hi) hp
    have hij : i ≤ j := by
      by_contra! h
      exact (not_lt_of_ge (R.order.time_mono h.le)) ht
    have hgap := R.order.cutGap_lt (R.gst_le_time hi) hij hu
    exact ⟨j, hij, by dsimp [RealTiming.procBound]; omega, hs⟩
  post_gst_delivery := by
    intro i p q hi hsend hq
    obtain ⟨d, a, hdel, ha, hd, hprojection⟩ :=
      R.delivered_in_time i p q (R.gst_le_time hi) hsend hq
    obtain ⟨j, hj, hjbound, _⟩ := R.index_after_arrival hi hq ha hd
    exact ⟨d, (E.delivered_valid i d p q hdel).2, (hprojection j hj).trans hjbound, hdel⟩

end DistributedAlgorithms.IOA.EventualRealTimeCuts

import DistributedAlgorithms.IOA.AsyncGHSHaltStaleCoreAnnouncement

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem level_descent_between {i : Node} {a b : Nat} (ordered : a ≤ b)
    (drop : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level) :
    ∃ d, a ≤ d ∧ d < b ∧
      (r.stateAt (d+1) (.inl i)).level < (r.stateAt d (.inl i)).level := by
  induction b with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero ordered
      subst this
      exact (lt_irrefl _ drop).elim
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le ordered with rfl | lt
      · exact (lt_irrefl _ drop).elim
      · have le : a ≤ b := Nat.lt_succ_iff.mp lt
        by_cases step : (r.stateAt (b+1) (.inl i)).level < (r.stateAt b (.inl i)).level
        · exact ⟨b,le,Nat.lt_succ_self b,step⟩
        · have lower : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level :=
            lt_of_le_of_lt (Nat.le_of_not_lt step) drop
          obtain ⟨d,ad,db,desc⟩ := ih le lower
          exact ⟨d,ad,db.trans (Nat.lt_succ_self b),desc⟩

/-- An earlier physical send `s0 < trace.localInstall.sentAt` of the
searching birth `Initiate` on `W.reverse trace.parent` is delivered and
installed at `i` strictly before `trace.localInstall.installation`.
Under certified upper bounds and alignment at `h`, either `i`'s
installed level strictly drops before `trace.localInstall.installation`
(hence before `h`), or `trace.localInstall.installation` is an exact
same-level reinstallation at `hi` on `trace.parent`. -/
theorem HaltReportTrace.earlier_birth_send_forces_drop_or_same_level_local_reinstall
    (run : r.IsExecution (network W.toLinks))
    {i h s0 t0} (trace : HaltReportTrace W r i h)
    (s0LtLocal : s0 < trace.localInstall.sentAt)
    (sent0 : r.events.get? s0 = some (.send (W.reverse trace.parent)
      (.initiate (r.stateAt h (.inl i)).level (W.weight (W.reverse trace.parent)) .searching),t0))
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    ∃ j0 < trace.localInstall.installation,
      (r.stateAt (j0+1) (.inl i)).level = (r.stateAt h (.inl i)).level ∧
      ((∃ d < h, (r.stateAt (d+1) (.inl i)).level < (r.stateAt d (.inl i)).level) ∨
        (r.stateAt trace.localInstall.installation (.inl i)).level =
          (r.stateAt h (.inl i)).level) := by
  let hi := (r.stateAt h (.inl i)).level
  have installHead := trace.localInstall.installedHead
  rw [trace.owner] at installHead
  obtain ⟨delBeforeInstall,v,localRecv,localHere⟩ := inbox_occurrence_label_is_delivery W.toLinks
    (installHead ▸ List.mem_cons_self ..)
  have sendLtDelivery : trace.localInstall.sentAt < trace.localInstall.delivery := by
    obtain ⟨a0,a0LtDel,_,sentA0,ordA0⟩ := receive_has_wire_occurrence run localRecv
    have sameSend : a0 = trace.localInstall.sentAt :=
      wire_occurrence_send_unique sentA0 trace.localInstall.sent ordA0 trace.localInstall.ordinal
    exact sameSend ▸ a0LtDel
  obtain ⟨d0,_,d0LtLocalDel,u0,recv0,_⟩ := wire_occurrence_earlier_sends_matched run
    sendLtDelivery trace.localInstall.ordinal s0LtLocal sent0
  have installLabels : inboxDeliveryLabels W.toLinks r i trace.localInstall.installation =
      trace.localInstall.delivery :: trace.localInstall.deliveryLabels.map Prod.fst := by
    rw [inboxDeliveryLabels,installHead]
    rfl
  have recv0Here : W.target (W.reverse trace.parent) = i :=
    (W.target_reverse trace.parent).trans trace.owner
  obtain ⟨j0,_,j0LtInstall,t0',rest0,j0Event,j0Labeled⟩ :=
    earlier_delivery_serviced_before_later_head W.toLinks
      recv0 localRecv recv0Here localHere d0LtLocalDel delBeforeInstall installLabels
  cases front : inboxOccurrences W.toLinks r i j0 with
  | nil =>
      rw [inboxDeliveryLabels,front] at j0Labeled
      cases j0Labeled
  | cons entry labels =>
      obtain ⟨d,q,packet⟩ := entry
      have sameD : d = d0 := by
        rw [inboxDeliveryLabels,front] at j0Labeled
        exact List.cons.inj j0Labeled |>.1
      subst d
      obtain ⟨_,_,actual,_⟩ := inbox_occurrence_label_is_delivery W.toLinks
        (front ▸ List.mem_cons_self ..)
      obtain ⟨_,pktEq⟩ := PointToPoint.Action.receive.inj
        (congrArg Prod.fst (Option.some.inj (actual.symm.trans recv0)))
      subst pktEq
      have inboxEq : (r.stateAt j0 (.inl i)).inbox =
          (q,.initiate hi (W.weight (W.reverse trace.parent)) .searching) :: labels.map Prod.snd := by
        rw [← inbox_occurrences_erase W.toLinks run i j0,front]
        rfl
      have hiAfter : (r.stateAt (j0+1) (.inl i)).level = hi := by
        have nextSt : r.stateAt (j0+1) = t0' := by simp only [Path.stateAt,j0Event]
        rw [nextSt,service_head_effect run.2 j0Event inboxEq]
        exact dispatch_initiate_sets_level ..
      have instLtH : trace.localInstall.installation < h :=
        trace.localInstall.installedBeforeObservation
      have upperInst : (r.stateAt trace.localInstall.installation (.inl i)).level ≤ hi := by
        have u1 := (earlier trace.localInstall.installation instLtH).upper i
        have u2 := completedLevels_mono W (r := r) instLtH.le i
        omega
      refine ⟨j0,j0LtInstall,hiAfter,?_⟩
      by_cases dropped : (r.stateAt trace.localInstall.installation (.inl i)).level < hi
      · have dropJ : (r.stateAt trace.localInstall.installation (.inl i)).level <
            (r.stateAt (j0+1) (.inl i)).level := by
          rw [hiAfter]
          exact dropped
        obtain ⟨d,_,dLtInst,desc⟩ := level_descent_between (Nat.succ_le_of_lt j0LtInstall) dropJ
        exact Or.inl ⟨d,dLtInst.trans instLtH,desc⟩
      · exact Or.inr (by omega)


end DistributedAlgorithms.GHS.Protocol


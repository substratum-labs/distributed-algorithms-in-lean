import DistributedAlgorithms.IOA.AsyncGHSHaltPreBirthConnectOrder
import DistributedAlgorithms.IOA.AsyncGHSConnectOnce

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

/-- In the pre-birth Connect-then-relay configuration (`c < k < birth`),
uniqueness of the physical `Connect` send on `trace.parent` and the
certified upper-bound invariant pin the advertised Connect tag, `i`'s
installed level at `c`, and `i`'s completed rank at both `c` and `k`
to `lo`. Consequently, either `i`'s installed level strictly drops
between `c` and `k`, or the pre-birth relay handler `k` is an exact
same-level reinstallation at `lo`. -/
theorem HaltReportTrace.prebirth_connect_pins_exact_rank
    (run : r.IsExecution (network W.toLinks))
    {i h birth k c cLevel v} (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r trace.parent birth (r.stateAt h (.inl i)).level)
    (announcement : CoreAnnouncementAt W.toLinks r (W.reverse trace.parent) birth
      (r.stateAt h (.inl i)).level)
    (successor : (r.stateAt h (.inl i)).level =
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level + 1)
    (cBeforeK : c < k)
    (kBeforeBirth : k < birth)
    (birthBeforeH : birth < h)
    (sent : r.events.get? c = some (.send trace.parent (.connect cLevel),v))
    (earlier : ∀ m < h, BoundaryCertificate W r m) :
    cLevel = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
    (r.stateAt c (.inl i)).level = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
    completedLevels W r c i = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
    completedLevels W r k i = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
    ((∃ d, c ≤ d ∧ d < k ∧
        (r.stateAt (d+1) (.inl i)).level < (r.stateAt d (.inl i)).level) ∨
      (r.stateAt k (.inl i)).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) := by
  let lo := (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
  obtain ⟨remote,tail,after,_,head,_,ready,rank⟩ := announcement
  obtain ⟨_,a,_,t,prior,_,_⟩ := inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  rw [W.toLinks.reverse_reverse] at prior
  have sameIdx : c = a := connect_send_index_unique run sent prior
  subst sameIdx
  have tagEq : cLevel = remote :=
    Packet.connect.inj (PointToPoint.Action.send.inj (congrArg Prod.fst (Option.some.inj (sent.symm.trans prior)))).2
  have loLeTag : lo ≤ cLevel := by
    have : lo + 1 = (wake (W.incident (W.source (W.reverse trace.parent))) W.weight
        {r.stateAt birth (.inl (W.source (W.reverse trace.parent))) with inbox := tail}).level + 1 :=
      successor.symm.trans rank
    omega
  have adv : cLevel = (r.stateAt c (.inl i)).level := by
    have eq := sent_connect_advertises_level run sent
    rw [trace.owner] at eq
    exact eq
  have ch : c < h := cBeforeK.trans (kBeforeBirth.trans birthBeforeH)
  have kh : k < h := kBeforeBirth.trans birthBeforeH
  have upperC : (r.stateAt c (.inl i)).level ≤ completedLevels W r c i := (earlier c ch).upper i
  have upperK : (r.stateAt k (.inl i)).level ≤ completedLevels W r k i := (earlier k kh).upper i
  have monoCK : completedLevels W r c i ≤ completedLevels W r k i :=
    completedLevels_mono W (r := r) cBeforeK.le i
  have monoKB : completedLevels W r k i ≤ completedLevels W r birth i :=
    completedLevels_mono W (r := r) kBeforeBirth.le i
  have rankBirth : completedLevels W r birth i = lo := by
    have succEq := origin.successor
    rw [trace.owner,successor] at succEq
    omega
  have cTagEq : cLevel = lo := by omega
  have cLevEq : (r.stateAt c (.inl i)).level = lo := by omega
  have cRankEq : completedLevels W r c i = lo := by omega
  have kRankEq : completedLevels W r k i = lo := by omega
  refine ⟨cTagEq,cLevEq,cRankEq,kRankEq,?_⟩
  by_cases dropped : (r.stateAt k (.inl i)).level < lo
  · have dropCK : (r.stateAt k (.inl i)).level < (r.stateAt c (.inl i)).level := by omega
    exact Or.inl (level_descent_between cBeforeK.le dropCK)
  · exact Or.inr (by omega)


end DistributedAlgorithms.GHS.Protocol


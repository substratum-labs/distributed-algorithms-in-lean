import DistributedAlgorithms.IOA.AsyncGHSFairInitiatePropagation
import DistributedAlgorithms.IOA.AsyncGHSConnectLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [Countable Node] [Countable Port] in
private theorem awake_persists_from (run : r.IsExecution (network W.toLinks)) {i a b}
    (ab : a ≤ b) (awake : (r.stateAt a (.inl i)).phase ≠ .asleep) :
    (r.stateAt b (.inl i)).phase ≠ .asleep := by
  induction ab with
  | refl => exact awake
  | @step k _ ih =>
    intro asleep
    apply ih
    cases event : r.events.get? k with
    | none =>
      have same : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, event]
      exact same ▸ asleep
    | some pair =>
      obtain ⟨action, t⟩ := pair
      have after : r.stateAt (k + 1) = t := by simp only [Path.stateAt, event]
      have part := (run.2 k action t event).2 (.inl i)
      unfold Participates at part
      rw [after] at asleep
      split at part
      · exact part ▸ asleep
      · exact local_sleep_persists_backwards part (sleeping_core_invariant.stateAt run k i) asleep

/-- Any `.initiate L f mode` packet queued in `W.source e`'s outbox at step `k`
is fairly sent, delivered, and serviced at `W.target e` under `live`,
`notHalted`, and mere eventual wakefulness `woken : ∃ wk, phase ≠ .asleep`,
setting `(r.stateAt (j + 1) (.inl (W.target e))).level = L` for some `j > k`. -/
theorem fair_outbox_initiate_reaches_level_of_woken
    (fair : r.IsFairExecution (tasks W.toLinks))
    {k e L f mode}
    (queued : (e, .initiate L f mode) ∈ (r.stateAt k (.inl (W.source e))).outbox)
    (liveSrc : ∀ m ≥ k, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m ≥ k, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m ≥ k, (r.stateAt m (.inl (W.target e))).phase ≠ .halted) :
    ∃ j > k, (r.stateAt (j + 1) (.inl (W.target e))).level = L := by
  obtain ⟨_, drains⟩ := fair_live_outbox_flush fair (i := W.source e) (first := k) liveSrc
  obtain ⟨s, ks, tx, sent, d, sd, rx, recEv, _⟩ := drains.member_sent_and_received queued
  obtain ⟨wk, hwk⟩ := wokenTgt
  let start := max (d + 1) wk
  have labelAtD1 : d ∈ inboxDeliveryLabels W.toLinks r (W.target e) (d + 1) := by
    simp [inboxDeliveryLabels, inboxOccurrences, recEv]
  rcases label_waits_or_serviced W.toLinks (n := d + 1) (k := start) (i := W.target e)
      (le_max_left ..) labelAtD1 with stillThere | ⟨j, dj, _, u, ltail, evJ, headLabels⟩
  · obtain ⟨⟨d', q', m'⟩, memO, dEq⟩ := List.mem_map.mp stillThere
    dsimp only at dEq
    subst d'
    obtain ⟨_, _, recEq, _⟩ := inbox_occurrence_label_is_delivery W.toLinks memO
    have ⟨pEq, mEq⟩ := PointToPoint.Action.receive.inj
      (congrArg Prod.fst (Option.some.inj (recEv.symm.trans recEq)))
    have qEq : q' = W.reverse e := by
      have := congrArg W.reverse pEq
      simpa [W.reverse_reverse] using this.symm
    subst q'
    subst m'
    have inInbox : (W.reverse e, .initiate L f mode) ∈
        (r.stateAt start (.inl (W.target e))).inbox := by
      rw [← inbox_occurrences_erase W.toLinks fair.1 (W.target e) start]
      exact List.mem_map.mpr ⟨(d, W.reverse e, .initiate L f mode), memO, rfl⟩
    obtain ⟨idx, pos⟩ := List.mem_iff_getElem?.mp inInbox
    have kLeStart : k ≤ start := ((ks.trans sd.le).trans (Nat.le_succ d)).trans (le_max_left ..)
    obtain ⟨j, startLeJ, u, tail, evJ, headJ, _⟩ :=
      fair_buffered_occurrence_eventually_serviced fair pos
        (fun m hm => liveTgt m (kLeStart.trans hm))
        (fun m hm => awake_persists_from fair.1 ((le_max_right ..).trans hm) hwk)
        (fun m hm => notHaltedTgt m (kLeStart.trans hm))
    refine ⟨j, (ks.trans_lt sd).trans_le (Nat.le_of_succ_le ((le_max_left ..).trans startLeJ)), ?_⟩
    have postJ : r.stateAt (j + 1) = u := by simp only [Path.stateAt, evJ]
    rw [postJ, service_head_effect fair.1.2 evJ headJ]
    exact dispatch_initiate_sets_level ..
  · cases hOccJ : inboxOccurrences W.toLinks r (W.target e) j with
    | nil => simp [inboxDeliveryLabels, hOccJ] at headLabels
    | cons hd restJ =>
      obtain ⟨d', q', m'⟩ := hd
      have d'Eq : d' = d := by
        have := congrArg List.head? (by simpa [inboxDeliveryLabels, hOccJ] using headLabels :
          d' :: List.map Prod.fst restJ = d :: ltail)
        simpa using this
      subst d'Eq
      obtain ⟨_, _, recEq, _⟩ := inbox_occurrence_label_is_delivery W.toLinks
        (hOccJ ▸ List.mem_cons_self ..)
      have ⟨pEq, mEq⟩ := PointToPoint.Action.receive.inj
        (congrArg Prod.fst (Option.some.inj (recEv.symm.trans recEq)))
      have qEq : q' = W.reverse e := by
        have := congrArg W.reverse pEq
        simpa [W.reverse_reverse] using this.symm
      subst q'
      subst m'
      have headJ : (r.stateAt j (.inl (W.target e))).inbox =
          (W.reverse e, .initiate L f mode) :: restJ.map (fun x => (x.2.1, x.2.2)) := by
        have h := (inbox_occurrences_erase W.toLinks fair.1 (W.target e) j).symm
        rw [hOccJ, List.map_cons] at h
        exact h
      refine ⟨j, (ks.trans_lt sd).trans_le (Nat.le_of_succ_le dj), ?_⟩
      have postJ : r.stateAt (j + 1) = u := by simp only [Path.stateAt, evJ]
      rw [postJ, service_head_effect fair.1.2 evJ headJ]
      exact dispatch_initiate_sets_level ..

/-- If `W.source e` services an `.initiate L f mode` on `p_par ≠ e` while
`status e = .branch`, then under fairness, liveness, eventual wakefulness, and
non-halting, `W.target e` reaches installed `level = L` at some `j + 1 > t + 1`. -/
theorem fair_branch_initiate_propagates_level_of_woken
    (fair : r.IsFairExecution (tasks W.toLinks))
    {t p_par e L f mode after tail}
    (ev : r.events.get? t = some (.internal (W.source e) (), after))
    (head : (r.stateAt t (.inl (W.source e))).inbox = (p_par, .initiate L f mode) :: tail)
    (other : e ≠ p_par)
    (branch : (r.stateAt t (.inl (W.source e))).status e = .branch)
    (liveSrc : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).phase ≠ .halted) :
    ∃ j > t + 1, (r.stateAt (j + 1) (.inl (W.target e))).level = L := by
  have queued : (e, Packet.initiate L f mode) ∈ (r.stateAt (t + 1) (.inl (W.source e))).outbox := by
    have postT : r.stateAt (t + 1) = after := by simp only [Path.stateAt, ev]
    rw [postT, service_head_effect fair.1.2 ev head]
    have memBatch : (e, Packet.initiate L f mode) ∈
        ((W.incident (W.source e)).filter fun q =>
          q != p_par && (r.stateAt t (.inl (W.source e))).status q == .branch).map
          (fun q => (q, Packet.initiate L f mode)) := by
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨(W.incident_exact (W.source e) e).2 rfl, ?_⟩, rfl⟩
      simp [other, branch]
    unfold dispatch receiveInitiate
    dsimp only
    cases mode with
    | settled =>
      simp only [reduceCtorEq, ↓reduceIte, List.mem_append]
      exact Or.inr memBatch
    | searching =>
      simp only [↓reduceIte]
      have hsub : ∀ s0 : State Port, ∀ x, x ∈ s0.outbox →
          x ∈ (probe (W.incident (W.source e)) W.weight s0).outbox := by
        intro s0 x hx
        unfold probe
        split
        · unfold relayReport
          split
          · split
            · exact hx
            · exact List.mem_append_left _ hx
          · exact hx
        · exact List.mem_append_left _ hx
      exact hsub _ _ (List.mem_append_right _ memBatch)
  exact fair_outbox_initiate_reaches_level_of_woken fair queued liveSrc liveTgt wokenTgt notHaltedTgt

/-- If `W.source e` services `(e, .connect tag)` at step `t` while
`tag < (r.stateAt t (.inl (W.source e))).level`, then under fairness, liveness,
eventual wakefulness, and non-halting, `W.target e` reaches installed
`level = (r.stateAt t (.inl (W.source e))).level` at some `j + 1 > t + 1`. -/
theorem fair_low_connect_propagates_level_of_woken
    (fair : r.IsFairExecution (tasks W.toLinks))
    {t e tag after tail}
    (ev : r.events.get? t = some (.internal (W.source e) (), after))
    (head : (r.stateAt t (.inl (W.source e))).inbox = (e, .connect tag) :: tail)
    (ltLev : tag < (r.stateAt t (.inl (W.source e))).level)
    (liveSrc : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).phase ≠ .halted) :
    ∃ j > t + 1,
      (r.stateAt (j + 1) (.inl (W.target e))).level = (r.stateAt t (.inl (W.source e))).level := by
  have coreSome : ∃ f, (r.stateAt t (.inl (W.source e))).core = some f := by
    cases hc : (r.stateAt t (.inl (W.source e))).core with
    | some f => exact ⟨f, rfl⟩
    | none =>
      have lev0 := coreless_level_invariant.stateAt fair.1 t (W.source e) hc
      omega
  obtain ⟨f, hcore⟩ := coreSome
  have notAsleep : (r.stateAt t (.inl (W.source e))).phase ≠ .asleep := by
    intro hsleep
    have coreNone := sleeping_core_invariant.stateAt fair.1 t (W.source e) hsleep
    rw [hcore] at coreNone
    cases coreNone
  have wakeEq : wake (W.incident (W.source e)) W.weight
      {r.stateAt t (.inl (W.source e)) with inbox := tail} =
      {r.stateAt t (.inl (W.source e)) with inbox := tail} := by
    unfold wake
    simp [notAsleep]
  have queued : ∃ mode, (e, Packet.initiate (r.stateAt t (.inl (W.source e))).level f mode) ∈
      (r.stateAt (t + 1) (.inl (W.source e))).outbox := by
    have postT : r.stateAt (t + 1) = after := by simp only [Path.stateAt, ev]
    rw [postT, service_head_effect fair.1.2 ev head]
    unfold dispatch receiveConnect
    dsimp only
    rw [wakeEq]
    simp only [ltLev, ↓reduceIte, hcore]
    split
    · exact ⟨.searching, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · exact ⟨.settled, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  obtain ⟨mode, hq⟩ := queued
  exact fair_outbox_initiate_reaches_level_of_woken fair hq liveSrc liveTgt wokenTgt notHaltedTgt

/-- Under fairness, liveness, eventual wakefulness, and non-halting, if
`W.target e` stays strictly below `L` forever (`∀ k, level < L`), then:
1. at any step `t0` where `W.source e` services `(p_par, .initiate L f mode)`,
   either `status e ≠ .branch` at `t0` or `p_par = e`; and
2. at any step `t` where `L ≤ (r.stateAt t (.inl (W.source e))).level`,
   `W.source e` cannot service `(e, .connect tag)` for any `tag`. -/
theorem fair_forever_below_level_excludes_branch_initiate_and_connect
    (fair : r.IsFairExecution (tasks W.toLinks))
    {e L}
    (liveSrc : ∀ m, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m, (r.stateAt m (.inl (W.target e))).phase ≠ .halted)
    (belowForever : ∀ k, (r.stateAt k (.inl (W.target e))).level < L) :
    (∀ t0 p_par f mode after tail,
      r.events.get? t0 = some (.internal (W.source e) (), after) →
      (r.stateAt t0 (.inl (W.source e))).inbox = (p_par, .initiate L f mode) :: tail →
      (r.stateAt t0 (.inl (W.source e))).status e ≠ .branch ∨ p_par = e) ∧
    (∀ t tag after tail,
      L ≤ (r.stateAt t (.inl (W.source e))).level →
      r.events.get? t = some (.internal (W.source e) (), after) →
      (r.stateAt t (.inl (W.source e))).inbox ≠ (e, .connect tag) :: tail) := by
  constructor
  · intro t0 p_par f mode after tail ev0 head0
    by_contra hboth
    push Not at hboth
    obtain ⟨hbr, hne⟩ := hboth
    obtain ⟨j, _, hlev⟩ := fair_branch_initiate_propagates_level_of_woken fair ev0 head0
      hne.symm hbr (fun m _ => liveSrc m) (fun m _ => liveTgt m) wokenTgt (fun m _ => notHaltedTgt m)
    have hlt := belowForever (j + 1)
    omega
  · intro t tag after tail hL evT headT
    have memT : (e, .connect tag) ∈ (r.stateAt t (.inl (W.source e))).inbox := by
      rw [headT]; exact List.mem_cons_self ..
    obtain ⟨_, cSend, _, _, _, cLev, _⟩ := inbox_connect_has_level_witness fair.1 memT
    have tagLt : tag < (r.stateAt t (.inl (W.source e))).level := by
      have hlt := belowForever cSend
      omega
    obtain ⟨j, _, hlev⟩ := fair_low_connect_propagates_level_of_woken fair evT headT tagLt
      (fun m _ => liveSrc m) (fun m _ => liveTgt m) wokenTgt (fun m _ => notHaltedTgt m)
    have hlt := belowForever (j + 1)
    omega


end DistributedAlgorithms.GHS.Protocol


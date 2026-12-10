import DistributedAlgorithms.IOA.AsyncGHSCompletedRankStabilizes
import DistributedAlgorithms.IOA.AsyncGHSLaterInitiate
import DistributedAlgorithms.IOA.AsyncGHSSettledQuietNoNonParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Any `.initiate L f mode` packet queued in `W.source e`'s outbox at step `k`
is fairly sent on `e`, delivered on `e`, and serviced at `W.target e` (when
`W.source e` and `W.target e` remain live from `k` onward, and `W.target e` is
awake and non-halted from `k` onward), setting `W.target e`'s installed `level`
to `L` at some step `j + 1` with `j > k`. -/
theorem fair_outbox_initiate_reaches_level
    (fair : r.IsFairExecution (tasks W.toLinks))
    {k e L f mode}
    (queued : (e, .initiate L f mode) ∈ (r.stateAt k (.inl (W.source e))).outbox)
    (liveSrc : ∀ m ≥ k, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m ≥ k, (r.stateAt m (.inl (W.target e))).stopped = false)
    (awakeTgt : ∀ m ≥ k, (r.stateAt m (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m ≥ k, (r.stateAt m (.inl (W.target e))).phase ≠ .halted) :
    ∃ j > k, (r.stateAt (j + 1) (.inl (W.target e))).level = L := by
  obtain ⟨_, drains⟩ := fair_live_outbox_flush fair (i := W.source e) (first := k) liveSrc
  obtain ⟨s, ks, tx, sent, d, sd, rx, recEv, _⟩ := drains.member_sent_and_received queued
  have inInbox : (W.reverse e, .initiate L f mode) ∈
      (r.stateAt (d + 1) (.inl (W.target e))).inbox := by
    have postD : r.stateAt (d + 1) = rx := by simp only [Path.stateAt, recEv]
    have part := (fair.1.2 d _ rx recEv).2 (.inl (W.target e))
    have act : (process W.toLinks (W.target e)).role (.receive e (.initiate L f mode)) ≠ .absent := by
      simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    have hs' : (process W.toLinks (W.target e)).step (r.stateAt d (.inl (W.target e)))
        (.receive e (.initiate L f mode)) (rx (.inl (W.target e))) := by
      simpa [Participates, PointToPoint.family, endpoints, act] using part
    have hs : localStep W.toLinks (W.target e) (r.stateAt d (.inl (W.target e)))
        (.receive e (.initiate L f mode)) (rx (.inl (W.target e))) := hs'
    rw [postD, hs.2]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨idx, pos⟩ := List.mem_iff_getElem?.mp inInbox
  have kLeSuccD : k ≤ d + 1 := (ks.trans sd.le).trans (Nat.le_succ d)
  obtain ⟨j, dSuccLeJ, u, tail, evJ, headJ, _⟩ :=
    fair_buffered_occurrence_eventually_serviced fair pos
      (fun m hm => liveTgt m (kLeSuccD.trans hm))
      (fun m hm => awakeTgt m (kLeSuccD.trans hm))
      (fun m hm => notHaltedTgt m (kLeSuccD.trans hm))
  refine ⟨j, (ks.trans_lt sd).trans_le (Nat.le_of_succ_le dSuccLeJ), ?_⟩
  have postJ : r.stateAt (j + 1) = u := by simp only [Path.stateAt, evJ]
  rw [postJ, service_head_effect fair.1.2 evJ headJ]
  exact dispatch_initiate_sets_level ..

/-- When `W.source e` services an `.initiate L f mode` on a port `p_par ≠ e`
while `status e = .branch`, `receiveInitiate` queues `(e, .initiate L f mode)`
into `W.source e`'s outbox, so under fairness, liveness, wakefulness, and
non-halting, `W.target e` reaches installed `level = L` at some `j + 1 > t + 1`. -/
theorem fair_branch_initiate_propagates_level
    (fair : r.IsFairExecution (tasks W.toLinks))
    {t p_par e L f mode after tail}
    (ev : r.events.get? t = some (.internal (W.source e) (), after))
    (head : (r.stateAt t (.inl (W.source e))).inbox = (p_par, .initiate L f mode) :: tail)
    (other : e ≠ p_par)
    (branch : (r.stateAt t (.inl (W.source e))).status e = .branch)
    (liveSrc : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).stopped = false)
    (awakeTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).phase ≠ .halted) :
    ∃ j > t + 1, (r.stateAt (j + 1) (.inl (W.target e))).level = L := by
  have queued : (e, .initiate L f mode) ∈ (r.stateAt (t + 1) (.inl (W.source e))).outbox := by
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
  exact fair_outbox_initiate_reaches_level fair queued liveSrc liveTgt awakeTgt notHaltedTgt

/-- When `W.source e` services a strictly lower-level `(e, .connect tag)` at
step `t` (`tag < level`), `W.source e` is awake with a core and `receiveConnect`
queues `(e, .initiate level f _)` into its outbox; under fairness, liveness,
wakefulness, and non-halting, `W.target e` reaches installed
`level = (r.stateAt t (.inl (W.source e))).level` at some `j + 1 > t + 1`. -/
theorem fair_low_connect_propagates_level
    (fair : r.IsFairExecution (tasks W.toLinks))
    {t e tag after tail}
    (ev : r.events.get? t = some (.internal (W.source e) (), after))
    (head : (r.stateAt t (.inl (W.source e))).inbox = (e, .connect tag) :: tail)
    (ltLev : tag < (r.stateAt t (.inl (W.source e))).level)
    (liveSrc : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).stopped = false)
    (awakeTgt : ∀ m ≥ t + 1, (r.stateAt m (.inl (W.target e))).phase ≠ .asleep)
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
  have queued : ∃ mode, (e, .initiate (r.stateAt t (.inl (W.source e))).level f mode) ∈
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
  exact fair_outbox_initiate_reaches_level fair hq liveSrc liveTgt awakeTgt notHaltedTgt


end DistributedAlgorithms.GHS.Protocol


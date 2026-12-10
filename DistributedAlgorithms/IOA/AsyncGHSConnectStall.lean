import DistributedAlgorithms.IOA.AsyncGHSConnectFair
import DistributedAlgorithms.IOA.AsyncGHSInitiateLevel
import DistributedAlgorithms.IOA.AsyncGHSInstallationFiniteness

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An actual nondeferring local service of the given Connect. -/
def ConnectCompletedAt (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (p : Port) (level j : Nat) : Prop :=
  ∃ t tail, r.events.get? j = some (.internal i (),t) ∧
    (r.stateAt j (.inl i)).inbox = (p,.connect level) :: tail ∧
    CompletedConnect (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail} p level

private theorem above_level_awake (run : r.IsExecution (network G))
    {h i level} (above : level < (r.stateAt h (.inl i)).level) :
    (r.stateAt h (.inl i)).phase ≠ .asleep := by
  intro asleep
  have empty := sleeping_core_invariant.stateAt run h i asleep
  have zero := coreless_level_invariant.stateAt run h i empty
  rw [zero] at above
  exact Nat.not_lt_zero _ above

section Fair

variable [Countable Node] [Countable Port]

/-- Sustained strict level advantage also suffices for an actual
nondeferring service, independently of any port mark. -/
theorem fair_buffered_connect_completes_below_receiver_level
    (fair : r.IsFairExecution (tasks G)) {n i p level}
    (queued : (p,Packet.connect level) ∈ (r.stateAt n (.inl i)).inbox)
    (higher : ∀ h, n ≤ h → level < (r.stateAt h (.inl i)).level)
    (live : ∀ h, n ≤ h → (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h, n ≤ h → (r.stateAt h (.inl i)).phase ≠ .halted) :
    ∃ j ≥ n, ConnectCompletedAt G r i p level j := by
  obtain ⟨index,position⟩ := List.mem_iff_getElem?.mp queued
  obtain ⟨j,later,t,tail,event,head,_⟩ := fair_buffered_occurrence_eventually_serviced fair
    position live (fun h after => above_level_awake fair.1 (higher h after)) active
  have awake := above_level_awake fair.1 (higher j later)
  refine ⟨j,later,t,tail,event,head,Or.inl ?_⟩
  simpa [wake,awake] using higher j later

/-- If an already delivered Connect never completes, it stays in
the inbox with a Basic port, and every suffix contains a state at
which the receiver's level is at most its advertised tag. -/
theorem fair_uncompleted_connect_stays_basic
    (fair : r.IsFairExecution (tasks G)) {d e level t}
    (received : r.events.get? d = some (.receive e (.connect level),t))
    (live : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).stopped = false)
    (active : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).phase ≠ .halted)
    (missing : ∀ j, d < j → ¬ ConnectCompletedAt G r (G.target e) (G.reverse e) level j)
    (n : Nat) (after : d < n) :
    (G.reverse e,Packet.connect level) ∈ (r.stateAt n (.inl (G.target e))).inbox ∧
      (r.stateAt n (.inl (G.target e))).status (G.reverse e) = .basic ∧
      ∃ h ≥ n, (r.stateAt h (.inl (G.target e))).level ≤ level := by
  classical
  have pending : (G.reverse e,Packet.connect level) ∈ (r.stateAt n (.inl (G.target e))).inbox := by
    rcases received_connect_pending_or_completed fair.1 received after with queued |
      ⟨j,later,_,w,tail,event,head,completed⟩
    · exact queued
    · exact (missing j later ⟨w,tail,event,head,completed⟩).elim
  refine ⟨pending,?_,?_⟩
  · by_contra nonbasic
    obtain ⟨j,later,w,tail,event,head,completed⟩ :=
      fair_buffered_connect_completes_at_nonbasic fair pending nonbasic
        (fun h lower => live h (after.trans_le lower)) (fun h lower => active h (after.trans_le lower))
    exact missing j (after.trans_le later) ⟨w,tail,event,head,completed⟩
  · by_contra! noLow
    obtain ⟨j,later,completed⟩ := fair_buffered_connect_completes_below_receiver_level fair pending
      noLow (fun h lower => live h (after.trans_le lower)) (fun h lower => active h (after.trans_le lower))
    exact missing j (after.trans_le later) completed

/-- Every excursion above the waiting Connect's tag on a permanently
uncompleted exchange ends in a physical lower-level installation.
Its precise carried tag and an earlier lower-level sender are exposed. -/
theorem fair_uncompleted_connect_above_requires_level_drop
    (fair : r.IsFairExecution (tasks G)) {d e level t}
    (received : r.events.get? d = some (.receive e (.connect level),t))
    (live : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).stopped = false)
    (active : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).phase ≠ .halted)
    (missing : ∀ j, d < j → ¬ ConnectCompletedAt G r (G.target e) (G.reverse e) level j)
    {n : Nat} (after : d < n) (above : level < (r.stateAt n (.inl (G.target e))).level) :
    ∃ j ≥ n, ∃ v p f mode tail,
      r.events.get? j = some (.internal (G.target e) (),v) ∧
      (∀ h, n ≤ h → h ≤ j → level < (r.stateAt h (.inl (G.target e))).level) ∧
      (v (.inl (G.target e))).level ≤ level ∧
      (r.stateAt j (.inl (G.target e))).inbox =
        (p,.initiate (v (.inl (G.target e))).level f mode) :: tail ∧
      ∃ s < j, ∃ u,
        r.events.get? s = some (.send (G.reverse p) (.initiate (v (.inl (G.target e))).level f mode),u) ∧
        (r.stateAt s (.inl (G.target p))).level < (r.stateAt j (.inl (G.target e))).level := by
  classical
  let i := G.target e
  let low (h : Nat) := n ≤ h ∧ (r.stateAt h (.inl i)).level ≤ level
  have someLow : ∃ h, low h := (fair_uncompleted_connect_stays_basic fair received live active missing n after).2.2
  have firstLow : ∃ h, low h ∧ ∀ q, q < h → ¬ low q :=
    ⟨Nat.find someLow,Nat.find_spec someLow,fun q earlier => Nat.find_min someLow earlier⟩
  obtain ⟨h,⟨fromStart,lower⟩,minimal⟩ := firstLow
  cases h with
  | zero =>
    have index : n = 0 := Nat.eq_zero_of_le_zero fromStart
    exact (Nat.not_lt_of_ge lower (index ▸ above)).elim
  | succ j =>
    have starts : n ≤ j := by
      by_contra notBefore
      have same : n = j+1 := Nat.le_antisymm fromStart (Nat.lt_of_not_ge notBefore)
      exact Nat.not_lt_of_ge lower (same ▸ above)
    have stays (h : Nat) (after : n ≤ h) (before : h ≤ j) :
        level < (r.stateAt h (.inl i)).level := by
      by_contra! tooLow
      exact minimal h (Nat.lt_succ_of_le before) ⟨after,tooLow⟩
    have oldHigher := stays j starts le_rfl
    cases event : r.events.get? j with
    | none =>
      have unchanged : r.stateAt (j+1) = r.stateAt j := by simp only [Path.stateAt,event]
      rw [unchanged] at lower
      exact (Nat.not_lt_of_ge lower oldHigher).elim
    | some hit =>
      obtain ⟨a,v⟩ := hit
      have post : r.stateAt (j+1) = v := by simp only [Path.stateAt,event]
      rw [post] at lower
      obtain ⟨p,f,mode,tail,only,head,origin⟩ :=
        level_decrease_has_lower_sender fair.1 event (lower.trans_lt oldHigher)
      exact ⟨j,starts,v,p,f,mode,tail,only ▸ event,stays,lower,head,origin⟩

/-- If physical Initiate sends eventually cease, an uncompleted
Connect survives forever on a Basic port. Its receiver has a fixed
level no greater than the waiting tag throughout a common suffix. -/
theorem stalled_connect_stabilizes_below_tag
    (fair : r.IsFairExecution (tasks G)) {d e level t cutoff}
    (received : r.events.get? d = some (.receive e (.connect level),t))
    (live : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).stopped = false)
    (active : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).phase ≠ .halted)
    (missing : ∀ j, d < j → ¬ ConnectCompletedAt G r (G.target e) (G.reverse e) level j)
    (sentBefore : ∀ s, IsInitiateSend r s → s < cutoff) :
    ∃ bound > d, ∃ receiverLevel ≤ level, ∀ n, bound ≤ n →
      (G.reverse e,Packet.connect level) ∈ (r.stateAt n (.inl (G.target e))).inbox ∧
      (r.stateAt n (.inl (G.target e))).status (G.reverse e) = .basic ∧
      (r.stateAt n (.inl (G.target e))).level = receiverLevel := by
  obtain ⟨stableStart,metadata⟩ := bounded_initiate_sends_give_stable_metadata fair.1 sentBefore
  let bound := max stableStart (d+1)
  have afterD : d < bound := (Nat.lt_succ_self d).trans_le (le_max_right stableStart (d+1))
  have afterFrom : stableStart ≤ bound := le_max_left stableStart (d+1)
  obtain ⟨_,_,q,later,notAbove⟩ :=
    fair_uncompleted_connect_stays_basic fair received live active missing bound afterD
  have levelAtQ := (metadata q (afterFrom.trans later) (G.target e)).2.1
  refine ⟨bound,afterD,(r.stateAt stableStart (.inl (G.target e))).level,
    levelAtQ ▸ notAbove,?_⟩
  intro n after
  obtain ⟨queued,port,_⟩ := fair_uncompleted_connect_stays_basic fair received live active missing
    n (afterD.trans_le after)
  exact ⟨queued,port,(metadata n (afterFrom.trans after) (G.target e)).2.1⟩



end Fair

end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSWakePeerConnect

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
/-- A higher level at an earlier observation than at a later one
requires an actual decreasing step in that interval. -/
private theorem level_descent_between {i : Node} {j k : Nat} (ordered : j ≤ k)
    (drop : (r.stateAt k (.inl i)).level < (r.stateAt j (.inl i)).level) :
    ∃ m, j ≤ m ∧ m < k ∧
      (r.stateAt (m+1) (.inl i)).level < (r.stateAt m (.inl i)).level := by
  induction ordered with
  | refl => exact (Nat.lt_irrefl _ drop).elim
  | @step k earlier ih =>
    by_cases last : (r.stateAt (k+1) (.inl i)).level < (r.stateAt k (.inl i)).level
    · exact ⟨k,earlier,Nat.lt_succ_self k,last⟩
    · obtain ⟨m,start,stop,descent⟩ := ih ((Nat.le_of_not_gt last).trans_lt drop)
      exact ⟨m,start,stop.trans (Nat.lt_succ_self k),descent⟩

/-- A sleeping announcement makes the request level one. The peer's
exact installation therefore ends at level one, so an earlier peer
service above one entails a level decrease in the intervening steps. -/
theorem ReportDebitOccurrence.sleeping_request_bounds_peer_level
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a j}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (asleep : (r.stateAt a (.inl (G.source debit.port))).phase = .asleep)
    (earlier : j ≤ epoch.installation) :
    (r.stateAt j (.inl (G.target debit.port))).level ≤ 1 ∨
      ∃ m, j ≤ m ∧ m ≤ epoch.installation ∧
        (r.stateAt (m+1) (.inl (G.target debit.port))).level <
          (r.stateAt m (.inl (G.target debit.port))).level := by
  have quiet := sleeping_quiet_at run a (G.source debit.port) asleep
  have levelOne : epoch.level = 1 := by
    rcases announcement.prestate_cases run with branch | ⟨rejected,_⟩ | ⟨_,_,_,one⟩
    · have impossible := (quiet.2.2 debit.port).symm.trans branch
      cases impossible
    · have impossible := (quiet.2.2 debit.port).symm.trans rejected
      cases impossible
    · exact one
  let peer := G.target debit.port
  let p := G.reverse debit.port
  let tail := epoch.installationLabels.map Prod.snd
  have front : (r.stateAt epoch.installation (.inl peer)).inbox =
      (p,.initiate epoch.level epoch.core epoch.mode) :: tail := by
    have erased := inbox_occurrences_erase G run peer epoch.installation
    rw [epoch.installationHead,List.map_cons] at erased
    exact erased.symm
  have effect := service_head_effect run.2 epoch.installationEvent front
  have after : r.stateAt (epoch.installation+1) = epoch.installedState := by
    simp only [Path.stateAt,epoch.installationEvent]
  have installed :
      (r.stateAt (epoch.installation+1) (.inl peer)).level = 1 := by
    rw [after]
    exact (congrArg State.level effect).trans
      ((dispatch_initiate_sets_level ..).trans levelOne)
  by_cases low : (r.stateAt j (.inl peer)).level ≤ 1
  · exact Or.inl low
  · have drop : (r.stateAt (epoch.installation+1) (.inl peer)).level <
        (r.stateAt j (.inl peer)).level := installed.symm ▸ Nat.lt_of_not_ge low
    obtain ⟨m,start,stop,witness⟩ := level_descent_between (earlier.trans (Nat.le_succ _)) drop
    exact Or.inr ⟨m,start,Nat.le_of_lt_succ stop,witness⟩

/-- Any actual peer head on the forward Connect must have tag zero
after the sleeping announcement's wake Connect is physically emitted.
An oriented port can send Connect only once. -/
theorem ReportDebitOccurrence.sleeping_request_peer_connect_tag
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a j tag tail}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (asleep : (r.stateAt a (.inl (G.source debit.port))).phase = .asleep)
    (head : (r.stateAt j (.inl (G.target debit.port))).inbox =
      (G.reverse debit.port,.connect tag) :: tail) : tag = 0 := by
  obtain ⟨c,_,_,t,wakeSend⟩ :=
    announcement.sleeping_connect_sent_before_request run asleep stageBefore epoch.sendEvent
  obtain ⟨_,s,_,u,prior,_,_⟩ := inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  rw [G.reverse_reverse] at prior
  have same := connect_send_index_unique run prior wakeSend
  rw [same] at prior
  have packet := congrArg Prod.fst (Option.some.inj (prior.symm.trans wakeSend))
  exact Packet.connect.inj (PointToPoint.Action.send.inj packet).2

/-- A sleeping successor request has an earlier exact peer service
of Connect 0. Either the peer absorbed at level one, the reciprocal
announcement at level zero requires a later parent replacement, or
the peer's level decreased before the new level-one installation. -/
theorem ReportDebitOccurrence.sleeping_request_peer_level_cases
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (asleep : (r.stateAt a (.inl (G.source debit.port))).phase = .asleep) :
    ∃ j < epoch.installation, ∃ t tail,
      r.events.get? j = some (.internal (G.target debit.port) (),t) ∧
      (r.stateAt j (.inl (G.target debit.port))).inbox = (G.reverse debit.port,.connect 0) :: tail ∧
      ((r.stateAt j (.inl (G.target debit.port))).level = 1 ∨
        ((r.stateAt j (.inl (G.target debit.port))).level = 0 ∧
          ∃ k < n, ∃ q u l f mode rest, q ≠ debit.port ∧
            r.events.get? k = some (.internal i (),u) ∧
            (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: rest ∧
            (r.stateAt n (.inl i)).parent = some q) ∨
        ∃ m, j ≤ m ∧ m ≤ epoch.installation ∧
          (r.stateAt (m+1) (.inl (G.target debit.port))).level <
            (r.stateAt m (.inl (G.target debit.port))).level) := by
  obtain ⟨j,before,t,tag,tail,service,head,branches⟩ :=
    debit.sleeping_successor_completed_peer_connect epoch run announcement stageBefore asleep
  have tagZero := debit.sleeping_request_peer_connect_tag epoch run announcement stageBefore asleep head
  subst tag
  refine ⟨j,before,t,tail,service,head,?_⟩
  let peer := G.target debit.port
  let st : State Port := {r.stateAt j (.inl peer) with inbox := tail}
  have wakeEqual := wake_keeps_level_of_sleep_zero
    (ports := G.incident peer) (w := G.weight) (s := st)
    (fun asleep => coreless_level_invariant.stateAt run j peer
      (sleeping_core_invariant.stateAt run j peer asleep))
  rcases branches with lower | ⟨reciprocal,replacement⟩
  · change 0 < (wake (G.incident peer) G.weight st).level at lower
    rw [wakeEqual] at lower
    rcases debit.sleeping_request_bounds_peer_level epoch run announcement asleep before.le with bound | drop
    · exact Or.inl (Nat.le_antisymm bound lower)
    · exact Or.inr (Or.inr drop)
  · unfold CoreAnnouncementAt at reciprocal
    rw [G.source_reverse] at reciprocal
    obtain ⟨tag,rest,v,other,front,marked,guard,_⟩ := reciprocal
    obtain ⟨same,sameTail⟩ := List.cons.inj (front.symm.trans head)
    have tagZero := Packet.connect.inj (congrArg Prod.snd same)
    subst tag
    subst rest
    change (wake (G.incident peer) G.weight st).level ≤ 0 at guard
    rw [wakeEqual] at guard
    exact Or.inr (Or.inl ⟨Nat.eq_zero_of_le_zero guard,replacement⟩)


end DistributedAlgorithms.GHS.Protocol


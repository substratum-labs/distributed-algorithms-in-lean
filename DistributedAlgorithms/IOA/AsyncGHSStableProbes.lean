import DistributedAlgorithms.IOA.AsyncGHSEndpointControl
import DistributedAlgorithms.IOA.AsyncGHSFirstRejection

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A ready same-core Test that is serviced on the current test slot. -/
def CrossedRetry
    (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (j : Nat) (i : Node) (p : Port) : Prop :=
  ∃ t l f tail, r.events.get? j = some (.internal i (),t) ∧
    (r.stateAt j (.inl i)).inbox = (p,.test l f) :: tail ∧
    let warmed := wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
    l ≤ warmed.level ∧ f = warmed.core ∧ warmed.testing = some p

omit [DecidableEq Node] [DecidableEq Port] in
private theorem probe_keeps_marks (ports : List Port) (weight : Port → Nat) (s : State Port) :
    (probe ports weight s).status = s.status := by
  unfold probe
  split
  · unfold relayReport
    split
    · split <;> rfl
    · rfl
  · rfl

omit [DecidableEq Node] [DecidableEq Port] in
private theorem probe_only_tests_basic (ports : List Port) (weight : Port → Nat) (s : State Port)
    {p : Port} (slot : (probe ports weight s).testing = some p) : s.status p = .basic := by
  unfold probe at slot
  split at slot
  · unfold relayReport at slot
    split at slot
    · split at slot <;> cases slot
    · cases slot
  · rename_i q chosen
    have equal : q = p := Option.some.inj slot
    rw [←equal]
    exact beq_iff_eq.mp (List.mem_filter.mp (least_spec weight chosen).1).2

omit [DecidableEq Node] in
theorem reject_basic_is_nonbasic (s : State Port) (p : Port) :
    (rejectBasic s p).status p ≠ .basic := by
  unfold rejectBasic
  split <;> simp_all

omit [DecidableEq Node] in
private theorem wake_keeps_test_slot (ports : List Port) (weight : Port → Nat) (s : State Port) :
    (wake ports weight s).testing = s.testing := by
  unfold wake
  split
  · split <;> rfl
  · rfl

private theorem crossed_retry_on_stable_status (run : r.IsExecution (network G))
    {i j p} (retry : CrossedRetry G r j i p)
    (unchanged : (r.stateAt (j+1) (.inl i)).status p = (r.stateAt j (.inl i)).status p) :
    (r.stateAt j (.inl i)).testing = some p ∧ HasBranch (r.stateAt j) i p ∧
      (r.stateAt (j+1) (.inl i)).testing ≠ some p := by
  obtain ⟨t,l,f,tail,event,head,ready,same,pending⟩ := retry
  let rest : State Port := {r.stateAt j (.inl i) with inbox := tail}
  let warm := wake (G.incident i) G.weight rest
  have handled := service_head_effect run.2 event head
  have wakeSlot : (r.stateAt j (.inl i)).testing = some p :=
    (wake_keeps_test_slot (G.incident i) G.weight rest).symm.trans pending
  have shape : t (.inl i) = probe (G.incident i) G.weight (rejectBasic warm p) := by
    rw [handled]
    change receiveTest (G.incident i) G.weight rest p l f = _
    change l ≤ warm.level at ready
    change f = warm.core at same
    change warm.testing = some p at pending
    unfold receiveTest
    change (if l > warm.level then _ else _) = _
    rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right (not_not_intro same),ite_eq_left pending]
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have nonbasic : (t (.inl i)).status p ≠ .basic := by
    rw [shape,probe_keeps_marks]
    exact reject_basic_is_nonbasic warm p
  refine ⟨wakeSlot,?_,?_⟩
  · rw [post] at unchanged
    have marked : (r.stateAt j (.inl i)).status p ≠ .basic :=
      fun basic => nonbasic (unchanged.trans basic)
    have unrejected := active_port_unrejected_invariant.stateAt run j i p wakeSlot
    change (r.stateAt j (.inl i)).status p = .branch
    cases hs : (r.stateAt j (.inl i)).status p <;> simp_all
  · intro slot
    rw [post,shape] at slot
    exact reject_basic_is_nonbasic warm p (probe_only_tests_basic _ _ _ slot)

private theorem branch_slot_absence_persists (run : r.IsExecution (network G))
    {i p a b} (ordered : a ≤ b) (branch : HasBranch (r.stateAt a) i p)
    (absent : (r.stateAt a (.inl i)).testing ≠ some p) :
    (r.stateAt b (.inl i)).testing ≠ some p := by
  induction ordered with
  | refl => exact absent
  | @step n before ih =>
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨act,t⟩ := hit
      have step := network_active_slot_step (i := i) (run.2 n act t event)
      have still := branch_persists run.2 (Nat.le_trans before (Nat.le_succ n)) branch
      have post : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [post] at still ⊢
      intro slot
      rcases step p slot with ⟨old,_⟩ | basic
      · exact ih old
      · exact Status.noConfusion (still.symm.trans basic)

/-- Once statuses are stable, each process and port can contribute
at most one crossed Test retry. It retires a Branch slot permanently. -/
private theorem stable_crossed_retries_unique (run : r.IsExecution (network G))
    {i p first last} (earlier : first < last)
    (firstRetry : CrossedRetry G r first i p) (laterRetry : CrossedRetry G r last i p)
    (firstStable : (r.stateAt (first+1) (.inl i)).status p =
      (r.stateAt first (.inl i)).status p)
    (lastStable : (r.stateAt (last+1) (.inl i)).status p =
      (r.stateAt last (.inl i)).status p) : False := by
  obtain ⟨_,branch,cleared⟩ := crossed_retry_on_stable_status run firstRetry firstStable
  have still := branch_persists run.2 (Nat.le_succ first) branch
  have absent := branch_slot_absence_persists run (show first+1 ≤ last from earlier) still cleared
  exact absent (crossed_retry_on_stable_status run laterRetry lastStable).1

/-- All actual crossed Test retries after status stabilization are
bounded in time, without any assumption on delivery timing. -/
theorem stable_crossed_retry_indices_bounded [Finite Node] [Finite Port]
    (run : r.IsExecution (network G)) {b : Nat}
    (stable : ∀ j, b ≤ j → ∀ i p, (r.stateAt j (.inl i)).status p = (r.stateAt b (.inl i)).status p) :
    ∃ cutoff, ∀ j ≥ cutoff, ∀ i p, ¬ CrossedRetry G r j i p := by
  classical
  let events := {j : Nat | b ≤ j ∧ ∃ i p, CrossedRetry G r j i p}
  let slot (j : events) : Node × Port := ⟨j.property.2.choose,j.property.2.choose_spec.choose⟩
  have atSlot (j : events) : CrossedRetry G r j.val (slot j).1 (slot j).2 :=
    j.property.2.choose_spec.choose_spec
  have equalStatus {n} (after : b ≤ n) (i : Node) (p : Port) :
      (r.stateAt (n+1) (.inl i)).status p = (r.stateAt n (.inl i)).status p :=
    (stable (n+1) (after.trans (Nat.le_succ n)) i p).trans (stable n after i p).symm
  have inj : Function.Injective slot := by
    intro j k same
    have first := atSlot j
    have second := atSlot k
    rw [←same] at second
    apply Subtype.ext
    rcases lt_trichotomy j.val k.val with less | equal | greater
    · exact (stable_crossed_retries_unique run less first second
        (equalStatus j.property.1 _ _) (equalStatus k.property.1 _ _)).elim
    · exact equal
    · exact (stable_crossed_retries_unique run greater second first
        (equalStatus k.property.1 _ _) (equalStatus j.property.1 _ _)).elim
  let finite : Finite events := Finite.of_injective slot inj
  obtain ⟨last,upper⟩ := (Set.toFinite events).bddAbove
  let cutoff := max b (last+1)
  refine ⟨cutoff,fun j after i p retry => ?_⟩
  have known : j ≤ last := upper ⟨(le_max_left b (last+1)).trans after,i,p,retry⟩
  exact (Nat.not_lt_of_ge known) ((le_max_right b (last+1)).trans after)

/-- A late explicit Reject retry after marks stabilize can only
answer a Test sent before the stable boundary. -/
theorem stable_reject_traces_test_before_boundary
    (run : r.IsExecution (network G)) {b j i p t tail}
    (after : b ≤ j)
    (stable : ∀ n, b ≤ n → (r.stateAt n (.inl i)).status p = (r.stateAt b (.inl i)).status p)
    (service : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.reject) :: tail) :
    ∃ n < b, ∃ l f u, r.events.get? n = some (.send p (.test l f),u) := by
  have changed := service_head_effect run.2 service head
  have nonbasic : (t (.inl i)).status p ≠ .basic := by
    rw [changed]
    change (probe (G.incident i) G.weight (rejectBasic {r.stateAt j (.inl i) with inbox := tail} p)).status p ≠ .basic
    rw [probe_keeps_marks]
    exact reject_basic_is_nonbasic _ _
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,service]
  rw [←post,stable _ (after.trans (Nat.le_succ j))] at nonbasic
  obtain ⟨owner,n,_,l,f,u,sent⟩ := inbox_reject_has_earlier_test run (head ▸ List.mem_cons_self ..)
  refine ⟨n,?_,l,f,u,sent⟩
  by_contra! afterStart
  have wasBasic := sent_test_uses_basic run sent
  rw [owner,stable n afterStart] at wasBasic
  exact nonbasic wasBasic

private theorem sent_test_has_actual_staging_window (run : r.IsExecution (network G))
    {n e l f t} (sent : r.events.get? n = some (.send e (.test l f),t)) :
    ∃ j < n, ∃ u p packet tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,packet) :: tail ∧
      ProbeOrigin (G.incident (G.source e)) G.weight {r.stateAt j (.inl (G.source e)) with inbox := tail}
        p packet e l f ∧
      ∀ k, j < k → k ≤ n → (e,Packet.test l f) ∈ (r.stateAt k (.inl (G.source e))).outbox := by
  obtain ⟨j,prior,a,u,event,fresh,window⟩ :=
    staged_packet_has_stable_window run n (sent_packet_in_outbox run sent)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) prior).1
  have part : Participates (process G (G.source e)) (r.stateAt j (.inl (G.source e))) a
      (u (.inl (G.source e))) := (run.2 j a u event).2 (.inl (G.source e))
  unfold Participates at part
  split at part
  · exact (fresh (part ▸ staged)).elim
  · rcases local_outbox_origin
      (cause := fun s p m => ProbeOrigin (G.incident (G.source e)) G.weight s p m e l f)
      (fun _ => wake_no_test) (fun _ _ _ => dispatch_test_origin) part staged with
        old | ⟨p,packet,tail,rfl,head,origin⟩
    · exact (fresh old).elim
    · exact ⟨j,prior,u,p,packet,tail,event,head,origin,
        fun k after before => (window k after before).1⟩

section Fair

variable [Countable Node] [Countable Port] [Finite Node] [Finite Port]

/-- After port statuses and Initiate installations stabilize, every
sufficiently late Test send comes from a local explicit Reject retry,
whose causal Test predates the status stabilization point. -/
theorem late_test_send_requires_old_test_via_reject_after
    (fair : r.IsFairExecution (tasks G)) {b : Nat} (stageFloor : Nat)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (stable : ∀ h, b ≤ h → ∀ i p, (r.stateAt h (.inl i)).status p = (r.stateAt b (.inl i)).status p)
    (installFree : ∀ i h, b ≤ h → NoInstallation r i b h) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ e l f t, r.events.get? n = some (.send e (.test l f),t) →
      ∃ j, b ≤ j ∧ stageFloor ≤ j ∧ j < n ∧ ∃ u p tail,
        r.events.get? j = some (.internal (G.source e) (),u) ∧
        (r.stateAt j (.inl (G.source e))).inbox = (p,.reject) :: tail ∧
        ∃ k < b, ∃ level name v, r.events.get? k = some (.send p (.test level name),v) := by
  classical
  obtain ⟨crossEnd,noCross⟩ := stable_crossed_retry_indices_bounded fair.1 stable
  let start := max (max b crossEnd) stageFloor
  have flushEvery (i : Node) : ∃ h, start ≤ h ∧ (r.stateAt h (.inl i)).outbox = [] := by
    obtain ⟨h,outbox⟩ := fair_live_outbox_flush fair (first := start) (i := i) (fun k _ => live k i)
    exact ⟨h,outbox.empty_at_end⟩
  let emptyAt (i : Node) := (flushEvery i).choose
  obtain ⟨cutoff,upper⟩ := (Set.finite_range emptyAt).bddAbove
  refine ⟨cutoff,?_⟩
  intro n later e l f t sent
  let i := G.source e
  obtain ⟨j,prior,u,p,msg,tail,service,head,origin,persists⟩ :=
    sent_test_has_actual_staging_window fair.1 sent
  obtain ⟨fromStart,empty⟩ := (flushEvery i).choose_spec
  have afterStart : start ≤ j := by
    by_contra! tooEarly
    have cutoffForI : emptyAt i ≤ cutoff := upper ⟨i,rfl⟩
    have pending := persists (emptyAt i) (tooEarly.trans_le fromStart) (cutoffForI.trans later)
    change (e,Packet.test l f) ∈ (r.stateAt (emptyAt i) (.inl i)).outbox at pending
    change (r.stateAt (emptyAt i) (.inl i)).outbox = [] at empty
    simp [empty] at pending
  have afterB : b ≤ j := (le_max_left b crossEnd).trans ((le_max_left ..).trans afterStart)
  cases origin with
  | initiate =>
    exact (installFree i (j+1) (afterB.trans (Nat.le_succ j)) j afterB (Nat.lt_succ_self j)
      u p _ _ .searching tail service head).elim
  | reject =>
    exact ⟨j,afterB,(le_max_right ..).trans afterStart,prior,u,p,tail,service,head,
      stable_reject_traces_test_before_boundary fair.1 afterB (fun h after => stable h after i p)
        service head⟩
  | crossed ready same pending _ =>
    exact (noCross j ((le_max_right b crossEnd).trans ((le_max_left ..).trans afterStart)) i p
      ⟨u,_,_,tail,service,head,ready,same,pending⟩).elim


end Fair


end DistributedAlgorithms.GHS.Protocol


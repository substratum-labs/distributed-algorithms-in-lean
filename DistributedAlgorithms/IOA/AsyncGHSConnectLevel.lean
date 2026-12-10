import DistributedAlgorithms.IOA.AsyncGHSCoreState
import DistributedAlgorithms.IOA.AsyncGHSOutboxOrigin
import DistributedAlgorithms.IOA.AsyncGHSBranchPromotion

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

/-- A Connect in a process's staged outbox advertises its current level. -/
def StagedConnectLevel (s : State Port) : Prop :=
  ∀ p l, (p, Packet.connect l) ∈ s.outbox → l = s.level

private theorem emit_connect_level {s : State Port} {p : Port} {m : Packet}
    (old : StagedConnectLevel s) (added : ∀ l, m = .connect l → l = s.level) :
    StagedConnectLevel (emit s p m) := by
  intro q l mem
  rcases List.mem_append.mp mem with previous | fresh
  · exact old q l previous
  · exact added l (congrArg Prod.snd (List.mem_singleton.mp fresh)).symm

private theorem relay_connect_level {s : State Port} (old : StagedConnectLevel s) :
    StagedConnectLevel (relayReport s) := by
  unfold relayReport
  split
  · split
    · exact old
    · exact emit_connect_level old (by simp)
  · exact old

private theorem probe_connect_level {ports : List Port} {w : Port → Nat} {s : State Port}
    (old : StagedConnectLevel s) : StagedConnectLevel (probe ports w s) := by
  unfold probe
  split
  · exact relay_connect_level old
  · exact emit_connect_level old (by simp)

private theorem update_connect_level {s : State Port} {p : Port} {v : Option Nat}
    (old : StagedConnectLevel s) : StagedConnectLevel (updateBest s p v) := by
  unfold updateBest
  split <;> exact old

variable [DecidableEq Port]

private theorem wake_connect_level {ports : List Port} {w : Port → Nat} {s : State Port}
    (levelZero : s.phase = .asleep → s.level = 0) (old : StagedConnectLevel s) :
    StagedConnectLevel (wake ports w s) := by
  unfold wake
  split
  · rename_i asleep
    split
    · exact old
    · refine emit_connect_level ?_ (fun _ h => (Packet.connect.inj h).symm)
      intro p l mem
      exact (old p l mem).trans (levelZero asleep)
  · exact old

private theorem follow_connect_level {s : State Port} (old : StagedConnectLevel s) :
    StagedConnectLevel (followBest s) := by
  unfold followBest
  split
  · exact old
  · split
    · exact emit_connect_level old (by simp)
    · exact emit_connect_level old (fun _ h => (Packet.connect.inj h).symm)

private theorem reject_connect_level {s : State Port} {p : Port}
    (old : StagedConnectLevel s) : StagedConnectLevel (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact old

private theorem initiate_connect_level {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l f : Nat} {m : Mode} (empty : s.outbox = []) :
    StagedConnectLevel (receiveInitiate ports w s p l f m) := by
  have forwarded {q : Port} {k : Nat} {children : List Port}
      (found : (q, Packet.connect k) ∈ s.outbox ++ children.map (fun d => (d, Packet.initiate l f m))) :
      k = l := by
    rw [empty, List.nil_append] at found
    obtain ⟨_, _, eq⟩ := List.mem_map.mp found
    cases congrArg Prod.snd eq
  unfold receiveInitiate
  dsimp only
  split
  · exact probe_connect_level (fun _ _ => forwarded)
  · exact fun _ _ => forwarded

private theorem connect_service_level {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} (levelZero : s.phase = .asleep → s.level = 0) (old : StagedConnectLevel s) :
    StagedConnectLevel (receiveConnect ports w s p l) := by
  have awake : StagedConnectLevel (wake ports w s) := wake_connect_level levelZero old
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact awake
    · split <;> exact emit_connect_level awake (by simp)
  · split
    · exact awake
    · exact emit_connect_level awake (by simp)

private theorem test_service_level {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} {f : Option Nat}
    (levelZero : s.phase = .asleep → s.level = 0) (old : StagedConnectLevel s) :
    StagedConnectLevel (receiveTest ports w s p l f) := by
  have awake : StagedConnectLevel (wake ports w s) := wake_connect_level levelZero old
  unfold receiveTest
  dsimp only
  split
  · exact awake
  · split
    · exact emit_connect_level awake (by simp)
    · split
      · exact probe_connect_level (reject_connect_level awake)
      · exact emit_connect_level (reject_connect_level awake) (by simp)

private theorem report_service_level {s : State Port} {p : Port} {v : Option Nat}
    (old : StagedConnectLevel s) : StagedConnectLevel (receiveReport s p v) := by
  unfold receiveReport
  split
  · exact relay_connect_level (update_connect_level old)
  · split
    · exact old
    · split
      · exact follow_connect_level old
      · split <;> exact old

private theorem dispatch_connect_level {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {m : Packet} (levelZero : s.phase = .asleep → s.level = 0)
    (empty : s.outbox = []) : StagedConnectLevel (dispatch ports w s p m) := by
  have old : StagedConnectLevel s := by simp [StagedConnectLevel, empty]
  cases m with
  | connect => exact connect_service_level levelZero old
  | initiate => exact initiate_connect_level empty
  | test => exact test_service_level levelZero old
  | accept => exact relay_connect_level (update_connect_level old)
  | reject => exact probe_connect_level (reject_connect_level old)
  | report => exact report_service_level old
  | changeRoot => exact follow_connect_level old

variable {G : Links Node Port}

private theorem local_staged_connect_level {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) (levelZero : s.phase = .asleep → s.level = 0)
    (sound : StagedConnectLevel s) : StagedConnectLevel t := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact sound
    · exact wake_connect_level levelZero sound
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact sound
  | send =>
    obtain ⟨_,_,_,head,rfl⟩ := step
    exact fun p l mem => sound p l (head ▸ List.mem_cons_of_mem _ mem)
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,empty,rfl⟩ := step
    cases head : s.inbox with
    | nil => simpa only [handle,head] using sound
    | cons packet tail =>
      obtain ⟨p,m⟩ := packet
      simp only [handle,head]
      exact dispatch_connect_level levelZero empty

variable [DecidableEq Node]

theorem staged_connect_level_invariant :
    (network G).IsInvariant (fun s => ∀ i, StagedConnectLevel (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have initialized : s (.inl i) = initial := init (.inl i)
    simp [initialized, StagedConnectLevel,initial]
  · intro s a t reachable old step i
    have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]
      exact old i
    · have asleepZero : (s (.inl i)).phase = .asleep → (s (.inl i)).level = 0 :=
        fun asleep => coreless_level_invariant s reachable i (sleeping_core_invariant s reachable i asleep)
      exact local_staged_connect_level part asleepZero (old i)

/-- A physical Connect send advertises its sender's actual level at send. -/
theorem sent_connect_advertises_level {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n p l t}
    (event : r.events.get? n = some (.send p (.connect l),t)) :
    l = (r.stateAt n (.inl (G.source p))).level :=
  staged_connect_level_invariant.stateAt run n _ p l (sent_packet_in_outbox run event)

theorem wake_keeps_level_of_sleep_zero {ports : List Port} {w : Port → Nat} {s : State Port}
    (sleepZero : s.phase = .asleep → s.level = 0) :
    (wake ports w s).level = s.level := by
  unfold wake
  split
  · rename_i asleep
    split
    · rfl
    · exact (sleepZero asleep).symm
  · rfl

omit [DecidableEq Node] in
private theorem local_outbox_blocks_changes {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) (queued : s.outbox ≠ [])
    (sleepZero : s.phase = .asleep → s.level = 0) :
    t.level = s.level ∧ t.testing = s.testing := by
  cases a with
  | respond _ x => exact x.elim
  | internal j x =>
    cases x
    exact (queued step.2.2.2.2.1).elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact ⟨rfl,rfl⟩
    · refine ⟨wake_keeps_level_of_sleep_zero sleepZero, ?_⟩
      unfold wake
      split
      · split <;> rfl
      · rfl
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact ⟨rfl,rfl⟩
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact ⟨rfl,rfl⟩

theorem staged_outbox_keeps_snapshot
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {n i a t} (event : r.events.get? n = some (a,t))
    (queued : (r.stateAt n (.inl i)).outbox ≠ []) :
    (t (.inl i)).level = (r.stateAt n (.inl i)).level ∧
      (t (.inl i)).testing = (r.stateAt n (.inl i)).testing := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
    (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
    exact ⟨rfl,rfl⟩
  · exact local_outbox_blocks_changes part queued
      (fun asleep => coreless_level_invariant.stateAt run n i
        (sleeping_core_invariant.stateAt run n i asleep))

/-- From the latest insertion of a staged packet to observation, the
process's level and live probe slot remain those at its generation's poststate. -/
theorem staged_packet_has_stable_window
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    (n : Nat) {i : Node} {p : Port} {m : Packet}
    (queued : (p,m) ∈ (r.stateAt n (.inl i)).outbox) :
    ∃ j < n, ∃ a t, r.events.get? j = some (a,t) ∧
      (p,m) ∉ (r.stateAt j (.inl i)).outbox ∧
      ∀ k, j < k → k ≤ n → (p,m) ∈ (r.stateAt k (.inl i)).outbox ∧
        (r.stateAt k (.inl i)).level = (t (.inl i)).level ∧
        (r.stateAt k (.inl i)).testing = (t (.inl i)).testing := by
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,initialized,initial] at queued
  | succ n ih =>
    have extend (earlier : (p,m) ∈ (r.stateAt n (.inl i)).outbox)
        (level : (r.stateAt (n+1) (.inl i)).level = (r.stateAt n (.inl i)).level)
        (slot : (r.stateAt (n+1) (.inl i)).testing = (r.stateAt n (.inl i)).testing) :
        ∃ j < n+1, ∃ a t, r.events.get? j = some (a,t) ∧
          (p,m) ∉ (r.stateAt j (.inl i)).outbox ∧
          ∀ k, j < k → k ≤ n+1 → (p,m) ∈ (r.stateAt k (.inl i)).outbox ∧
            (r.stateAt k (.inl i)).level = (t (.inl i)).level ∧
            (r.stateAt k (.inl i)).testing = (t (.inl i)).testing := by
      obtain ⟨j, before, a, t, event, absent, window⟩ := ih earlier
      refine ⟨j, before.trans (Nat.lt_succ_self n), a,t,event,absent,?_⟩
      intro k start finish
      rcases Nat.lt_or_eq_of_le finish with beforeLast | rfl
      · exact window k start (Nat.le_of_lt_succ beforeLast)
      · obtain ⟨_, oldLevel, oldSlot⟩ := window n before le_rfl
        exact ⟨queued,level.trans oldLevel,slot.trans oldSlot⟩
    cases event : r.events.get? n with
    | none =>
      have same : r.stateAt (n+1) = r.stateAt n := by simp only [Path.stateAt,event]
      exact extend (same ▸ queued)
        (congrArg (fun s : Config Node Port => (s (.inl i)).level) same)
        (congrArg (fun s : Config Node Port => (s (.inl i)).testing) same)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      by_cases previous : (p,m) ∈ (r.stateAt n (.inl i)).outbox
      · have nonempty : (r.stateAt n (.inl i)).outbox ≠ [] := by
          intro empty
          simp [empty] at previous
        obtain ⟨level,slot⟩ := staged_outbox_keeps_snapshot run event nonempty
        exact extend previous (next.symm ▸ level) (next.symm ▸ slot)
      · refine ⟨n,Nat.lt_succ_self n,a,t,event,previous,?_⟩
        intro k start finish
        have eq : k = n+1 := by omega
        subst k
        exact ⟨queued,
          congrArg (fun s : Config Node Port => (s (.inl i)).level) next,
          congrArg (fun s : Config Node Port => (s (.inl i)).testing) next⟩

/-- The physical send closes an actual staged Connect window. Its port is
Branch and its level is the advertised one throughout that window. The live
slot is exactly the slot at the generating event's poststate. -/
theorem sent_connect_has_staging_snapshot
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {n p l t} (event : r.events.get? n = some (.send p (.connect l),t)) :
    let i := G.source p
    ∃ j < n, ∃ a u, r.events.get? j = some (a,u) ∧
      (p,Packet.connect l) ∉ (r.stateAt j (.inl i)).outbox ∧
      ∀ k, j < k → k ≤ n →
        (p,Packet.connect l) ∈ (r.stateAt k (.inl i)).outbox ∧
        (r.stateAt k (.inl i)).status p = .branch ∧ (r.stateAt k (.inl i)).level = l ∧
        (r.stateAt k (.inl i)).testing = (u (.inl i)).testing := by
  obtain ⟨j, before, a, u, generated, absent, window⟩ :=
    staged_packet_has_stable_window run n (sent_packet_in_outbox run event)
  refine ⟨j,before,a,u,generated,absent,?_⟩
  intro k after earlier
  obtain ⟨queued, _, slot⟩ := window k after earlier
  exact ⟨queued,network_connect_sound.stateAt run k _ p l queued,
    (staged_connect_level_invariant.stateAt run k _ p l queued).symm,slot⟩

/-- A buffered Connect advertises the physical sender's earlier level,
at the send that supplied that particular inbox direction. -/
theorem inbox_connect_has_level_witness
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {n i p l} (queued : (p,.connect l) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ ∃ j < n, ∃ t,
      r.events.get? j = some (.send (G.reverse p) (.connect l),t) ∧
      (r.stateAt j (.inl (G.target p))).level = l ∧
      HasBranch (r.stateAt j) (G.target p) (G.reverse p) := by
  obtain ⟨owner, k, receivedEarlier, t, received⟩ := inbox_packet_has_receive run n queued
  obtain ⟨j, sentEarlier, u, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  have level := (sent_connect_advertises_level run sent).symm
  have marked := sent_connect_has_branch run sent
  rw [G.source_reverse p] at level marked
  exact ⟨owner,j,sentEarlier.trans receivedEarlier,u,sent,level,marked⟩

/-- An absorption-driven live promotion has a strictly lower-level sender
at its actual earlier Connect send. A best-hop driven promotion retains its
separate actual triggering packet. -/
theorem live_promotion_has_level_or_best_hop
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {n i p} (promotion : LiveBranchPromotion r n i p) :
    let s := r.stateAt promotion.index (.inl i)
    (∃ j < promotion.index, ∃ l t,
      r.events.get? j = some (.send (G.reverse p) (.connect l),t) ∧
      (r.stateAt j (.inl (G.target p))).level = l ∧ l < s.level ∧
      HasBranch (r.stateAt j) (G.target p) (G.reverse p)) ∨
    (s.bestHop = some p ∧ ∃ q packet tail,
      s.inbox = (q,packet) :: tail ∧
      (packet = .changeRoot ∨ ∃ v, packet = .report v ∧ s.parent = some q ∧
        s.phase ≠ .searching ∧ improves s.bestWeight v = true)) := by
  obtain ⟨q, packet, tail, _, head, cause⟩ := live_promotion_absorbs_or_follows_best run promotion
  rcases cause with ⟨l, rfl, rfl, lower⟩ | ⟨best, trigger⟩
  · have buffered : (q, Packet.connect l) ∈ (r.stateAt promotion.index (.inl i)).inbox :=
      head ▸ List.mem_cons_self ..
    obtain ⟨_, j, earlier, t, event, level, marked⟩ := inbox_connect_has_level_witness run buffered
    exact Or.inl ⟨j,earlier,l,t,event,level,lower,marked⟩
  · exact Or.inr ⟨best,q,packet,tail,head,trigger⟩

/-- An already-Branch port cannot acquire a new live test slot. If the
slot is live on that port at a later index it was live the entire time. -/
theorem active_slot_backtracks_on_branch
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {m n : Nat} {i : Node} {p : Port} (before : m ≤ n)
    (marked : HasBranch (r.stateAt m) i p)
    (live : (r.stateAt n (.inl i)).testing = some p) :
    (r.stateAt m (.inl i)).testing = some p := by
  induction before with
  | refl => exact live
  | @step k previous ih =>
    apply ih
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using live
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      have stepped := run.2 k a t event
      have active : (t (.inl i)).testing = some p := next ▸ live
      rcases (network_active_slot_step stepped) p active with ⟨old, _⟩ | basic
      · exact old
      · have markedNow : HasBranch t i p :=
          network_keeps_branch stepped (branch_persists run.2 previous marked)
        change (t (.inl i)).status p = .branch at markedNow
        rw [markedNow] at basic
        cases basic

/-- When absorption promotes one live slot while the reverse slot is live
at observation, the remote probe already existed when it sent Connect. -/
theorem live_promotion_reverse_slot_trace
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {n i p} (promotion : LiveBranchPromotion r n i p)
    (reverseLive : (r.stateAt n (.inl (G.target p))).testing = some (G.reverse p)) :
    let s := r.stateAt promotion.index (.inl i)
    (∃ j < promotion.index, ∃ l t,
      r.events.get? j = some (.send (G.reverse p) (.connect l),t) ∧
      (r.stateAt j (.inl (G.target p))).level = l ∧ l < s.level ∧
      ∀ k, j ≤ k → k ≤ n → (r.stateAt k (.inl (G.target p))).testing = some (G.reverse p)) ∨
    (s.bestHop = some p ∧ ∃ q packet tail,
      s.inbox = (q,packet) :: tail ∧
      (packet = .changeRoot ∨ ∃ v, packet = .report v ∧ s.parent = some q ∧
        s.phase ≠ .searching ∧ improves s.bestWeight v = true)) := by
  rcases live_promotion_has_level_or_best_hop run promotion with
    ⟨j, earlier, l, t, sent, level, lower, marked⟩ | followed
  · refine Or.inl ⟨j,earlier,l,t,sent,level,lower,?_⟩
    intro k after before
    exact active_slot_backtracks_on_branch run before (branch_persists run.2 after marked) reverseLive
  · exact Or.inr followed


end DistributedAlgorithms.GHS.Protocol


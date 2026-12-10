import DistributedAlgorithms.IOA.AsyncHSSafety
import Mathlib.Data.Nat.Find

/-! Fair progress and election in asynchronous Hirschberg–Sinclair. -/
namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Packet)

open scoped DistributedAlgorithms.AsyncHS

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

def NoStops (r : Path (Config n) (Act n)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i, t)

private abbrev SendAt (r : Path (Config n) (Act n)) (e : Edge n) (k : Nat) : Prop :=
  ∃ p t, r.events.get? k = some (.send e p, t)

def sendTask (uid : Fin n → Nat) (e : Edge n) : (tasks uid).Task :=
  ⟨.inl e.1, .send e.2⟩

private theorem send_occurs {r : Path (Config n) (Act n)} {e : Edge n} {k : Nat}
    (occurs : r.TaskOccurs (tasks uid) (sendTask uid e) k) : SendAt r e k := by
  obtain ⟨a,t,hit,member⟩ := occurs
  change (processTasks uid e.1).member (.send e.2) a at member
  cases a
  case' send edge p => obtain ⟨i,d⟩ := edge
  all_goals simp [processTasks] at member
  obtain ⟨rfl, same⟩ := member
  cases same
  exact ⟨_,t,hit⟩

private theorem send_enabled {s : Config n} {e : Edge n}
    (waiting : (node s e.1).pending e.2 ≠ []) (active : (node s e.1).stopped = false) :
    (tasks uid).Enabled (sendTask uid e) s := by
  obtain ⟨i,d⟩ := e
  cases head : (node s i).pending d with
  | nil => exact (waiting head).elim
  | cons p tail =>
    apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
      (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inl i) (.send d)).2
    exact ⟨.send (i,d) p, {node s i with pending := Function.update (node s i).pending d tail},
      ⟨rfl,rfl⟩, rfl, active, tail, head, rfl⟩

private theorem stopped_step {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (i : Fin n) (notStop : a ≠ .stop i) :
    (node t i).stopped = (node s i).stopped := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node step other]
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | stop i => exact (notStop rfl).elim
    | send e p =>
      obtain ⟨i,d⟩ := e
      obtain ⟨_,_,_,changed⟩ := send_node step
      simp only [affectedNode]
      rw [changed]
    | receive e p =>
      simp only [affectedNode]
      rw [receive_node step]
      unfold incoming
      split <;> rfl
    | internal i u =>
      cases u
      simp only [affectedNode]
      rw [(advance_node step).2.2]
      rfl
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node step).2.2.2]

theorem never_stopped {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) (i : Fin n) (k : Nat) :
    (node (r.stateAt k) i).stopped = false := by
  induction k with
  | zero => exact congrArg Local.stopped (initial_node run.1 i)
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt, hit] using ih
    | some pair =>
      obtain ⟨a,t⟩ := pair
      rw [Path.poststate hit, stopped_step (run.2 _ _ _ hit) i]
      · exact ih
      · rintro rfl
        exact live k i t hit

private theorem pending_prefix {s t : Config n} {a : Act n} (i : Fin n) (d : HS.Side)
    (step : (network uid).step s a t) (noSend : ∀ p, a ≠ .send (i,d) p) :
    (node s i).pending d <+: (node t i).pending d := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node step other]
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | stop i =>
      simp only [affectedNode]
      rw [stop_node step]
    | send e p =>
      obtain ⟨i,port⟩ := e
      obtain ⟨_,rest,_,changed⟩ := send_node step
      simp only [affectedNode]
      rw [changed]
      change (node s i).pending d <+: Function.update (node s i).pending port rest d
      have otherPort : d ≠ port := by
        rintro rfl
        exact noSend p rfl
      rw [Function.update_of_ne otherPort]
    | receive e p =>
      simp only [affectedNode]
      rw [receive_node step]
      unfold incoming
      split
      · rfl
      · exact ⟨_, rfl⟩
    | internal i u =>
      cases u
      simp only [affectedNode]
      rw [(advance_node step).2.2]
      exact ⟨_, rfl⟩
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node step).2.2.2]

private theorem pending_until_send {r : Path (Config n) (Act n)}
    (legal : r.Legal (network uid)) {e : Edge n} {a b : Nat} (le : a ≤ b)
    (quiet : ∀ j, a ≤ j → j < b → ¬ SendAt r e j) :
    (node (r.stateAt a) e.1).pending e.2 <+: (node (r.stateAt b) e.1).pending e.2 := by
  induction le with
  | refl => rfl
  | @step k le ind =>
    have prior := ind (fun j lo hi => quiet j lo (by omega))
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt, hit] using prior
    | some pair =>
      obtain ⟨label,t⟩ := pair
      rw [Path.poststate hit]
      refine prior.trans (pending_prefix e.1 e.2 (legal _ _ _ hit) ?_)
      intro p eq
      subst label
      exact quiet k le (Nat.lt_succ_self _) ⟨p,t,hit⟩

private theorem first_send_after {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {e : Edge n} {a : Nat}
    (waiting : (node (r.stateAt a) e.1).pending e.2 ≠ []) :
    ∃ j ≥ a, SendAt r e j ∧ ∀ k, a ≤ k → k < j → ¬ SendAt r e k := by
  classical
  have occurs : ∃ j, a ≤ j ∧ SendAt r e j := by
    rcases run.2 (sendTask uid e) with acts | off
    · obtain ⟨j, le, hit⟩ := acts a
      exact ⟨j, le, send_occurs hit⟩
    · by_contra! absent
      obtain ⟨j, le, disabled⟩ := off a
      obtain ⟨extra, extension⟩ := pending_until_send run.1.2 le
        (fun k lo _ ⟨p,t,hit⟩ => absent k lo p t hit)
      have nonempty : (node (r.stateAt j) e.1).pending e.2 ≠ [] := by
        intro empty
        rw [empty, List.append_eq_nil_iff] at extension
        exact waiting extension.1
      exact disabled (send_enabled nonempty (never_stopped run.1 live e.1 j))
  have first := Nat.find_spec occurs
  refine ⟨Nat.find occurs, first.1, first.2, ?_⟩
  intro k lo before hit
  exact Nat.find_min occurs before ⟨lo,hit⟩

/-- A fixed waiting packet eventually leaves its own port queue. -/
theorem pending_eventually_sent {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {e : Edge n}
    {a p : Nat} {packet : Packet} (waiting : ((node (r.stateAt a) e.1).pending e.2)[p]? = some packet) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.send e packet, t) := by
  obtain ⟨i,d⟩ := e
  induction p generalizing a with
  | zero =>
    have nonempty : (node (r.stateAt a) i).pending d ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨p,t,send⟩, quiet⟩ := first_send_after run live (e := (i,d)) nonempty
    obtain ⟨extra, extension⟩ := pending_until_send run.1.2 le quiet
    obtain ⟨_,_,head,_⟩ := send_node (run.1.2 _ _ _ send)
    have before : 0 < ((node (r.stateAt a) i).pending d).length :=
      (List.getElem?_eq_some_iff.mp waiting).1
    have same : p = packet := by
      rw [head] at extension
      have entry := congrArg (fun (xs : List Packet) => xs[0]?) extension
      rw [List.getElem?_append_left before, waiting] at entry
      exact (Option.some.inj entry).symm
    exact ⟨j, le, t, same ▸ send⟩
  | succ p ind =>
    have nonempty : (node (r.stateAt a) i).pending d ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨q,t,send⟩, quiet⟩ := first_send_after run live (e := (i,d)) nonempty
    obtain ⟨extra, extension⟩ := pending_until_send run.1.2 le quiet
    obtain ⟨_, tail, head, after⟩ := send_node (run.1.2 _ _ _ send)
    have before := (List.getElem?_eq_some_iff.mp waiting).1
    have next : ((node (r.stateAt (j+1)) i).pending d)[p]? = some packet := by
      rw [Path.poststate send, after]
      change (Function.update (node (r.stateAt j) i).pending d tail d)[p]? = some packet
      rw [Function.update_self]
      have entry := congrArg (fun (xs : List Packet) => xs[p+1]?) (extension.trans head)
      rw [List.getElem?_append_left before, waiting] at entry
      exact entry.symm
    obtain ⟨k, larger, u, hit⟩ := ind next
    exact ⟨k, by omega, u, hit⟩

theorem pending_eventually_delivered {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {e : Edge n}
    {a : Nat} {packet : Packet} (waiting : packet ∈ (node (r.stateAt a) e.1).pending e.2) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e packet, t) := by
  obtain ⟨i, index⟩ := List.mem_iff_getElem?.1 waiting
  obtain ⟨sent, after, s, occurred⟩ := pending_eventually_sent run live (e := e) index
  obtain ⟨k, later, t, delivered, _⟩ := PointToPoint.network_send_eventually_received
    (endpoints uid) (processTasks uid) r e run occurred
  exact ⟨k, by omega, t, delivered⟩

/-- Follow an actual pending maximum probe through a prefix of a phase.
Each hop follows from weak fairness on its port and its FIFO link. -/
theorem maximum_probe_hop {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side}
    (launched : Packet.out (uid top) phase dir (2^phase-1) ∈ (node (r.stateAt a) top).pending dir)
    (h : Nat) (withinRing : h < n) (withinPhase : h < 2^phase) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some
      (.receive (HS.directedOffset top dir h, dir) (.out (uid top) phase dir (2^phase-1-h)), t) := by
  induction h with
  | zero =>
    simpa [HS.directedOffset_zero] using
      pending_eventually_delivered run live (e := (top, dir)) launched
  | succ h ind =>
    obtain ⟨k, after, t, received⟩ := ind (by omega) (by omega)
    have dest : topology.target (HS.directedOffset top dir h, dir) =
        HS.directedOffset top dir (h+1) := HS.directedOffset_forward _ _ _ (by omega)
    have update := receive_node (run.1.2 _ _ _ received)
    have active := never_stopped run.1 live (HS.directedOffset top dir (h+1)) k
    rw [dest] at update
    have notOwn : uid top ≠ uid (HS.directedOffset top dir (h+1)) :=
      fun eq => HS.directedOffset_ne top dir (h+1) (by omega) withinRing (distinct eq.symm)
    have larger : ¬ uid top < uid (HS.directedOffset top dir (h+1)) :=
      Nat.not_lt_of_ge (maximal _)
    have remains : 2^phase-1-h ≠ 0 := by omega
    have pending : Packet.out (uid top) phase dir (2^phase-1-(h+1)) ∈
        (node (r.stateAt (k+1)) (HS.directedOffset top dir (h+1))).pending dir := by
      rw [Path.poststate received, update]
      have arithmetic : 2^phase-1-h-1 = 2^phase-1-(h+1) := by omega
      simp [incoming, active, HS.receive, notOwn, larger, remains, appendOut, arithmetic]
    obtain ⟨j, later, u, delivered⟩ := pending_eventually_delivered run live
      (e := (HS.directedOffset top dir (h+1),dir)) pending
    exact ⟨j, by omega, u, delivered⟩

/-- In a phase with radius at least the ring size, the maximum sees its
outbound probe come back, before it can become a reply. -/
theorem maximum_long_probe_elects {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side} (long : n ≤ 2^phase)
    (launched : Packet.out (uid top) phase dir (2^phase-1) ∈ (node (r.stateAt a) top).pending dir) :
    ∃ k ≥ a, (node (r.stateAt k) top).search.elected = true := by
  have proper : n-1 < n := by have := NeZero.ne n; omega
  obtain ⟨k, after, t, received⟩ :=
    maximum_probe_hop distinct run live maximal launched (n-1) proper (by omega)
  have dest : topology.target (HS.directedOffset top dir (n-1), dir) = top := by
    change HS.route (HS.directedOffset top dir (n-1)) dir = top
    rw [HS.directedOffset_forward _ _ _ proper, show n-1+1 = n by omega]
    cases dir <;> simp [HS.directedOffset]
  have update := receive_node (run.1.2 _ _ _ received)
  rw [dest] at update
  refine ⟨k+1, by omega, ?_⟩
  rw [Path.poststate received, update]
  simp [incoming, never_stopped run.1 live top k, HS.receive]

/-- A queued reply at a positive directed distance shorter than a lap
is delivered back to its origin through actual reverse-port actions. -/
theorem reply_returns {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {origin : Fin n} {phase : Nat} {dir : HS.Side}
    (h : Nat) (proper : h+1 < n) {a : Nat}
    (waiting : Packet.reply (uid origin) phase dir ∈
      (node (r.stateAt a) (HS.directedOffset origin dir (h+1))).pending dir.reverse) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some
      (.receive (HS.directedOffset origin dir 1, dir.reverse) (.reply (uid origin) phase dir), t) := by
  induction h generalizing a with
  | zero =>
    exact pending_eventually_delivered run live
      (e := (HS.directedOffset origin dir 1, dir.reverse)) waiting
  | succ h ind =>
    obtain ⟨k, after, t, received⟩ := pending_eventually_delivered run live
      (e := (HS.directedOffset origin dir (h+1+1),dir.reverse)) waiting
    have dest : topology.target (HS.directedOffset origin dir (h+1+1),dir.reverse) =
        HS.directedOffset origin dir (h+1) :=
      HS.directedOffset_backward _ _ _ (by omega)
    have active := never_stopped run.1 live (HS.directedOffset origin dir (h+1)) k
    have notOwn : uid origin ≠ uid (HS.directedOffset origin dir (h+1)) :=
      fun eq => HS.directedOffset_ne origin dir (h+1) (by omega) (by omega) (distinct eq.symm)
    have update := receive_node (run.1.2 _ _ _ received)
    rw [dest] at update
    have next : Packet.reply (uid origin) phase dir ∈
        (node (r.stateAt (k+1)) (HS.directedOffset origin dir (h+1))).pending dir.reverse := by
      rw [Path.poststate received, update]
      simp [incoming, active, HS.receive, notOwn, appendOut]
    obtain ⟨j,later,u,delivered⟩ := ind (by omega) next
    exact ⟨j,by omega,u,delivered⟩

/-- At a short radius a launched maximum probe obtains a matching return packet,
regardless of the states or phase counters of intermediate processes. -/
theorem maximum_short_probe_replies {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side} (short : 2^phase < n)
    (launched : Packet.out (uid top) phase dir (2^phase-1) ∈ (node (r.stateAt a) top).pending dir) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some
      (.receive (HS.directedOffset top dir 1, dir.reverse) (.reply (uid top) phase dir), t) := by
  have pos := Nat.two_pow_pos phase
  obtain ⟨k, after, t, received⟩ :=
    maximum_probe_hop distinct run live maximal launched (2^phase-1) (by omega) (by omega)
  have dest : topology.target (HS.directedOffset top dir (2^phase-1),dir) =
      HS.directedOffset top dir (2^phase) := by
    change HS.route (HS.directedOffset top dir (2^phase-1)) dir = _
    rw [HS.directedOffset_forward _ _ _ (by omega), show 2^phase-1+1 = 2^phase by omega]
  have active := never_stopped run.1 live (HS.directedOffset top dir (2^phase)) k
  have notOwn : uid top ≠ uid (HS.directedOffset top dir (2^phase)) :=
    fun eq => HS.directedOffset_ne top dir _ pos short (distinct eq.symm)
  have larger : ¬ uid top < uid (HS.directedOffset top dir (2^phase)) :=
    Nat.not_lt_of_ge (maximal _)
  have update := receive_node (run.1.2 _ _ _ received)
  rw [dest] at update
  have pending : Packet.reply (uid top) phase dir ∈
      (node (r.stateAt (k+1)) (HS.directedOffset top dir (2^phase))).pending dir.reverse := by
    rw [Path.poststate received, update]
    simp [incoming, active, HS.receive, notOwn, larger, appendOut]
  have waiting : Packet.reply (uid top) phase dir ∈
      (node (r.stateAt (k+1)) (HS.directedOffset top dir (2^phase-1+1))).pending dir.reverse := by
    rw [show 2^phase-1+1 = 2^phase by omega]
    exact pending
  obtain ⟨j, later, u, returned⟩ := reply_returns distinct run live (2^phase-1) (by omega) waiting
  exact ⟨j, by omega, u, returned⟩

/-- Within one phase, positive acknowledgments and election latch.
Advancing exactly one phase enqueues both new outbound probes. -/
theorem phase_step {s t : Config n} {a : Act n} (actual : (network uid).step s a t)
    (i : Fin n) :
    ((node t i).search.phase = (node s i).search.phase ∧
      ((node s i).search.leftAck = true → (node t i).search.leftAck = true) ∧
      ((node s i).search.rightAck = true → (node t i).search.rightAck = true) ∧
      ((node s i).search.elected = true → (node t i).search.elected = true)) ∨
    (a = .internal i () ∧ (node s i).search.elected = false ∧
      (node t i).search.phase = (node s i).search.phase + 1 ∧
      ∀ d, Packet.out (uid i) (node t i).search.phase d (2^(node t i).search.phase-1) ∈
        (node t i).pending d) := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node actual other]
    exact Or.inl ⟨rfl, id, id, id⟩
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | stop i =>
      simp only [affectedNode]
      rw [stop_node actual]
      exact Or.inl ⟨rfl, id, id, id⟩
    | send e p =>
      obtain ⟨i,d⟩ := e
      obtain ⟨_,_,_,changed⟩ := send_node actual
      simp only [affectedNode]
      rw [changed]
      exact Or.inl ⟨rfl, id, id, id⟩
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node actual).2.2.2]
      exact Or.inl ⟨rfl, id, id, id⟩
    | internal i u =>
      cases u
      obtain ⟨_, ⟨leftAck, rightAck, unelected⟩, changed⟩ := advance_node actual
      simp only [affectedNode]
      refine Or.inr ⟨True.intro,unelected,?_,?_⟩
      · simp [changed, nextPhase, HS.finish, leftAck, rightAck, unelected]
      · intro d
        cases d <;>
          simp [changed, nextPhase, HS.finish, leftAck, rightAck, unelected, appendOut, HS.probes]
    | receive e p =>
      simp only [affectedNode]
      rw [receive_node actual]
      apply Or.inl
      unfold incoming
      split
      · exact ⟨rfl, id, id, id⟩
      · cases p with
        | out identifier k d remaining =>
          simp only [HS.receive]
          split
          · exact ⟨rfl,id,id,fun _ => rfl⟩
          · split
            · exact ⟨rfl,id,id,id⟩
            · split <;> exact ⟨rfl,id,id,id⟩
        | reply identifier k d =>
          simp only [HS.receive]
          split
          · split
            · cases d
              · exact ⟨rfl,fun _ => rfl,id,id⟩
              · exact ⟨rfl,id,fun _ => rfl,id⟩
            · exact ⟨rfl,id,id,id⟩
          · exact ⟨rfl,id,id,id⟩

abbrev AnnounceAt (r : Path (Config n) (Act n)) (i : Fin n) (k : Nat) : Prop :=
  ∃ t, r.events.get? k = some (.respond i (), t)

def advanceTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task :=
  ⟨.inl i, .advancePhase⟩

def announceTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task :=
  ⟨.inl i, .announce⟩

private theorem advance_occurs {r : Path (Config n) (Act n)} {i : Fin n} {k : Nat}
    (hit : r.TaskOccurs (tasks uid) (advanceTask uid i) k) :
    ∃ t, r.events.get? k = some (.internal i (), t) := by
  obtain ⟨a,t,event,member⟩ := hit
  change (processTasks uid i).member .advancePhase a at member
  cases a
  case' send e _ => cases e
  all_goals simp [processTasks] at member
  rename_i j u
  cases u
  obtain rfl := member
  exact ⟨t,event⟩

private theorem announce_occurs {r : Path (Config n) (Act n)} {i : Fin n} {k : Nat}
    (hit : r.TaskOccurs (tasks uid) (announceTask uid i) k) : AnnounceAt r i k := by
  obtain ⟨a,t,event,member⟩ := hit
  change (processTasks uid i).member .announce a at member
  cases a
  case' send e _ => cases e
  all_goals simp [processTasks] at member
  rename_i j u
  cases u
  obtain rfl := member
  exact ⟨t,event⟩

private theorem advance_enabled {s : Config n} {i : Fin n}
    (live : (node s i).stopped = false) (acks : ready (node s i)) :
    (tasks uid).Enabled (advanceTask uid i) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inl i) .advancePhase).2
  exact ⟨.internal i (), nextPhase (uid i) (node s i), ⟨rfl,rfl⟩, rfl, live, acks, rfl⟩

private theorem announce_enabled {s : Config n} {i : Fin n}
    (live : (node s i).stopped = false) (elected : (node s i).search.elected = true)
    (unreported : (node s i).reported = false) : (tasks uid).Enabled (announceTask uid i) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inl i) .announce).2
  exact ⟨.respond i (), {node s i with reported := true}, ⟨rfl,rfl⟩, rfl, live, elected,
    unreported, rfl⟩

theorem phase_mono {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    (i : Fin n) {a b : Nat} (later : a ≤ b) :
    (node (r.stateAt a) i).search.phase ≤ (node (r.stateAt b) i).search.phase := by
  apply Path.preserves_from run.2
    (Q := fun s => (node (r.stateAt a) i).search.phase ≤ (node s i).search.phase) _ later
    (Nat.le_refl _)
  intro s label t move lower
  rcases phase_step move i with ⟨same,_,_,_⟩ | ⟨_,_,next,_⟩ <;> omega

private theorem elected_stays {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {i : Fin n} {a b : Nat} (later : a ≤ b) (elected : (node (r.stateAt a) i).search.elected = true) :
    (node (r.stateAt b) i).search.elected = true := by
  apply Path.preserves_from run.2
    (Q := fun s => (node s i).search.elected = true) _ later elected
  intro s label t move selected
  rcases phase_step move i with ⟨_,_,_,keeps⟩ | ⟨_,notElected,_,_⟩
  · exact keeps selected
  · rw [notElected] at selected
    contradiction

private def acknowledged (s : Local) : HS.Side → Prop
  | .left => s.search.leftAck = true
  | .right => s.search.rightAck = true

private theorem ack_stays_or_advances {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {i : Fin n} {a b phase : Nat} {dir : HS.Side}
    (later : a ≤ b) (current : (node (r.stateAt a) i).search.phase = phase)
    (ack : acknowledged (node (r.stateAt a) i) dir) :
    phase < (node (r.stateAt b) i).search.phase ∨ acknowledged (node (r.stateAt b) i) dir := by
  have invariant := Path.preserves_from run.2
    (Q := fun s => phase < (node s i).search.phase ∨
      ((node s i).search.phase = phase ∧ acknowledged (node s i) dir)) ?_ later
    (Or.inr ⟨current, ack⟩)
  · exact invariant.imp_right And.right
  · intro s label t move h
    rcases phase_step move i with ⟨same,keepLeft,keepRight,_⟩ | ⟨_,_,next,_⟩
    · rcases h with greater | ⟨atPhase,hasAck⟩
      · exact Or.inl (same ▸ greater)
      · refine Or.inr ⟨same.trans atPhase,?_⟩
        cases dir
        · exact keepLeft hasAck
        · exact keepRight hasAck
    · exact Or.inl (by rcases h with greater | ⟨atPhase,_⟩ <;> omega)

private theorem return_ack {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    (live : NoStops r) {i : Fin n} {k phase : Nat} {dir : HS.Side} {t : Config n}
    (still : (node (r.stateAt k) i).search.phase = phase)
    (hit : r.events.get? k = some
      (.receive (HS.directedOffset i dir 1, dir.reverse) (.reply (uid i) phase dir),t)) :
    (node (r.stateAt (k+1)) i).search.phase = phase ∧
      acknowledged (node (r.stateAt (k+1)) i) dir := by
  have target : topology.target (HS.directedOffset i dir 1, dir.reverse) = i := by
    change HS.route (HS.directedOffset i dir 1) dir.reverse = i
    rw [HS.directedOffset_backward i dir 0 (Nat.pos_of_ne_zero (NeZero.ne n)),
      HS.directedOffset_zero]
  have changed := receive_node (run.2 _ _ _ hit)
  rw [target] at changed
  rw [Path.poststate hit, changed]
  cases dir <;> simp [acknowledged, incoming, never_stopped run live i k, HS.receive, still]

/-- Both fresh phase probes are pending at this boundary. -/
def launchedAt (r : Path (Config n) (Act n)) (i : Fin n) (phase a : Nat) : Prop :=
  (node (r.stateAt a) i).search.phase = phase ∧
    ∀ d, Packet.out (uid i) phase d (2^phase-1) ∈ (node (r.stateAt a) i).pending d

private theorem successor_launch {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {i : Fin n} {phase a b : Nat}
    (current : (node (r.stateAt a) i).search.phase = phase) (later : a ≤ b)
    (past : phase < (node (r.stateAt b) i).search.phase) :
    ∃ k, launchedAt (uid := uid) r i (phase+1) k := by
  induction later with
  | refl => omega
  | @step j order ind =>
    by_cases already : phase < (node (r.stateAt j) i).search.phase
    · exact ind already
    have same : (node (r.stateAt j) i).search.phase = phase := by
      have mono := phase_mono run i order
      omega
    cases hit : r.events.get? j with
    | none => simp [Path.stateAt, hit, same] at past
    | some pair =>
      obtain ⟨label,t⟩ := pair
      rw [Path.poststate hit] at past
      rcases phase_step (run.2 _ _ _ hit) i with ⟨unchanged,_,_,_⟩ | ⟨_,_,next,new⟩
      · omega
      · have phaseNext := next.trans (congrArg (·+1) same)
        refine ⟨j+1,?_⟩
        unfold launchedAt
        rw [Path.poststate hit]
        exact ⟨phaseNext, phaseNext ▸ new⟩

/-- A launched short phase either leads to election or launches the next one.
The two actual return events are joined at a common path boundary. -/
theorem short_phase_progress {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {phase a : Nat} (short : 2^phase < n) (launched : launchedAt (uid := uid) r top phase a) :
    (∃ k, (node (r.stateAt k) top).search.elected = true) ∨
      ∃ k, launchedAt (uid := uid) r top (phase+1) k := by
  classical
  by_cases finished : ∃ k, (node (r.stateAt k) top).search.elected = true
  · exact Or.inl finished
  right
  suffices past : ∃ j ≥ a, phase < (node (r.stateAt j) top).search.phase by
    obtain ⟨j, after, advanced⟩ := past
    exact successor_launch run.1 launched.1 after advanced
  by_contra! noAdvance
  have same (j : Nat) (later : a ≤ j) : (node (r.stateAt j) top).search.phase = phase := by
    have monotone := phase_mono run.1 top later
    have first := launched.1
    have upper := noAdvance j later
    omega
  obtain ⟨j, afterj, leftState, leftHit⟩ :=
    maximum_short_probe_replies distinct run live maximal short (launched.2 .left)
  obtain ⟨k, afterk, rightState, rightHit⟩ :=
    maximum_short_probe_replies distinct run live maximal short (launched.2 .right)
  have leftAck := return_ack run.1 live (same j afterj) leftHit
  have rightAck := return_ack run.1 live (same k afterk) rightHit
  let boundary := max (j+1) (k+1)
  have after : a ≤ boundary := by
    exact le_trans (by omega : a ≤ j+1) (Nat.le_max_left ..)
  have readyAfter (m : Nat) (later : boundary ≤ m) : ready (node (r.stateAt m) top) := by
    have left := ack_stays_or_advances run.1
      (le_trans (Nat.le_max_left (j+1) (k+1)) later) leftAck.1 leftAck.2
    have right := ack_stays_or_advances run.1
      (le_trans (Nat.le_max_right (j+1) (k+1)) later) rightAck.1 rightAck.2
    have cap := noAdvance m (le_trans after later)
    refine ⟨left.resolve_left (Nat.not_lt_of_ge cap), right.resolve_left (Nat.not_lt_of_ge cap), ?_⟩
    cases test : (node (r.stateAt m) top).search.elected
    · rfl
    · exact (finished ⟨m,test⟩).elim
  rcases run.2 (advanceTask uid top) with occurs | disabled
  · obtain ⟨m, later, happens⟩ := occurs boundary
    obtain ⟨t, change⟩ := advance_occurs happens
    rcases phase_step (run.1.2 _ _ _ change) top with ⟨unchanged,_,_,_⟩ | ⟨_,_,next,_⟩
    · have readyNow := (advance_node (run.1.2 _ _ _ change)).2
      obtain ⟨⟨lAck, rAck, unelected⟩, update⟩ := readyNow
      simp [update, nextPhase, HS.finish, lAck, rAck, unelected] at unchanged
    · have before := same m (le_trans after later)
      have atNext := same (m+1) (by omega)
      rw [Path.poststate change] at atNext
      omega
  · obtain ⟨m, later, off⟩ := disabled boundary
    exact off (advance_enabled (never_stopped run.1 live top m) (readyAfter m later))

private theorem initial_launch {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (i : Fin n) : launchedAt (uid := uid) r i 0 0 := by
  unfold launchedAt
  change (node r.start i).search.phase = 0 ∧ _
  change _ ∧ ∀ d, Packet.out (uid i) 0 d (2^0-1) ∈ (node r.start i).pending d
  rw [initial_node run.1]
  refine ⟨rfl,?_⟩
  intro d
  cases d <;> simp [initial, appendOut, HS.probes]

/-- The maximum reaches election on every fair execution without stops.
The finite ring size bounds the proof's search for a sufficient phase. -/
theorem maximum_eventually_elected {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top) :
    ∃ k, (node (r.stateAt k) top).search.elected = true := by
  by_contra noElection
  have launches (phase : Nat) : ∃ k, launchedAt (uid := uid) r top phase k := by
    induction phase with
    | zero => exact ⟨0,initial_launch run.1 top⟩
    | succ phase ind =>
      obtain ⟨a, launched⟩ := ind
      by_cases short : 2^phase < n
      · exact (short_phase_progress distinct run live maximal short launched).resolve_left noElection
      · obtain ⟨k, _, elected⟩ :=
          maximum_long_probe_elects distinct run live maximal (by omega) (launched.2 .right)
        exact (noElection ⟨k,elected⟩).elim
  obtain ⟨a, launched⟩ := launches n
  obtain ⟨k, _, elected⟩ :=
    maximum_long_probe_elects distinct run live maximal (Nat.le_of_lt Nat.lt_two_pow_self)
      (launched.2 .right)
  exact noElection ⟨k,elected⟩

private theorem reported_changes {s t : Config n} {a : Act n}
    (move : (network uid).step s a t) (i : Fin n) (quiet : a ≠ .respond i ()) :
    (node t i).reported = (node s i).reported := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node move other]
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | respond i u =>
      cases u
      exact (quiet rfl).elim
    | send e p =>
      obtain ⟨i,d⟩ := e
      obtain ⟨_,_,_,changed⟩ := send_node move
      simp only [affectedNode]
      rw [changed]
    | receive e p =>
      simp only [affectedNode]
      rw [receive_node move]
      unfold incoming
      split <;> rfl
    | internal i u =>
      cases u
      simp only [affectedNode]
      rw [(advance_node move).2.2]
      rfl
    | stop i =>
      simp only [affectedNode]
      rw [stop_node move]

private theorem reported_has_announcement {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {i : Fin n} {k : Nat}
    (reported : (node (r.stateAt k) i).reported = true) :
    ∃ j < k, AnnounceAt r i j := by
  induction k with
  | zero =>
    change (node r.start i).reported = true at reported
    rw [initial_node run.1] at reported
    contradiction
  | succ k ind =>
    cases hit : r.events.get? k with
    | none =>
      have earlier : (node (r.stateAt k) i).reported = true := by
        simpa [Path.stateAt, hit] using reported
      obtain ⟨j, before, spoke⟩ := ind earlier
      exact ⟨j,by omega,spoke⟩
    | some pair =>
      obtain ⟨a,t⟩ := pair
      by_cases said : a = .respond i ()
      · subst a
        exact ⟨k,by omega,t,hit⟩
      · rw [Path.poststate hit, reported_changes (run.2 _ _ _ hit) i said] at reported
        obtain ⟨j, before, spoke⟩ := ind reported
        exact ⟨j,by omega,spoke⟩

/-- In every failure-free fair execution with distinct identifiers, the
maximum eventually performs its actual announcement output. -/
theorem maximum_eventually_announces {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top) :
    ∃ j, AnnounceAt r top j := by
  obtain ⟨a, elected⟩ := maximum_eventually_elected distinct run live maximal
  rcases run.2 (announceTask uid top) with occurs | off
  · obtain ⟨j, _, hit⟩ := occurs a
    exact ⟨j,announce_occurs hit⟩
  · obtain ⟨j, larger, disabled⟩ := off a
    cases report : (node (r.stateAt j) top).reported
    · exact (disabled (announce_enabled (never_stopped run.1 live top j)
        (elected_stays run.1 larger elected) report)).elim
    · obtain ⟨k, _, earlier⟩ := reported_has_announcement run.1 report
      exact ⟨k,earlier⟩

/-- Exactly one output announces a leader on a fair execution without stops. -/
theorem elects_unique_maximum {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top) :
    ∃ j, AnnounceAt r top j ∧ ∀ i k, AnnounceAt r i k → i = top ∧ k = j := by
  obtain ⟨j,t,spoke⟩ := maximum_eventually_announces distinct run live maximal
  refine ⟨j,⟨t,spoke⟩,?_⟩
  rintro i k ⟨s,also⟩
  exact unique_announcement distinct run.1 also spoke

end DistributedAlgorithms.AsyncHS

import DistributedAlgorithms.IOA.AsyncLCRSafety
import Mathlib.Data.Nat.Find

/-! In a failure-free fair execution, the maximum ID traverses the ring. -/
namespace DistributedAlgorithms.AsyncLCR

open IOA
open DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

def NoStops (r : Path (Config n) (Act n)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i, t)

abbrev SendAt (r : Path (Config n) (Act n)) (i : Fin n) (k : Nat) : Prop :=
  ∃ v t, r.events.get? k = some (.send i v, t)

abbrev AnnounceAt (r : Path (Config n) (Act n)) (i : Fin n) (k : Nat) : Prop :=
  ∃ t, r.events.get? k = some (.respond i (), t)

def sendTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task :=
  ⟨.inl i, false⟩

def announceTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task :=
  ⟨.inl i, true⟩

private theorem send_occurs_iff {r : Path (Config n) (Act n)} {i : Fin n} {k : Nat} :
    r.TaskOccurs (tasks uid) (sendTask uid i) k ↔ SendAt r i k := by
  constructor
  · rintro ⟨a, t, hit, member⟩
    change (processTasks uid i).member false a at member
    cases a <;> simp [processTasks] at member
    obtain rfl := member
    exact ⟨_, t, hit⟩
  · rintro ⟨v,t,hit⟩
    exact ⟨.send i v, t, hit, rfl, rfl⟩

private theorem announce_occurs_iff {r : Path (Config n) (Act n)} {i : Fin n} {k : Nat} :
    r.TaskOccurs (tasks uid) (announceTask uid i) k ↔ AnnounceAt r i k := by
  constructor
  · rintro ⟨a, t, hit, member⟩
    change (processTasks uid i).member true a at member
    cases a <;> simp [processTasks] at member
    obtain rfl := member
    exact ⟨t, hit⟩
  · rintro ⟨t,hit⟩
    exact ⟨.respond i (), t, hit, rfl, rfl⟩

private theorem send_enabled {s : Config n} {i : Fin n}
    (pending : (node s i).pending ≠ []) (active : (node s i).status ≠ .stopped) :
    (tasks uid).Enabled (sendTask uid i) s := by
  cases head : (node s i).pending with
  | nil => exact (pending head).elim
  | cons v tail =>
    apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
      (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inl i) false).2
    exact ⟨.send i v, {node s i with pending := tail}, ⟨rfl, rfl⟩, rfl, active, head, rfl⟩

private theorem announce_enabled {s : Config n} {i : Fin n}
    (chosen : (node s i).status = .chosen) : (tasks uid).Enabled (announceTask uid i) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inl i) true).2
  exact ⟨.respond i (), {node s i with status := .reported}, ⟨rfl, rfl⟩, rfl, chosen, rfl⟩

theorem never_stopped {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) (i : Fin n) (k : Nat) :
    (node (r.stateAt k) i).status ≠ .stopped := by
  induction k with
  | zero =>
    have state : node r.start i = ⟨[uid i], .searching⟩ := run.1 (.inl i)
    change (node r.start i).status ≠ .stopped
    simp [state]
  | succ k ih =>
    cases h : r.events.get? k with
    | none => simpa [Path.stateAt, h] using ih
    | some pair =>
      rcases pair with ⟨a,t⟩
      rw [Path.poststate h]
      rcases status_step i (run.2 _ _ _ h) with same | ⟨rfl, _⟩ | ⟨_, _, status⟩ | ⟨_, status⟩
      · rwa [same]
      · exact (live k i t h).elim
      · simp [status]
      · simp [status]

private theorem pending_until_send {r : Path (Config n) (Act n)}
    (legal : r.Legal (network uid)) {i : Fin n} {a b : Nat} (le : a ≤ b)
    (quiet : ∀ j, a ≤ j → j < b → ¬ SendAt r i j) :
    (node (r.stateAt a) i).pending <+: (node (r.stateAt b) i).pending := by
  induction le with
  | refl => exact ⟨[], by simp⟩
  | @step k le ih =>
    have pref := ih (fun j lo hi => quiet j lo (by omega))
    cases h : r.events.get? k with
    | none => simpa [Path.stateAt, h] using pref
    | some pair =>
      rcases pair with ⟨label,t⟩
      rw [Path.poststate h]
      apply pref.trans
      apply pending_prefix i (legal _ _ _ h)
      intro v hs
      subst label
      exact quiet k le (Nat.lt_succ_self _) ⟨v,t,h⟩

private theorem first_send_after {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {i : Fin n} {a : Nat}
    (waiting : (node (r.stateAt a) i).pending ≠ []) :
    ∃ j ≥ a, SendAt r i j ∧ ∀ k, a ≤ k → k < j → ¬ SendAt r i k := by
  classical
  have occurs : ∃ j, a ≤ j ∧ SendAt r i j := by
    rcases run.2 (sendTask uid i) with acts | off
    · obtain ⟨j, le, hit⟩ := acts a
      exact ⟨j, le, send_occurs_iff.1 hit⟩
    · by_contra! absent
      obtain ⟨j, le, disabled⟩ := off a
      have pref := pending_until_send run.1.2 le (fun k lo _ ⟨v,t,event⟩ => absent k lo v t event)
      have nonempty : (node (r.stateAt j) i).pending ≠ [] := by
        obtain ⟨extra, extension⟩ := pref
        intro empty
        rw [empty, List.append_eq_nil_iff] at extension
        exact waiting extension.1
      exact disabled (send_enabled nonempty (never_stopped run.1 live i j))
  let j := Nat.find occurs
  have spec := Nat.find_spec occurs
  refine ⟨j, spec.1, spec.2, ?_⟩
  intro k lo before hit
  exact Nat.find_min occurs before ⟨lo,hit⟩

/-- An occurrence at queue index p is sent after the finitely many heads
ahead of it. Other processes may interleave and incoming IDs may append. -/
theorem pending_eventually_sent {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {i : Fin n}
    {a p : Nat} {v : Nat} (waiting : (node (r.stateAt a) i).pending[p]? = some v) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.send i v, t) := by
  induction p generalizing a with
  | zero =>
    have nonempty : (node (r.stateAt a) i).pending ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨m,t,send⟩, quiet⟩ := first_send_after run live nonempty
    have pref := pending_until_send run.1.2 le quiet
    obtain ⟨extra, ext⟩ := pref
    have before : 0 < (node (r.stateAt a) i).pending.length :=
      (List.getElem?_eq_some_iff.mp waiting).1
    have head := (send_node (run.1.2 j (.send i m) t send)).2.1
    rw [head] at ext
    have same : m = v := by
      have entry := congrArg (fun (xs : List Nat) => xs[0]?) ext
      rw [List.getElem?_append_left before, waiting] at entry
      exact (Option.some.inj entry).symm
    exact ⟨j, le, t, same ▸ send⟩
  | succ p ih =>
    have nonempty : (node (r.stateAt a) i).pending ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨m,t,send⟩, quiet⟩ := first_send_after run live nonempty
    obtain ⟨extra, ext⟩ := pending_until_send run.1.2 le quiet
    have before := (List.getElem?_eq_some_iff.mp waiting).1
    have head := (send_node (run.1.2 j (.send i m) t send)).2.1
    have next : (node (r.stateAt (j+1)) i).pending[p]? = some v := by
      rw [Path.poststate send]
      have entry := congrArg (fun (xs : List Nat) => xs[p+1]?) (ext.trans head)
      rw [List.getElem?_append_left before, waiting] at entry
      exact entry.symm
    obtain ⟨k, larger, u, hit⟩ := ih next
    exact ⟨k, by omega, u, hit⟩

theorem member_eventually_sent {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {i : Fin n} {a v : Nat}
    (waiting : v ∈ (node (r.stateAt a) i).pending) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.send i v, t) := by
  obtain ⟨p, index⟩ := List.mem_iff_getElem?.1 waiting
  exact pending_eventually_sent run live index

theorem relay_maximum {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : LCR.IsMaximum uid top) :
    ∀ d < n, ∃ a, uid top ∈ (node (r.stateAt a) (advance top d)).pending := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨0, ?_⟩
    rw [advance_zero]
    have start : node r.start top = ⟨[uid top], .searching⟩ := run.1.1 (.inl top)
    change uid top ∈ (node r.start top).pending
    simp [start]
  | succ d ih =>
    intro proper
    obtain ⟨a,waiting⟩ := ih (by omega)
    obtain ⟨j, _, s, send⟩ := member_eventually_sent run live waiting
    obtain ⟨k, _, t, delivered, _⟩ := PointToPoint.network_send_eventually_received
      (endpoints uid) (processTasks uid) r (advance top d) run send
    have nodeUpdate := receive_node (run.1.2 _ _ _ delivered)
    rw [advance_add] at nodeUpdate
    have different := before_lap_ne top (show 0 < d+1 by omega) proper
    have larger : uid (advance top (d+1)) < uid top :=
      lt_of_le_of_ne (maximal _) (fun eq => different (distinct eq))
    have active := never_stopped run.1 live (advance top (d+1)) k
    refine ⟨k+1, ?_⟩
    rw [Path.poststate delivered, nodeUpdate]
    simp [incoming, active, larger]

/-- Under failure-free weak fairness, the maximum announces after its
identifier travels through the ring and returns. -/
theorem maximum_eventually_announces {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : LCR.IsMaximum uid top) :
    ∃ k, AnnounceAt r top k := by
  by_contra! noAnnouncement
  have neverReported (k : Nat) : (node (r.stateAt k) top).status ≠ .reported := by
    induction k with
    | zero =>
      have start : node r.start top = ⟨[uid top], .searching⟩ := run.1.1 (.inl top)
      change (node r.start top).status ≠ .reported
      simp [start]
    | succ k ih =>
      cases h : r.events.get? k with
      | none => simpa [Path.stateAt, h] using ih
      | some pair =>
        rcases pair with ⟨a,t⟩
        rw [Path.poststate h]
        rcases status_step top (run.1.2 _ _ _ h) with same | ⟨_, status⟩ | ⟨rfl, _, _⟩ | ⟨_, status⟩
        · rwa [same]
        · simp [status]
        · exact (noAnnouncement k t h).elim
        · simp [status]
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨a, waiting⟩ := relay_maximum distinct run live maximal (n-1) (by omega)
  obtain ⟨j, _, s, send⟩ := member_eventually_sent run live waiting
  obtain ⟨k, _, t, delivered, _⟩ := PointToPoint.network_send_eventually_received
    (endpoints uid) (processTasks uid) r (advance top (n-1)) run send
  have nodeUpdate := receive_node (run.1.2 _ _ _ delivered)
  rw [advance_add, show n-1+1=n by omega, advance_lap] at nodeUpdate
  have selects : (node (r.stateAt (k+1)) top).status = .chosen := by
    rw [Path.poststate delivered, nodeUpdate]
    have active := never_stopped run.1 live top k
    have unreported := neverReported k
    cases prior : (node (r.stateAt k) top).status <;> simp_all [incoming]
  have stable (l : Nat) (after : k + 1 ≤ l) : (node (r.stateAt l) top).status = .chosen := by
    induction after with
    | refl => exact selects
    | @step i _ ih =>
      cases h : r.events.get? i with
      | none => simpa [Path.stateAt, h] using ih
      | some pair =>
        rcases pair with ⟨a,t⟩
        rw [Path.poststate h]
        rcases status_step top (run.1.2 _ _ _ h) with same | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨_, selected⟩
        · exact same.trans ih
        · exact (live i top t h).elim
        · exact (noAnnouncement i t h).elim
        · exact selected
  rcases run.2 (announceTask uid top) with acts | off
  · obtain ⟨l, _, event⟩ := acts (k+1)
    obtain ⟨u, hit⟩ := announce_occurs_iff.1 event
    exact noAnnouncement l u hit
  · obtain ⟨l, le, disabled⟩ := off (k+1)
    exact disabled (announce_enabled (stable l le))

section TimedCheckpoint

open scoped NNReal

variable {r : Path (Config n) (Act n)}
variable {bound : (tasks uid).Task → Option Duration} {time : Nat → ℝ≥0}

/-- The clock deadline for the send task bounds its first send from any
boundary at which its pending queue is nonempty. -/
theorem first_send_deadline (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {a : Nat} {d : Duration}
    (deadline : bound (sendTask uid i) = some d)
    (waiting : (node (r.stateAt a) i).pending ≠ []) :
    ∃ j ≥ a, SendAt r i j ∧ time (j + 1) ≤ time a + d.val ∧
      ∀ k, a ≤ k → k < j → ¬ SendAt r i k := by
  classical
  have enabled := send_enabled (uid := uid) waiting (never_stopped run live i a)
  obtain ⟨j, after, close, due, first⟩ := clock.firstClose deadline enabled
  have noneBefore k (lo : a ≤ k) (hi : k < j) : ¬ SendAt r i k := by
    intro send
    obtain ⟨label, state, event, mem⟩ := send_occurs_iff (uid := uid) |>.2 send
    exact first k lo hi ⟨label, state, event, Or.inl mem⟩
  refine ⟨j, after, ?_, due, noneBefore⟩
  by_contra quiet
  obtain ⟨label, state, event, served | off⟩ := close
  · exact quiet (send_occurs_iff.1 ⟨label, state, event, served⟩)
  · have noneThrough k (lo : a ≤ k) (hi : k < j + 1) : ¬ SendAt r i k := by
      by_cases earlier : k < j
      · exact noneBefore k lo earlier
      · rwa [show k = j by omega]
    have pref := pending_until_send run.2 (show a ≤ j + 1 by omega) noneThrough
    obtain ⟨extra, ext⟩ := pref
    have still : (node (r.stateAt (j+1)) i).pending ≠ [] := by
      intro empty
      rw [empty, List.append_eq_nil_iff] at ext
      exact waiting ext.1
    apply off
    rw [← Path.poststate event]
    exact send_enabled still (never_stopped run live i (j+1))

/-- A waiting occurrence at position p has at most p+1 sends' worth of
waiting time under the deadline for its own send task. -/
theorem pending_send_deadline (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {a p v : Nat} {d : Duration}
    (deadline : bound (sendTask uid i) = some d)
    (waiting : (node (r.stateAt a) i).pending[p]? = some v) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.send i v, t) ∧
      time (k+1) ≤ time a + (p+1) • d.val := by
  induction p generalizing a with
  | zero =>
    have nonempty : (node (r.stateAt a) i).pending ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨m,t,send⟩, due, quiet⟩ :=
      first_send_deadline run live clock deadline nonempty
    obtain ⟨extra, ext⟩ := pending_until_send run.2 le quiet
    have before : 0 < (node (r.stateAt a) i).pending.length :=
      (List.getElem?_eq_some_iff.mp waiting).1
    have head := (send_node (run.2 j (.send i m) t send)).2.1
    have entry := congrArg (fun (xs : List Nat) => xs[0]?) (ext.trans head)
    rw [List.getElem?_append_left before, waiting] at entry
    have same : m = v := (Option.some.inj entry).symm
    exact ⟨j, le, t, same ▸ send, by simpa using due⟩
  | succ p ih =>
    have nonempty : (node (r.stateAt a) i).pending ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨m,t,send⟩, due, quiet⟩ :=
      first_send_deadline run live clock deadline nonempty
    obtain ⟨extra, ext⟩ := pending_until_send run.2 le quiet
    have before := (List.getElem?_eq_some_iff.mp waiting).1
    have head := (send_node (run.2 j (.send i m) t send)).2.1
    have next : (node (r.stateAt (j+1)) i).pending[p]? = some v := by
      rw [Path.poststate send]
      have entry := congrArg (fun (xs : List Nat) => xs[p+1]?) (ext.trans head)
      rw [List.getElem?_append_left before, waiting] at entry
      exact entry.symm
    obtain ⟨k, later, u, hit, dueNext⟩ := ih next
    refine ⟨k, by omega, u, hit, dueNext.trans ?_⟩
    calc
      time (j+1) + (p+1) • d.val ≤ (time a + d.val) + (p+1) • d.val :=
        add_le_add due le_rfl
      _ = time a + (p+1+1) • d.val := by
        rw [succ_nsmul d.val (p+1)]
        ac_rfl

def arrivalTask (uid : Fin n → Nat) (e : Fin n) : (tasks uid).Task :=
  ⟨.inr e, ()⟩

abbrev ReceiveAt (r : Path (Config n) (Act n)) (e : Fin n) (k : Nat) : Prop :=
  ∃ v t, r.events.get? k = some (.receive e v, t)

private theorem arrival_occurs_iff {e : Fin n} {j : Nat} :
    r.TaskOccurs (tasks uid) (arrivalTask uid e) j ↔ ReceiveAt r e j := by
  constructor
  · rintro ⟨a,t,hit,member⟩
    change (∃ v : Nat, PointToPoint.port e a = some (.receive, v)) at member
    obtain ⟨v,h⟩ := member
    have same : a = (.receive e v : Act n) := by
      cases a <;> simp_all [PointToPoint.port]
    exact ⟨v,t,same ▸ hit⟩
  · rintro ⟨v,t,hit⟩
    refine ⟨.receive e v,t,hit,?_⟩
    change ∃ w : Nat, PointToPoint.port e (.receive e v : Act n) = some (.receive, w)
    exact ⟨v, by simp [PointToPoint.port]⟩

private theorem arrival_enabled {s : Config n} {e : Fin n} (nonempty : queue s e ≠ []) :
    (tasks uid).Enabled (arrivalTask uid e) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s (.inr e) ()).2
  cases h : queue s e with
  | nil => exact (nonempty h).elim
  | cons v tail =>
    refine ⟨.receive e v, tail, ?_, (.receive, v), ?_, ?_⟩
    · change ∃ w : Nat, PointToPoint.port e (.receive e v : Act n) = some (.receive, w)
      exact ⟨v, by simp [PointToPoint.port]⟩
    · simp [PointToPoint.port]
    · exact ⟨rfl,h⟩

private theorem queue_until_receive (legal : r.Legal (network uid))
    {e : Fin n} {a b : Nat} (le : a ≤ b)
    (quiet : ∀ j, a ≤ j → j < b → ¬ ReceiveAt r e j) :
    queue (r.stateAt a) e <+: queue (r.stateAt b) e := by
  induction le with
  | refl => exact ⟨[], by simp⟩
  | @step j le ih =>
    have pref := ih (fun i lo hi => quiet i lo (by omega))
    cases h : r.events.get? j with
    | none => simpa [Path.stateAt, h] using pref
    | some pair =>
      rcases pair with ⟨label,t⟩
      rw [Path.poststate h]
      apply pref.trans
      have step := legal j label t h
      cases label with
      | invoke _ x | internal _ x => exact x.elim
      | respond | stop =>
        rw [other_queue step rfl]
      | send d v =>
        by_cases same : d = e
        · subst d
          exact ⟨[v], (send_queue step).symm⟩
        · rw [other_queue step (by simp [messagesOn,same])]
      | receive d v =>
        have diff : d ≠ e := by
          intro eq
          subst d
          exact quiet j le (Nat.lt_succ_self _) ⟨v,t,h⟩
        rw [other_queue step (by simp [messagesOn,diff])]

/-- A nonempty channel supplies an actual receive before its delivery
deadline. The deadline bounds delivery of the current head. -/
theorem first_receive_deadline (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time) {e : Fin n} {a : Nat} {d : Duration}
    (deadline : bound (arrivalTask uid e) = some d)
    (waiting : queue (r.stateAt a) e ≠ []) :
    ∃ j ≥ a, ReceiveAt r e j ∧ time (j + 1) ≤ time a + d.val ∧
      ∀ k, a ≤ k → k < j → ¬ ReceiveAt r e k := by
  classical
  have enabled := arrival_enabled (uid := uid) waiting
  obtain ⟨j, after, close, due, first⟩ := clock.firstClose deadline enabled
  have noneBefore k (lo : a ≤ k) (hi : k < j) : ¬ ReceiveAt r e k := by
    intro receive
    obtain ⟨label, state, event, mem⟩ := arrival_occurs_iff (uid := uid) |>.2 receive
    exact first k lo hi ⟨label, state, event, Or.inl mem⟩
  refine ⟨j, after, ?_, due, noneBefore⟩
  by_contra quiet
  obtain ⟨label, state, event, served | off⟩ := close
  · exact quiet (arrival_occurs_iff.1 ⟨label, state, event, served⟩)
  · have noneThrough k (lo : a ≤ k) (hi : k < j + 1) : ¬ ReceiveAt r e k := by
      by_cases earlier : k < j
      · exact noneBefore k lo earlier
      · rwa [show k = j by omega]
    obtain ⟨extra, ext⟩ := queue_until_receive run.2 (show a ≤ j + 1 by omega) noneThrough
    have still : queue (r.stateAt (j+1)) e ≠ [] := by
      intro empty
      rw [empty, List.append_eq_nil_iff] at ext
      exact waiting ext.1
    apply off
    rw [← Path.poststate event]
    exact arrival_enabled still

/-- Once chosen, a process in a failure-free path must announce within
the bound of its announcement task. -/
theorem chosen_announce_deadline (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {a : Nat} {d : Duration}
    (deadline : bound (announceTask uid i) = some d)
    (chosen : (node (r.stateAt a) i).status = .chosen) :
    ∃ j ≥ a, AnnounceAt r i j ∧ time (j+1) ≤ time a + d.val := by
  classical
  have on := announce_enabled (uid := uid) chosen
  obtain ⟨j, lo, close, due, first⟩ := clock.firstClose deadline on
  have noEarlier k (ak : a ≤ k) (kj : k < j) : ¬ AnnounceAt r i k := by
    intro announces
    obtain ⟨label,s,hit,member⟩ := announce_occurs_iff (uid := uid) |>.2 announces
    exact first k ak kj ⟨label,s,hit,Or.inl member⟩
  refine ⟨j, lo, ?_, due⟩
  by_contra noAct
  obtain ⟨label,s,hit,member | disabled⟩ := close
  · exact noAct (announce_occurs_iff.1 ⟨label,s,hit,member⟩)
  · have quiet k (ak : a ≤ k) (kj : k < j+1) : ¬ AnnounceAt r i k := by
      by_cases prev : k < j
      · exact noEarlier k ak prev
      · rwa [show k = j by omega]
    have stays {k : Nat} (ak : a ≤ k) (kj : k ≤ j+1) :
        (node (r.stateAt k) i).status = .chosen := by
      induction ak with
      | refl => exact chosen
      | @step l le ih =>
        have prev : l ≤ j+1 := by omega
        cases ev : r.events.get? l with
        | none => simpa [Path.stateAt, ev] using ih prev
        | some pair =>
          rcases pair with ⟨action,t⟩
          rw [Path.poststate ev]
          rcases status_step i (run.2 _ _ _ ev) with same | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨_, selected⟩
          · exact same.trans (ih prev)
          · exact (live l i t ev).elim
          · exact (quiet l le (by omega) ⟨t,ev⟩).elim
          · exact selected
    apply disabled
    rw [← Path.poststate hit]
    exact announce_enabled (stays (by omega) le_rfl)

end TimedCheckpoint


end DistributedAlgorithms.AsyncLCR

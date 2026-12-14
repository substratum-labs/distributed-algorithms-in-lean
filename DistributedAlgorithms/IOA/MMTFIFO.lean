import DistributedAlgorithms.IOA.ReliableFIFO
import DistributedAlgorithms.IOA.MMT

/-! Chapter 23 MMT FIFO channel head deadline over `SerialFIFO.single M`,
following Lynch, *Distributed Algorithms*, §23.1, and MIT 6.852J lecture 25, slide 8.

The sole `Fin 1` local task contains every `receive` action with timing bounds
`[0, d]` (`0 < d`); `send` is an input action with no task, and `pass` is absent.
Because the task is enabled iff the queue is nonempty, the timing bound constrains
the current head of the queue. Sends preserve an existing head and its running
deadline. Receiving a head starts a new deadline when another message remains. -/

namespace DistributedAlgorithms.IOA.MMTFIFO

open SerialFIFO (Port)

/-- The MMT timed FIFO channel built directly on `SerialFIFO.single M`, placing all
`receive` actions in the sole `Fin 1` task with lower bound `0` and upper bound `d`. -/
def channel (M : Type) (d : Real) (hd : 0 < d) :
    MMT.Automaton (List M) (Port × M) 1 where
  base := SerialFIFO.single M
  task a :=
    match a.1 with
    | .receive => some 0
    | .send => none
    | .pass => none
  task_local := by
    intro a
    cases a with
    | mk p _ =>
      cases p with
      | send =>
        constructor
        · rintro ⟨_, h⟩
          cases h
        · rintro (h | h) <;> simp [SerialFIFO.single, SerialFIFO.channel] at h
      | pass =>
        constructor
        · rintro ⟨_, h⟩
          cases h
        · rintro (h | h) <;> simp [SerialFIFO.single, SerialFIFO.channel] at h
      | receive =>
        constructor
        · intro _
          exact Or.inl (by simp [SerialFIFO.single, SerialFIFO.channel])
        · intro _
          exact ⟨0, rfl⟩
  lower _ := 0
  upper _ := some d
  lower_nonneg _ := le_refl 0
  upper_pos _ _ hu := by
    cases hu
    exact hd
  lower_le_upper _ _ hu := by
    cases hu
    exact le_of_lt hd

theorem task_eq_some_iff {M : Type} {d : Real} {hd : 0 < d}
    (a : Port × M) (c : Fin 1) :
    (channel M d hd).task a = some c ↔ a.1 = .receive := by
  cases a with
  | mk p _ =>
    cases p with
    | send =>
      constructor
      · intro h; cases h
      · intro h; cases h
    | pass =>
      constructor
      · intro h; cases h
      · intro h; cases h
    | receive =>
      constructor
      · intro _; rfl
      · intro _; rw [show c = 0 from Subsingleton.elim _ _]; rfl

private theorem step_receive_mk {M : Type} (m : M) (t : List M) :
    (SerialFIFO.single M).step (m :: t) (.receive, m) t := by
  change (if Port.receive = Port.send then t = (m :: t) ++ [m]
    else Port.receive = Port.receive ∧ m :: t = m :: t)
  simp

/-- The sole receive task is enabled in a queue state iff the queue is nonempty. -/
theorem taskEnabled_iff_nonempty {M : Type} {d : Real} {hd : 0 < d}
    (q : List M) (c : Fin 1) :
    MMT.taskEnabled (channel M d hd) q c ↔ q ≠ [] := by
  constructor
  · rintro ⟨⟨p, m⟩, t, htask, hstep⟩ hq
    have hp : p = .receive := (task_eq_some_iff (p, m) c).mp htask
    subst hp
    have hrec : q = m :: t := ReliableFIFO.step_receive hstep
    rw [hq] at hrec
    cases hrec
  · intro hne
    cases q with
    | nil => exact False.elim (hne rfl)
    | cons m t =>
      exact ⟨(.receive, m), t, (task_eq_some_iff (.receive, m) c).mpr rfl,
        step_receive_mk m t⟩

theorem taskEnabled_cons {M : Type} {d : Real} {hd : 0 < d}
    (m : M) (t : List M) (c : Fin 1) :
    MMT.taskEnabled (channel M d hd) (m :: t) c :=
  (taskEnabled_iff_nonempty (m :: t) c).mpr (fun h => by cases h)

theorem not_taskEnabled_nil {M : Type} {d : Real} {hd : 0 < d} (c : Fin 1) :
    ¬ MMT.taskEnabled (channel M d hd) [] c := by
  intro hen
  exact (taskEnabled_iff_nonempty [] c).mp hen rfl

/-- A finite-upper task is enabled iff the queue is nonempty. -/
theorem hasEnabledFiniteTask_iff_nonempty {M : Type} {d : Real} {hd : 0 < d}
    (q : List M) :
    MMT.HasEnabledFiniteTask (channel M d hd) q ↔ q ≠ [] := by
  constructor
  · rintro ⟨c, _, hen, _⟩
    exact (taskEnabled_iff_nonempty q c).mp hen
  · intro hne
    exact ⟨0, d, (taskEnabled_iff_nonempty q 0).mpr hne, rfl⟩

/-- Having no enabled finite-upper task forces the channel queue to be empty. -/
theorem state_eq_nil_of_not_hasEnabledFiniteTask {M : Type} {d : Real} {hd : 0 < d}
    {q : List M} (h : ¬ MMT.HasEnabledFiniteTask (channel M d hd) q) :
    q = [] := by
  cases q with
  | nil => rfl
  | cons m t =>
    exact False.elim
      (h ((hasEnabledFiniteTask_iff_nonempty (m :: t)).mpr (fun hnil => by cases hnil)))

/-- Finite admissibility rules out stopping with a pending head. -/
theorem finiteAdmissible_queue_empty {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {es : List (MMT.TimedAction (Port × M))}
    (hadm : MMT.FiniteAdmissible (channel M d hd) cfg es cfg') :
    cfg'.state = [] :=
  state_eq_nil_of_not_hasEnabledFiniteTask hadm.2

/-- No timed step of `channel M d hd` has port `pass`. -/
theorem step_port_ne_pass {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    (h : MMT.Step (channel M d hd) cfg e cfg') :
    e.action.1 ≠ .pass := by
  intro hp
  have hact : e.action = (.pass, e.action.2) := Prod.ext hp rfl
  have hbase : (SerialFIFO.single M).step cfg.state e.action cfg'.state := h.base_step
  rw [hact] at hbase
  exact ReliableFIFO.step_pass hbase

/-- Every non-receive timed step of `channel M d hd` is a `send`. -/
theorem step_send_of_ne_receive {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    (h : MMT.Step (channel M d hd) cfg e cfg')
    (hne : e.action.1 ≠ .receive) :
    e.action.1 = .send := by
  cases hp : e.action.1 with
  | send => rfl
  | pass => exact False.elim (step_port_ne_pass h hp)
  | receive => exact False.elim (hne hp)

/-- A `send` step appends its payload to the tail of the queue. -/
theorem step_send_state {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    (h : MMT.Step (channel M d hd) cfg e cfg')
    (hsend : e.action.1 = .send) :
    cfg'.state = cfg.state ++ [e.action.2] := by
  have hact : e.action = (.send, e.action.2) := Prod.ext hsend rfl
  have hbase : (SerialFIFO.single M).step cfg.state e.action cfg'.state := h.base_step
  rw [hact] at hbase
  exact ReliableFIFO.step_send hbase

/-- A `send` into an empty queue places that message at the head and starts its deadline. -/
theorem step_send_empty_starts_deadline {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    (h : MMT.Step (channel M d hd) cfg e cfg')
    (hempty : cfg.state = [])
    (hsend : e.action.1 = .send) :
    cfg'.state = [e.action.2] ∧ cfg'.start 0 = e.time := by
  have hstate : cfg'.state = [e.action.2] := by
    have hs := step_send_state h hsend
    rw [hempty] at hs
    exact hs
  have hnot : ¬ MMT.taskEnabled (channel M d hd) cfg.state 0 := by
    rw [hempty]
    exact not_taskEnabled_nil 0
  have hen' : MMT.taskEnabled (channel M d hd) cfg'.state 0 := by
    rw [hstate]
    exact taskEnabled_cons e.action.2 [] 0
  exact ⟨hstate, h.start_newly_enabled hnot hen'⟩

/-- A `send` cannot alter an existing head or reset its running deadline. -/
theorem step_send_preserves_head {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    {m : M} {q : List M}
    (h : MMT.Step (channel M d hd) cfg e cfg')
    (hhead : cfg.state = m :: q)
    (hsend : e.action.1 = .send) :
    cfg'.state = m :: (q ++ [e.action.2]) ∧ cfg'.start 0 = cfg.start 0 := by
  have hstate : cfg'.state = m :: (q ++ [e.action.2]) := by
    have hs := step_send_state h hsend
    rw [hhead] at hs
    exact hs
  have hen : MMT.taskEnabled (channel M d hd) cfg.state 0 := by
    rw [hhead]
    exact taskEnabled_cons m q 0
  have hen' : MMT.taskEnabled (channel M d hd) cfg'.state 0 := by
    rw [hstate]
    exact taskEnabled_cons m (q ++ [e.action.2]) 0
  have hnot_task : (channel M d hd).task e.action ≠ some 0 := by
    intro ht
    have hr := (task_eq_some_iff e.action 0).mp ht
    rw [hsend] at hr
    cases hr
  exact ⟨hstate, h.start_preserved hen hen' hnot_task⟩

/-- A `receive` step from `m :: q` delivers `m`, leaves `q`, and obeys `cfg.start 0 + d`. -/
theorem step_receive_head {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    {m : M} {q : List M}
    (h : MMT.Step (channel M d hd) cfg e cfg')
    (hhead : cfg.state = m :: q)
    (hrecv : e.action.1 = .receive) :
    e.action = (.receive, m) ∧ cfg'.state = q ∧ e.time ≤ cfg.start 0 + d := by
  have hact0 : e.action = (.receive, e.action.2) := Prod.ext hrecv rfl
  have hbase : (SerialFIFO.single M).step cfg.state e.action cfg'.state := h.base_step
  rw [hact0] at hbase
  have hrec : cfg.state = e.action.2 :: cfg'.state := ReliableFIFO.step_receive hbase
  rw [hhead] at hrec
  have hinj := List.cons.inj hrec
  have hm : e.action.2 = m := hinj.1.symm
  have hq : cfg'.state = q := hinj.2.symm
  have hact : e.action = (.receive, m) := by
    rw [hact0, hm]
  have htask : (channel M d hd).task e.action = some 0 :=
    (task_eq_some_iff e.action 0).mpr hrecv
  have hbound : e.time ≤ cfg.start 0 + d :=
    h.upper_bound_self htask rfl
  exact ⟨hact, hq, hbound⟩

/-- A `receive` with another head remaining exposes that next head and starts its deadline. -/
theorem step_receive_next_head_starts_deadline {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    {m m' : M} {q : List M}
    (h : MMT.Step (channel M d hd) cfg e cfg')
    (hhead : cfg.state = m :: m' :: q)
    (hrecv : e.action.1 = .receive) :
    e.action = (.receive, m) ∧ cfg'.state = m' :: q ∧ cfg'.start 0 = e.time := by
  rcases step_receive_head h hhead hrecv with ⟨hact, hq, _⟩
  have htask : (channel M d hd).task e.action = some 0 :=
    (task_eq_some_iff e.action 0).mpr hrecv
  have hen' : MMT.taskEnabled (channel M d hd) cfg'.state 0 := by
    rw [hq]
    exact taskEnabled_cons m' q 0
  exact ⟨hact, hq, h.start_after_self htask hen'⟩

/-- Every step taken while the queue has a head occurs at or before the head's deadline. -/
theorem step_time_le_deadline {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {e : MMT.TimedAction (Port × M)}
    {m : M} {q : List M}
    (h : MMT.Step (channel M d hd) cfg e cfg')
    (hhead : cfg.state = m :: q) :
    e.time ≤ cfg.start 0 + d := by
  have hen : MMT.taskEnabled (channel M d hd) cfg.state 0 := by
    rw [hhead]
    exact taskEnabled_cons m q 0
  exact h.upper_bound 0 d hen rfl

/-- Along any receive-free segment `[i, k]` of an infinite run, the current head
persists at the front of the queue and its episode start time is unchanged. -/
theorem infinite_head_persist {M : Type} {d : Real} {hd : 0 < d}
    (r : MMT.InfiniteRun (channel M d hd))
    {i k : Nat} (hik : i ≤ k) {m : M} {q : List M}
    (hhead : (r.cfg i).state = m :: q)
    (hno : ∀ t, i ≤ t → t < k → (r.event t).action.1 ≠ .receive) :
    (∃ q', (r.cfg k).state = m :: q') ∧ (r.cfg k).start 0 = (r.cfg i).start 0 := by
  induction hik with
  | refl => exact ⟨⟨q, hhead⟩, rfl⟩
  | @step n hin ih =>
    rcases ih (fun t hit htn => hno t hit (Nat.lt_succ_of_lt htn)) with ⟨⟨qn, hqn⟩, hstartn⟩
    have hstep := r.step_ok n
    have hsend : (r.event n).action.1 = .send :=
      step_send_of_ne_receive hstep (hno n hin (Nat.lt_succ_self n))
    rcases step_send_preserves_head hstep hqn hsend with ⟨hqn', hstartn'⟩
    exact ⟨⟨qn ++ [(r.event n).action.2], hqn'⟩, Eq.trans hstartn' hstartn⟩

/-- On an admissible infinite run, a pending head at index `i` guarantees some
receive event at or after `i`. -/
theorem infinite_exists_receive {M : Type} {d : Real} {hd : 0 < d}
    (r : MMT.InfiniteRun (channel M d hd)) (hadm : r.Admissible)
    {i : Nat} {m : M} {q : List M}
    (hhead : (r.cfg i).state = m :: q) :
    ∃ k, i ≤ k ∧ (r.event k).action.1 = .receive := by
  cases r.eventually_fires_or_disabled hadm 0 d rfl i with
  | inl hfire =>
    rcases hfire with ⟨k, hik, htask⟩
    exact ⟨k, hik, (task_eq_some_iff (r.event k).action 0).mp htask⟩
  | inr hdis =>
    rcases hdis with ⟨k, hik, hnoten⟩
    apply Classical.byContradiction
    intro hnone
    have hno : ∀ t, i ≤ t → t < k → (r.event t).action.1 ≠ .receive :=
      fun t hit _ hrecv => hnone ⟨t, hit, hrecv⟩
    rcases (infinite_head_persist r hik hhead hno).1 with ⟨qk, hqk⟩
    apply hnoten
    rw [hqk]
    exact taskEnabled_cons m qk 0

/-- Infinite-run head deadline theorem: on every admissible infinite run and index `i`
whose queue starts with `m`, there is a first receive `j ≥ i`, with no receive in
`[i, j)`, delivering that head occurrence `m` at time `≤ (r.cfg i).start 0 + d`
(and hence `≤ (r.cfg i).time + d` by the existing start-time invariant). -/
theorem infinite_head_deadline {M : Type} {d : Real} {hd : 0 < d}
    (r : MMT.InfiniteRun (channel M d hd)) (hadm : r.Admissible)
    (i : Nat) {m : M} {q : List M}
    (hhead : (r.cfg i).state = m :: q) :
    ∃ j, i ≤ j ∧
      (∀ t, i ≤ t → t < j → (r.event t).action.1 ≠ .receive) ∧
      (r.event j).action = (.receive, m) ∧
      (r.event j).time ≤ (r.cfg i).start 0 + d ∧
      (r.event j).time ≤ (r.cfg i).time + d := by
  have hex : ∃ k, i ≤ k ∧ (r.event k).action.1 = .receive :=
    infinite_exists_receive r hadm hhead
  let j : Nat := Nat.find hex
  have hj : i ≤ j ∧ (r.event j).action.1 = .receive := Nat.find_spec hex
  have hno : ∀ t, i ≤ t → t < j → (r.event t).action.1 ≠ .receive := by
    intro t hit htj hrecv
    exact Nat.find_min hex htj ⟨hit, hrecv⟩
  rcases infinite_head_persist r hj.1 hhead hno with ⟨⟨qj, hqj⟩, hstartj⟩
  rcases step_receive_head (r.step_ok j) hqj hj.2 with ⟨hact, _, htimej⟩
  have htime_start : (r.event j).time ≤ (r.cfg i).start 0 + d := by
    rw [← hstartj]
    exact htimej
  have hstart_le : (r.cfg i).start 0 ≤ (r.cfg i).time := by
    have hen : MMT.taskEnabled (channel M d hd) (r.cfg i).state 0 := by
      rw [hhead]
      exact taskEnabled_cons m q 0
    exact r.start_le_time i 0 hen
  have htime_cfg : (r.event j).time ≤ (r.cfg i).time + d :=
    le_trans htime_start (add_le_add hstart_le (le_refl d))
  exact ⟨j, hj.1, hno, hact, htime_start, htime_cfg⟩

/-- Finite admissible suffix head deadline theorem: from any configuration whose queue
starts with `m`, any finite `TimedExecution` ending with no enabled finite-upper task
decomposes as `pre ++ e :: suf` where `pre` has no receive, `e` receives `m`, and
`e.time ≤ cfg.start 0 + d`. -/
theorem timedExecution_head_deadline {M : Type} {d : Real} {hd : 0 < d}
    {cfg cfg' : MMT.Config (List M) 1} {es : List (MMT.TimedAction (Port × M))}
    (hexec : MMT.TimedExecution (channel M d hd) cfg es cfg')
    (hno : ¬ MMT.HasEnabledFiniteTask (channel M d hd) cfg'.state)
    {m : M} {q : List M} (hhead : cfg.state = m :: q) :
    ∃ pre e suf,
      es = pre ++ e :: suf ∧
      e ∈ es ∧
      (∀ a ∈ pre, a.action.1 ≠ .receive) ∧
      e.action = (.receive, m) ∧
      e.time ≤ cfg.start 0 + d := by
  have haux :
      ∀ {cfg cfg' : MMT.Config (List M) 1} {es : List (MMT.TimedAction (Port × M))},
        MMT.TimedExecution (channel M d hd) cfg es cfg' →
        ¬ MMT.HasEnabledFiniteTask (channel M d hd) cfg'.state →
        ∀ {q : List M}, cfg.state = m :: q →
        ∃ pre e suf,
          es = pre ++ e :: suf ∧
          (∀ a ∈ pre, a.action.1 ≠ .receive) ∧
          e.action = (.receive, m) ∧
          e.time ≤ cfg.start 0 + d := by
    intro cfg cfg' es hexec
    induction hexec with
    | nil cfg =>
      intro hno q hhead
      have hnil : cfg.state = [] := state_eq_nil_of_not_hasEnabledFiniteTask hno
      rw [hhead] at hnil
      cases hnil
    | @cons _ _ _ e₁ es₁ hstep _ ih =>
      intro hno q hhead
      cases hp : e₁.action.1 with
      | receive =>
        rcases step_receive_head hstep hhead hp with ⟨hact, _, htime⟩
        refine ⟨[], e₁, es₁, rfl, ?_, hact, htime⟩
        intro _ ha
        cases ha
      | pass =>
        exact False.elim (step_port_ne_pass hstep hp)
      | send =>
        rcases step_send_preserves_head hstep hhead hp with ⟨hhead₁, hstart₁⟩
        rcases ih hno hhead₁ with ⟨pre, e, suf, hes₁, hpre, hact, htime⟩
        refine ⟨e₁ :: pre, e, suf, ?_, ?_, hact, ?_⟩
        · rw [hes₁]
          rfl
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | hmem
          · rw [hp]
            intro h
            cases h
          · exact hpre a hmem
        · rw [← hstart₁]
          exact htime
  rcases haux hexec hno hhead with ⟨pre, e, suf, hes, hpre, hact, htime⟩
  have hmem : e ∈ es := by
    rw [hes]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  exact ⟨pre, e, suf, hes, hmem, hpre, hact, htime⟩

/-- Configuration-relative head deadline for any reachable configuration: combining
`timedExecution_head_deadline` with `MMT.FiniteRun.start_le_time` bounds the first
receive timestamp by both `cfg.start 0 + d` and `cfg.time + d`. -/
theorem reachable_timedExecution_head_deadline {M : Type} {d : Real} {hd : 0 < d}
    {cfg₀ cfg cfg' : MMT.Config (List M) 1}
    {es₀ es : List (MMT.TimedAction (Port × M))}
    (hreach : MMT.FiniteRun (channel M d hd) cfg₀ es₀ cfg)
    (hsuf : MMT.TimedExecution (channel M d hd) cfg es cfg')
    (hno : ¬ MMT.HasEnabledFiniteTask (channel M d hd) cfg'.state)
    {m : M} {q : List M} (hhead : cfg.state = m :: q) :
    ∃ pre e suf,
      es = pre ++ e :: suf ∧
      e ∈ es ∧
      (∀ a ∈ pre, a.action.1 ≠ .receive) ∧
      e.action = (.receive, m) ∧
      e.time ≤ cfg.start 0 + d ∧
      e.time ≤ cfg.time + d := by
  rcases timedExecution_head_deadline hsuf hno hhead with
    ⟨pre, e, suf, hes, hmem, hpre, hact, htime_start⟩
  have hen : MMT.taskEnabled (channel M d hd) cfg.state 0 := by
    rw [hhead]
    exact taskEnabled_cons m q 0
  have hstart_le : cfg.start 0 ≤ cfg.time :=
    hreach.start_le_time 0 hen
  have htime_cfg : e.time ≤ cfg.time + d :=
    le_trans htime_start (add_le_add hstart_le (le_refl d))
  exact ⟨pre, e, suf, hes, hmem, hpre, hact, htime_start, htime_cfg⟩

/-- Corollary for a `FiniteAdmissible` run decomposed at an intermediate configuration
whose queue starts with `m`. -/
theorem finiteAdmissible_head_deadline {M : Type} {d : Real} {hd : 0 < d}
    {cfg₀ cfg cfg' : MMT.Config (List M) 1}
    {es₀ es : List (MMT.TimedAction (Port × M))}
    (hadm : MMT.FiniteAdmissible (channel M d hd) cfg₀ (es₀ ++ es) cfg')
    (hpre : MMT.TimedExecution (channel M d hd) cfg₀ es₀ cfg)
    (hsuf : MMT.TimedExecution (channel M d hd) cfg es cfg')
    {m : M} {q : List M} (hhead : cfg.state = m :: q) :
    ∃ pre e suf,
      es = pre ++ e :: suf ∧
      e ∈ es ∧
      (∀ a ∈ pre, a.action.1 ≠ .receive) ∧
      e.action = (.receive, m) ∧
      e.time ≤ cfg.start 0 + d ∧
      e.time ≤ cfg.time + d :=
  reachable_timedExecution_head_deadline ⟨hadm.1.1, hpre⟩ hsuf hadm.2 hhead

end DistributedAlgorithms.IOA.MMTFIFO

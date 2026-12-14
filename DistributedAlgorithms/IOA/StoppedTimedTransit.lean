import DistributedAlgorithms.IOA.StoppedTimedNetwork
import DistributedAlgorithms.IOA.MMTGeneralTimed
import DistributedAlgorithms.IOA.GeneralTimedFamily
import DistributedAlgorithms.IOA.GeneralTimedFIFO

/-! Composed point-to-point network of crash-stop bounded-task processes and per-message
timed FIFO links as a general timed automaton product, following Lynch,
*Distributed Algorithms*, §23.4. -/

namespace DistributedAlgorithms.IOA.StoppedTimedTransit

/-! ### Relabeled per-edge timed FIFO link -/

section RelabeledLink

variable {Node Edge M Input Output Local : Type}

/-- Project global point-to-point actions onto edge `e`'s standalone FIFO actions.
Only `send e m` and `receive e m` are retained; all other actions are absent. -/
def edgeAction [DecidableEq Edge] (e : Edge) :
    PointToPoint.Action Node Edge M Input Output Local →
      Option (GeneralTimedFIFO.Action M)
  | .send e' m => if e' = e then some (.send m) else none
  | .receive e' m => if e' = e then some (.receive m) else none
  | _ => none

/-- Signature roles of edge `e`'s relabeled timed FIFO link. -/
def linkRole [DecidableEq Edge] (e : Edge)
    (a : PointToPoint.Action Node Edge M Input Output Local) : Role :=
  match edgeAction e a with
  | some fa => GeneralTimedFIFO.role fa
  | none => .absent

/-- Discrete transition relation of edge `e`'s relabeled timed FIFO link,
reusing `GeneralTimedFIFO.Discrete` on edge `e`'s `send`/`receive` actions. -/
def linkDiscrete [DecidableEq Edge] (e : Edge) (d : Real)
    (s : GeneralTimedFIFO.State M)
    (a : PointToPoint.Action Node Edge M Input Output Local)
    (t : GeneralTimedFIFO.State M) : Prop :=
  match edgeAction e a with
  | some fa => GeneralTimedFIFO.Discrete d s fa t
  | none => False

/-- Relabeled per-message timed FIFO link for edge `e` with delay bound `d`,
reusing `GeneralTimedFIFO.initial`, `GeneralTimedFIFO.Discrete`, and
`GeneralTimedFIFO.Delay`. -/
def timedLink [DecidableEq Edge] (e : Edge) (d : Real) :
    GeneralTimed.Automaton (GeneralTimedFIFO.State M)
      (PointToPoint.Action Node Edge M Input Output Local) where
  role := linkRole e
  initial := GeneralTimedFIFO.initial
  initialized := ⟨{ clock := 0, queue := [] }, rfl, rfl⟩
  discrete := linkDiscrete e d
  discrete_labeled := by
    intro s a t h
    unfold linkDiscrete at h
    unfold linkRole
    cases hact : edgeAction e a with
    | none =>
      simp [hact] at h
    | some fa =>
      simp only [hact] at h
      exact (GeneralTimedFIFO.automaton M d).discrete_labeled h
  delay := GeneralTimedFIFO.Delay
  delay_pos := fun h => h.1
  delay_add := GeneralTimedFIFO.delay_add
  delay_split := GeneralTimedFIFO.delay_split

/-- The relabeled link has the exact same signature roles as the untimed
`PointToPoint` link component for every action, including loops and parallel edges. -/
theorem timedLink_role [DecidableEq Node] [DecidableEq Edge]
    (G : PointToPoint.Topology Node Edge) (e : Edge) (d : Real)
    (a : PointToPoint.Action Node Edge M Input Output Local) :
    (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
      e d).role a = PointToPoint.role G (.inr e) a := by
  cases a with
  | invoke _ _ =>
    simp [timedLink, linkRole, edgeAction, PointToPoint.role, PointToPoint.control,
      PointToPoint.listener]
  | respond _ _ =>
    simp [timedLink, linkRole, edgeAction, PointToPoint.role, PointToPoint.control,
      PointToPoint.listener]
  | stop _ =>
    simp [timedLink, linkRole, edgeAction, PointToPoint.role, PointToPoint.control,
      PointToPoint.listener]
  | internal _ _ =>
    simp [timedLink, linkRole, edgeAction, PointToPoint.role, PointToPoint.control,
      PointToPoint.listener]
  | send e' m =>
    by_cases h : e' = e
    · subst h
      simp [timedLink, linkRole, edgeAction, GeneralTimedFIFO.role, PointToPoint.role,
        PointToPoint.control, PointToPoint.listener]
    · simp [timedLink, linkRole, edgeAction, h, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener]
  | receive e' m =>
    by_cases h : e' = e
    · subst h
      simp [timedLink, linkRole, edgeAction, GeneralTimedFIFO.role, PointToPoint.role,
        PointToPoint.control]
    · simp [timedLink, linkRole, edgeAction, h, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener]

/-- An action maps to a local FIFO action iff it is non-absent in `timedLink e d`. -/
theorem edgeAction_isSome_iff_role_ne_absent [DecidableEq Edge]
    (e : Edge) (d : Real)
    (a : PointToPoint.Action Node Edge M Input Output Local) :
    (∃ fa, edgeAction e a = some fa) ↔
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d).role a ≠ .absent := by
  dsimp only [timedLink, linkRole]
  cases hact : edgeAction e a with
  | none =>
    constructor
    · rintro ⟨fa, h⟩
      cases h
    · intro h
      exact (h rfl).elim
  | some fa =>
    constructor
    · intro _
      cases fa <;> intro hc <;> cases hc
    · intro _
      exact ⟨fa, rfl⟩

/-- Translate a global timed event into a local `GeneralTimedFIFO` event on edge `e`. -/
def translateEdgeEvent [DecidableEq Edge] (e : Edge) :
    GeneralTimed.Event (PointToPoint.Action Node Edge M Input Output Local) →
      Option (GeneralTimed.Event (GeneralTimedFIFO.Action M))
  | .wait δ => some (.wait δ)
  | .act a => (edgeAction e a).map GeneralTimed.Event.act

/-- An event translates to a local FIFO event iff it is present (wait or non-absent
action) for `timedLink e d`. -/
theorem translateEdgeEvent_isSome_iff_labelPresent [DecidableEq Edge]
    (e : Edge) (d : Real)
    (ev : GeneralTimed.Event (PointToPoint.Action Node Edge M Input Output Local)) :
    (∃ ev', translateEdgeEvent e ev = some ev') ↔
      GeneralTimed.LabelPresent
        (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
          e d).role ev := by
  cases ev with
  | wait δ =>
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨.wait δ, rfl⟩
  | act a =>
    dsimp only [GeneralTimed.LabelPresent, translateEdgeEvent]
    rw [← edgeAction_isSome_iff_role_ne_absent e d a]
    constructor
    · rintro ⟨ev', h⟩
      cases hact : edgeAction e a with
      | none => simp [hact] at h
      | some fa => exact ⟨fa, rfl⟩
    · rintro ⟨fa, hact⟩
      exact ⟨.act fa, by simp [hact]⟩

/-- Every step of `timedLink e d` translates to a step of `GeneralTimedFIFO.automaton M d`
between the exact same states with the exact same duration. -/
theorem translateEdgeEvent_of_step [DecidableEq Edge]
    {e : Edge} {d : Real} {s t : GeneralTimedFIFO.State M}
    {ev : GeneralTimed.Event (PointToPoint.Action Node Edge M Input Output Local)}
    (hstep : GeneralTimed.Step
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d) s ev t) :
    ∃ ev',
      translateEdgeEvent e ev = some ev' ∧
      GeneralTimed.Step (GeneralTimedFIFO.automaton M d) s ev' t ∧
      ev'.duration = ev.duration := by
  cases ev with
  | wait δ =>
    exact ⟨.wait δ, rfl, hstep, rfl⟩
  | act a =>
    dsimp only [GeneralTimed.Step, timedLink, linkDiscrete] at hstep
    cases hact : edgeAction e a with
    | none =>
      simp [hact] at hstep
    | some fa =>
      simp only [hact] at hstep
      exact ⟨.act fa, by simp [translateEdgeEvent, hact], hstep, rfl⟩

/-- Translate an infinite run of `timedLink e d` into an infinite run of the standalone
`GeneralTimedFIFO.automaton M d`, preserving every state identically. -/
noncomputable def toFIFORun [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d)) :
    GeneralTimed.InfiniteRun (GeneralTimedFIFO.automaton M d) where
  state := r_link.state
  event k := Classical.choose (translateEdgeEvent_of_step (r_link.step k))
  initial := r_link.initial
  step k := (Classical.choose_spec (translateEdgeEvent_of_step (r_link.step k))).2.1

theorem toFIFORun_state [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d))
    (k : Nat) :
    (toFIFORun r_link).state k = r_link.state k :=
  rfl

theorem toFIFORun_translateEvent [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d))
    (k : Nat) :
    translateEdgeEvent e (r_link.event k) = some ((toFIFORun r_link).event k) :=
  (Classical.choose_spec (translateEdgeEvent_of_step (r_link.step k))).1

theorem toFIFORun_duration [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d))
    (k : Nat) :
    ((toFIFORun r_link).event k).duration = (r_link.event k).duration :=
  (Classical.choose_spec (translateEdgeEvent_of_step (r_link.step k))).2.2

theorem toFIFORun_elapsed [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d))
    (k : Nat) :
    GeneralTimed.elapsed (toFIFORun r_link).event k =
      GeneralTimed.elapsed r_link.event k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [GeneralTimed.elapsed, ih, toFIFORun_duration]

theorem toFIFORun_admissible [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d))
    (hadm : r_link.Admissible) :
    (toFIFORun r_link).Admissible := by
  intro bound
  obtain ⟨k, hk⟩ := hadm bound
  exact ⟨k, by rw [toFIFORun_elapsed]; exact hk⟩

theorem toFIFORun_event_send [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d))
    {k : Nat} {m : M}
    (h : r_link.event k = .act (.send e m)) :
    (toFIFORun r_link).event k = .act (.send m) := by
  have ht := toFIFORun_translateEvent r_link k
  rw [h] at ht
  have ht' :
      some (GeneralTimed.Event.act (GeneralTimedFIFO.Action.send m)) =
        some ((toFIFORun r_link).event k) := by
    simpa [translateEdgeEvent, edgeAction] using ht
  exact (Option.some.inj ht').symm

theorem link_event_of_toFIFORun_receive [DecidableEq Edge] {e : Edge} {d : Real}
    (r_link : GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e d))
    {k : Nat} {m : M}
    (h : (toFIFORun r_link).event k = .act (.receive m)) :
    r_link.event k = .act (.receive e m) := by
  have ht := toFIFORun_translateEvent r_link k
  rw [h] at ht
  cases hev : r_link.event k with
  | wait δ =>
    rw [hev] at ht
    simp [translateEdgeEvent] at ht
  | act a =>
    rw [hev] at ht
    cases a with
    | invoke _ _ => simp [translateEdgeEvent, edgeAction] at ht
    | respond _ _ => simp [translateEdgeEvent, edgeAction] at ht
    | stop _ => simp [translateEdgeEvent, edgeAction] at ht
    | internal _ _ => simp [translateEdgeEvent, edgeAction] at ht
    | send e' m' =>
      by_cases he : e' = e <;> simp [translateEdgeEvent, edgeAction, he] at ht
    | receive e' m' =>
      by_cases he : e' = e
      · subst he
        simp [translateEdgeEvent, edgeAction] at ht
        rw [ht]
      · simp [translateEdgeEvent, edgeAction, he] at ht

end RelabeledLink

/-! ### Composed network of stopped bounded-task endpoints and timed FIFO links -/

section ComposedNetwork

variable {Node Edge M Input Output Local : Type} [DecidableEq Node] [DecidableEq Edge]
variable {State : Node → Type} {G : PointToPoint.Topology Node Edge}

/-- Crash-stop MMT automaton for endpoint `i`, preserving its task partition and
assigning the common finite process interval `[I.lower, I.upper]` to every task. -/
noncomputable def stoppedEndpointMMT
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (i : Node) :
    MMT.Automaton (StoppedTimedNetwork.StoppedState State i)
      (PointToPoint.Action Node Edge M Input Output Local) (taskCount i) :=
  TimedSystemModels.ofPartition
    (StoppedTimedNetwork.stopProcessTasks P processTasks i)
    (taskIndex i)
    (I.toBounds (processTasks i).Task)

/-- General timed automaton translation `gen(Mᵢ)` of stopped endpoint `i`. -/
noncomputable def stoppedEndpointGTA
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (i : Node) :
    GeneralTimed.Automaton
      (MMTGeneralTimed.ClockState (StoppedTimedNetwork.StoppedState State i) (taskCount i))
      (PointToPoint.Action Node Edge M Input Output Local) :=
  MMTGeneralTimed.toGeneralTimed (stoppedEndpointMMT P processTasks taskIndex I i)

theorem stoppedEndpointMMT_task_iff
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (i : Node)
    (a : PointToPoint.Action Node Edge M Input Output Local)
    (c : (processTasks i).Task) :
    (stoppedEndpointMMT P processTasks taskIndex I i).task a = some (taskIndex i c) ↔
      (processTasks i).member c a :=
  TimedSystemModels.task_ofPartition_iff
    (StoppedTimedNetwork.stopProcessTasks P processTasks i)
    (taskIndex i)
    (I.toBounds (processTasks i).Task) a c

theorem stoppedEndpointMMT_bounds
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (i : Node) (c : Fin (taskCount i)) :
    (stoppedEndpointMMT P processTasks taskIndex I i).lower c = I.lower ∧
      (stoppedEndpointMMT P processTasks taskIndex I i).upper c = some I.upper :=
  ⟨rfl, rfl⟩

theorem stoppedEndpointMMT_taskEnabled_of_live_iff
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (i : Node) (s : StoppedTimedNetwork.StoppedState State i)
    (c : (processTasks i).Task) (hlive : s.1 = false) :
    MMT.taskEnabled (stoppedEndpointMMT P processTasks taskIndex I i) s (taskIndex i c) ↔
      (processTasks i).Enabled c s.2 := by
  exact (TimedSystemModels.enabled_ofPartition_iff
    (StoppedTimedNetwork.stopProcessTasks P processTasks i) (taskIndex i)
    (I.toBounds (processTasks i).Task) s c).trans
    (StoppedTimedNetwork.stopProcess_task_enabled_of_live_iff (processTasks i) i c s hlive)

theorem stoppedEndpointMMT_taskDisabled_of_stopped
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (i : Node) (s : StoppedTimedNetwork.StoppedState State i)
    (c : (processTasks i).Task) (hstopped : s.1 = true) :
    ¬ MMT.taskEnabled (stoppedEndpointMMT P processTasks taskIndex I i) s (taskIndex i c) := by
  intro enabled
  exact StoppedTimedNetwork.stopProcess_task_disabled (processTasks i) i c s hstopped
    ((TimedSystemModels.enabled_ofPartition_iff
      (StoppedTimedNetwork.stopProcessTasks P processTasks i) (taskIndex i)
      (I.toBounds (processTasks i).Task) s c).mp enabled)

/-- Component state family for the composed general timed network. -/
def ComponentState (State : Node → Type) (taskCount : Node → Nat) (M : Type) :
    PointToPoint.Component Node Edge → Type
  | .inl i => MMTGeneralTimed.ClockState (StoppedTimedNetwork.StoppedState State i) (taskCount i)
  | .inr _ => GeneralTimedFIFO.State M

/-- Global product state of the composed stopped timed transit network. -/
abbrev NetworkState (State : Node → Type) (taskCount : Node → Nat) (Edge M : Type) : Type :=
  (c : PointToPoint.Component Node Edge) → ComponentState State taskCount M c

abbrev endpointClockState {taskCount : Node → Nat}
    (s : NetworkState State taskCount Edge M) (i : Node) :
    MMTGeneralTimed.ClockState (StoppedTimedNetwork.StoppedState State i) (taskCount i) :=
  s (.inl i)

abbrev endpointStopped {taskCount : Node → Nat}
    (s : NetworkState State taskCount Edge M) (i : Node) : Bool :=
  (s (.inl i)).state.1

abbrev endpointBase {taskCount : Node → Nat}
    (s : NetworkState State taskCount Edge M) (i : Node) : State i :=
  (s (.inl i)).state.2

abbrev linkState {taskCount : Node → Nat}
    (s : NetworkState State taskCount Edge M) (e : Edge) : GeneralTimedFIFO.State M :=
  s (.inr e)

/-- Indexed family of general timed stopped endpoints and per-edge timed FIFO links. -/
noncomputable def family
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (c : PointToPoint.Component Node Edge) :
    GeneralTimed.Automaton (ComponentState State taskCount M c)
      (PointToPoint.Action Node Edge M Input Output Local) :=
  match c with
  | .inl i => stoppedEndpointGTA P processTasks taskIndex I i
  | .inr e => timedLink e (delay e)

/-- Every component of the timed family has the exact same action roles as the
original untimed `PointToPoint.family P`. -/
theorem family_role_eq_pointToPoint_family
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (c : PointToPoint.Component Node Edge)
    (a : PointToPoint.Action Node Edge M Input Output Local) :
    (family P processTasks taskIndex I delay c).role a =
      (PointToPoint.family P c).role a := by
  cases c with
  | inl i => rfl
  | inr e =>
    rw [PointToPoint.family_role P (.inr e) a]
    exact timedLink_role G e (delay e) a

/-- Every component of the timed family has `PointToPoint.role G c a` for every
action, including loops and parallel edges. -/
theorem family_role
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (c : PointToPoint.Component Node Edge)
    (a : PointToPoint.Action Node Edge M Input Output Local) :
    (family P processTasks taskIndex I delay c).role a =
      PointToPoint.role G c a := by
  rw [family_role_eq_pointToPoint_family, PointToPoint.family_role]

/-- Compatibility of the finite timed family, reusing `PointToPoint.compatible P`
via the original untimed family. -/
theorem compatible
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real) :
    GeneralTimedFamily.FamilyCompatible (family P processTasks taskIndex I delay) where
  finite := by
    obtain ⟨nodes, hnodes⟩ := hNode
    obtain ⟨edges, hedges⟩ := hEdge
    refine ⟨nodes.map Sum.inl ++ edges.map Sum.inr, ?_⟩
    intro c
    cases c with
    | inl i =>
      exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨i, hnodes i, rfl⟩))
    | inr e =>
      exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨e, hedges e, rfl⟩))
  pairwise c d hne a := by
    rw [family_role_eq_pointToPoint_family P processTasks taskIndex I delay c a,
      family_role_eq_pointToPoint_family P processTasks taskIndex I delay d a]
    exact (PointToPoint.compatible P).pairwise c d hne a

/-- The composed general timed network `GeneralTimedFamily.product` of crash-stop
bounded-task endpoints and per-message timed FIFO links. -/
noncomputable def network
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real) :
    GeneralTimed.Automaton (NetworkState State taskCount Edge M)
      (PointToPoint.Action Node Edge M Input Output Local) :=
  GeneralTimedFamily.product
    (family P processTasks taskIndex I delay)
    (compatible hNode hEdge P processTasks taskIndex I delay)

/-- Projected infinite run of edge `e`'s relabeled timed FIFO link from an admissible
product run `r`. -/
noncomputable def linkProjectedRun
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible) (e : Edge) :
    GeneralTimed.InfiniteRun
      (timedLink (Node := Node) (M := M) (Input := Input) (Output := Output) (Local := Local)
        e (delay e)) :=
  GeneralTimedFamily.projectInfiniteRun
    (A := family P processTasks taskIndex I delay)
    (compat := compatible hNode hEdge P processTasks taskIndex I delay)
    r hr (.inr e)

/-- Standalone `GeneralTimedFIFO` infinite run translated from the projected run of
link `e`. -/
noncomputable def linkFIFORun
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible) (e : Edge) :
    GeneralTimed.InfiniteRun (GeneralTimedFIFO.automaton M (delay e)) :=
  toFIFORun (linkProjectedRun hNode hEdge P processTasks taskIndex I delay r hr e)

/-- Exact infinite-run projection certificate for link `e`. -/
noncomputable def linkProjection
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible) (e : Edge) :
    GeneralTimedFamily.InfiniteRunProjection
      (A := family P processTasks taskIndex I delay)
      (compat := compatible hNode hEdge P processTasks taskIndex I delay)
      r (.inr e)
      (linkProjectedRun hNode hEdge P processTasks taskIndex I delay r hr e) :=
  GeneralTimedFamily.projectInfiniteRun_certificate
    (A := family P processTasks taskIndex I delay)
    (compat := compatible hNode hEdge P processTasks taskIndex I delay)
    r hr (.inr e)

end ComposedNetwork

/-! ### Stopping semantics and persistence on actual product steps -/

section ProductStopping

variable {Node Edge M Input Output Local : Type} [DecidableEq Node] [DecidableEq Edge]
variable {State : Node → Type} {G : PointToPoint.Topology Node Edge}

theorem role_own_stop (G : PointToPoint.Topology Node Edge) (i : Node) :
    PointToPoint.role G (.inl i)
      (.stop i : PointToPoint.Action Node Edge M Input Output Local) = .input := by
  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]

theorem role_source_send (G : PointToPoint.Topology Node Edge) (e : Edge) (m : M) :
    PointToPoint.role G (.inl (G.source e))
      (.send e m : PointToPoint.Action Node Edge M Input Output Local) = .output := by
  simp [PointToPoint.role, PointToPoint.control]

theorem role_target_receive (G : PointToPoint.Topology Node Edge) (e : Edge) (m : M) :
    PointToPoint.role G (.inl (G.target e))
      (.receive e m : PointToPoint.Action Node Edge M Input Output Local) = .input := by
  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]

variable
    {hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes}
    {hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges}
    {P : PointToPoint.Endpoints G State M Input Output Local}
    {processTasks : ∀ i : Node, TaskPartition (P.process i)}
    {taskCount : Node → Nat}
    {taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i)}
    {I : StoppedTimedNetwork.ProcessInterval}
    {delay : Edge → Real}

/-- Every discrete product step in which node `i` participates induces a `stopStep`
on node `i`'s underlying stopped state via `MMTGeneralTimed.DiscreteStep.base_step`. -/
theorem product_discrete_node_stopStep
    {s t : NetworkState State taskCount Edge M}
    {a : PointToPoint.Action Node Edge M Input Output Local}
    (hstep : GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s (.act a) t)
    {i : Node} (hrole : PointToPoint.role G (.inl i) a ≠ .absent) :
    StoppedTimedNetwork.stopStep (P.process i) i (s (.inl i)).state a (t (.inl i)).state := by
  have hpart : GeneralTimed.Participates
      (family P processTasks taskIndex I delay (.inl i)) (s (.inl i)) a (t (.inl i)) :=
    hstep.2 (.inl i)
  unfold GeneralTimed.Participates at hpart
  have hrole' : (family P processTasks taskIndex I delay (.inl i)).role a ≠ .absent := by
    rw [family_role]
    exact hrole
  rw [ite_eq_right hrole'] at hpart
  have hdisc : MMTGeneralTimed.DiscreteStep
      (stoppedEndpointMMT P processTasks taskIndex I i) (s (.inl i)) a (t (.inl i)) :=
    hpart
  exact hdisc.base_step

/-- A discrete product step absent from node `i`'s signature leaves node `i`'s
clock state unchanged. -/
theorem product_discrete_node_absent_stutters
    {s t : NetworkState State taskCount Edge M}
    {a : PointToPoint.Action Node Edge M Input Output Local}
    (hstep : GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s (.act a) t)
    {i : Node} (hrole : PointToPoint.role G (.inl i) a = .absent) :
    t (.inl i) = s (.inl i) := by
  have hpart : GeneralTimed.Participates
      (family P processTasks taskIndex I delay (.inl i)) (s (.inl i)) a (t (.inl i)) :=
    hstep.2 (.inl i)
  unfold GeneralTimed.Participates at hpart
  have hrole' : (family P processTasks taskIndex I delay (.inl i)).role a = .absent := by
    rw [family_role]
    exact hrole
  rw [ite_eq_left hrole'] at hpart
  exact hpart

/-- A time-passage product step preserves node `i`'s stopped flag and base state. -/
theorem product_wait_node_state_eq
    {s t : NetworkState State taskCount Edge M} {δ : Real}
    (hstep : GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s (.wait δ) t)
    (i : Node) :
    (t (.inl i)).state = (s (.inl i)).state := by
  have hdel : MMTGeneralTimed.DelayStep
      (stoppedEndpointMMT P processTasks taskIndex I i) (s (.inl i)) δ (t (.inl i)) :=
    hstep.2 (.inl i)
  exact hdel.state_eq

/-- A `.stop i` product step sets node `i`'s stopped flag to `true` and preserves
its base state. -/
theorem product_step_own_stop
    {s t : NetworkState State taskCount Edge M} {i : Node}
    (hstep : GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s (.act (.stop i)) t) :
    (t (.inl i)).state = (true, endpointBase s i) := by
  have hrole_ptp : PointToPoint.role G (.inl i)
      (.stop i : PointToPoint.Action Node Edge M Input Output Local) = .input :=
    role_own_stop G i
  have hne_abs : PointToPoint.role G (.inl i)
      (.stop i : PointToPoint.Action Node Edge M Input Output Local) ≠ .absent := by
    rw [hrole_ptp]
    intro h
    cases h
  have hbase := product_discrete_node_stopStep hstep hne_abs
  have hrole_proc : (P.process i).role (.stop i) = .input := by
    rw [P.interface i (.stop i)]
    exact hrole_ptp
  exact (StoppedTimedNetwork.stopStep_own_stop (P.process i) i hrole_proc).1 hbase

/-- A stopped node cannot take any locally controlled product step. -/
theorem product_step_no_local_of_stopped
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    {s t : NetworkState State taskCount Edge M}
    {i : Node} {a : PointToPoint.Action Node Edge M Input Output Local}
    (hloc : LocallyControlled (P.process i) a)
    (hstopped : endpointStopped s i = true) :
    ¬ GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s (.act a) t := by
  intro hstep
  have hne_abs : PointToPoint.role G (.inl i) a ≠ .absent := by
    rw [← P.interface i a]
    rcases hloc with h | h <;> (rw [h]; intro hc; cases hc)
  have hbase := product_discrete_node_stopStep hstep hne_abs
  exact StoppedTimedNetwork.stopStep_no_local_of_stopped (P.process i) i hloc hstopped hbase

/-- In particular, a stopped source cannot take a `send e m` product step. -/
theorem product_step_no_send_of_stopped
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    {s t : NetworkState State taskCount Edge M} {e : Edge} {m : M}
    (hstopped : endpointStopped s (G.source e) = true) :
    ¬ GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s (.act (.send e m)) t := by
  have hloc : LocallyControlled (P.process (G.source e)) (.send e m) := by
    left
    rw [P.interface (G.source e) (.send e m)]
    exact role_source_send G e m
  exact product_step_no_local_of_stopped hNode hEdge P processTasks taskIndex I delay hloc hstopped

/-- Receiving a message on edge `e` at a stopped target stutters on the target's
stopped flag and base state. -/
theorem product_step_receive_stopped_target_stutters
    {s t : NetworkState State taskCount Edge M} {e : Edge} {m : M}
    (hstep : GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s (.act (.receive e m)) t)
    (hstopped : endpointStopped s (G.target e) = true) :
    (t (.inl (G.target e))).state = (s (.inl (G.target e))).state := by
  have hrole_ptp : PointToPoint.role G (.inl (G.target e))
      (.receive e m : PointToPoint.Action Node Edge M Input Output Local) = .input :=
    role_target_receive G e m
  have hne_abs : PointToPoint.role G (.inl (G.target e))
      (.receive e m : PointToPoint.Action Node Edge M Input Output Local) ≠ .absent := by
    rw [hrole_ptp]
    intro h
    cases h
  have hbase := product_discrete_node_stopStep hstep hne_abs
  have hrole_proc : (P.process (G.target e)).role (.receive e m) = .input := by
    rw [P.interface (G.target e) (.receive e m)]
    exact hrole_ptp
  have hne_stop :
      (.receive e m : PointToPoint.Action Node Edge M Input Output Local) ≠
        .stop (G.target e) := by
    intro h
    cases h
  exact (StoppedTimedNetwork.stopStep_other_input_stopped (P.process (G.target e)) (G.target e)
    hrole_proc hne_stop hstopped).1 hbase

/-- A queued head can be received without changing any endpoint when its target
is stopped and the target's clock state is well timed. -/
theorem product_receive_enabled_of_stopped
    {s : NetworkState State taskCount Edge M} {e : Edge}
    {packet : GeneralTimedFIFO.Packet M} {tail : List (GeneralTimedFIFO.Packet M)}
    (queue : (linkState s e).queue = packet :: tail)
    (stopped : endpointStopped s (G.target e) = true)
    (clock : MMTGeneralTimed.WellTimed
      (stoppedEndpointMMT P processTasks taskIndex I (G.target e))
      (endpointClockState s (G.target e))) :
    GeneralTimed.Step (network hNode hEdge P processTasks taskIndex I delay) s
      (.act (.receive e packet.payload))
      (Function.update s (.inr e) ⟨(linkState s e).clock, tail⟩) := by
  let a : PointToPoint.Action Node Edge M Input Output Local := .receive e packet.payload
  let next := Function.update s (.inr e) (⟨(linkState s e).clock, tail⟩ :
    GeneralTimedFIFO.State M)
  change GeneralTimed.Step (network hNode hEdge P processTasks taskIndex I delay) s (.act a) next
  refine (GeneralTimedFamily.product_step_iff
    (compatible hNode hEdge P processTasks taskIndex I delay) (.act a)).2 ⟨?_, ?_⟩
  · intro absent
    have h := (GeneralTimedFamily.familyRole_absent_iff _ _).mp absent (.inr e)
    rw [family_role] at h
    simp [a, PointToPoint.role, PointToPoint.control] at h
  · intro component
    change GeneralTimed.Participates (family P processTasks taskIndex I delay component)
      (s component) a (next component)
    unfold GeneralTimed.Participates
    rw [family_role]
    cases component with
    | inl i =>
      have unchanged : next (.inl i) = s (.inl i) :=
        Function.update_of_ne (by simp) _ _
      rw [unchanged]
      by_cases target : i = G.target e
      · subst i
        rw [show PointToPoint.role G (.inl (G.target e)) a = .input from
          role_target_receive G e packet.payload]
        change MMTGeneralTimed.DiscreteStep (stoppedEndpointMMT P processTasks taskIndex I
          (G.target e)) (s (.inl (G.target e))) a (s (.inl (G.target e)))
        have disabled (c : Fin (taskCount (G.target e))) :
            ¬ MMT.taskEnabled (stoppedEndpointMMT P processTasks taskIndex I (G.target e))
              (s (.inl (G.target e))).state c := by
          rw [← (taskIndex (G.target e)).apply_symm_apply c]
          exact stoppedEndpointMMT_taskDisabled_of_stopped P processTasks taskIndex I
            (G.target e) _ _ stopped
        have noTask : (stoppedEndpointMMT P processTasks taskIndex I (G.target e)).task a = none :=
          MMT.task_none_of_input _ ((P.interface (G.target e) a).trans
            (role_target_receive G e packet.payload))
        refine ⟨StoppedTimedNetwork.stopProcess_receive_enabled_after_stop
          P e packet.payload _ stopped, rfl, ?_, clock.deadline_ok, ?_, ?_, ?_⟩
        · intro c assigned
          rw [noTask] at assigned
          cases assigned
        · intro c enabled
          exact (disabled c enabled).elim
        · intro c enabled
          exact (disabled c enabled).elim
        · exact clock.disabled_canon
      · have absent : PointToPoint.role G (.inl i) a = .absent := by
          simp [a, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm target]
        simp [absent]
    | inr edge =>
      by_cases same : edge = e
      · subst edge
        change (if PointToPoint.role G (.inr e) a = .absent then _
          else linkDiscrete e (delay e) (s (.inr e)) a (next (.inr e)))
        have role : PointToPoint.role G (.inr e) a = .output := by
          simp [a, PointToPoint.role, PointToPoint.control]
        rw [ite_eq_right (show PointToPoint.role G (.inr e) a ≠ .absent by simp [role])]
        simp only [linkDiscrete, a, edgeAction]
        refine ⟨packet.deadline, tail, ?_, ?_⟩
        · cases packet
          exact queue
        · exact Function.update_self _ _ _
      · have unchanged : next (.inr edge) = s (.inr edge) :=
          Function.update_of_ne (by simpa using same) _ _
        have absent : PointToPoint.role G (.inr edge) a = .absent := by
          simp [a, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm same]
        simp [absent, unchanged]

/-- A stopped target cannot block an awaiting head receive after any finite run. -/
theorem receive_enabled_after_stop
    {start s : NetworkState State taskCount Edge M}
    {events : List (GeneralTimed.Event (PointToPoint.Action Node Edge M Input Output Local))}
    (run : GeneralTimed.FiniteRun (network hNode hEdge P processTasks taskIndex I delay)
      start events s) {e : Edge}
    {packet : GeneralTimedFIFO.Packet M} {tail : List (GeneralTimedFIFO.Packet M)}
    (queue : (linkState s e).queue = packet :: tail)
    (stopped : endpointStopped s (G.target e) = true) :
    GeneralTimed.Step (network hNode hEdge P processTasks taskIndex I delay) s
      (.act (.receive e packet.payload))
      (Function.update s (.inr e) ⟨(linkState s e).clock, tail⟩) :=
  product_receive_enabled_of_stopped queue stopped
    (MMTGeneralTimed.finiteRun_wellTimed (GeneralTimedFamily.project_finiteRun
      (compatible hNode hEdge P processTasks taskIndex I delay) (.inl (G.target e)) run))

/-- Once node `i` is stopped, every product step (discrete or delay) preserves its
stopped flag and base state. -/
theorem product_step_stopped_stutters
    {s t : NetworkState State taskCount Edge M}
    {ev : GeneralTimed.Event (PointToPoint.Action Node Edge M Input Output Local)}
    (hstep : GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay) s ev t)
    {i : Node} (hstopped : endpointStopped s i = true) :
    (t (.inl i)).state = (s (.inl i)).state := by
  cases ev with
  | wait δ =>
    exact product_wait_node_state_eq hstep i
  | act a =>
    by_cases hrole : PointToPoint.role G (.inl i) a = .absent
    · exact congrArg MMTGeneralTimed.ClockState.state
        (product_discrete_node_absent_stutters hstep hrole)
    · have hbase := product_discrete_node_stopStep hstep hrole
      exact StoppedTimedNetwork.stopStep_stutters_of_stopped (P.process i) i hbase hstopped

/-- Along any infinite product run, a stopped node's stopped flag and base state
persist to every later index `k₂ ≥ k₁`. -/
theorem run_stopped_persists
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    {u : Node} {k₁ k₂ : Nat}
    (hstopped : endpointStopped (r.state k₁) u = true)
    (hle : k₁ ≤ k₂) :
    (r.state k₂ (.inl u)).state = (r.state k₁ (.inl u)).state := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst hk
    rfl
  | succ k ih =>
    by_cases hlt : k₁ ≤ k
    · have hprev := ih hlt
      have hstopped_k : endpointStopped (r.state k) u = true := by
        dsimp only [endpointStopped]
        rw [hprev]
        exact hstopped
      have hstep_eq := product_step_stopped_stutters (r.step k) hstopped_k
      exact hstep_eq.trans hprev
    · have hk : k₁ = k + 1 := by omega
      subst hk
      rfl

/-- After a `.stop u` event at index `k`, node `u` remains stopped with its base
state frozen at `endpointBase (r.state k) u` for every index `k' > k`. -/
theorem run_after_stop_persists
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    {u : Node} {k k' : Nat}
    (hstop : r.event k = .act (.stop u))
    (hlt : k < k') :
    (r.state k' (.inl u)).state = (true, endpointBase (r.state k) u) := by
  have hstep_k : GeneralTimed.Step
      (network hNode hEdge P processTasks taskIndex I delay)
      (r.state k) (.act (.stop u)) (r.state (k + 1)) := by
    rw [← hstop]
    exact r.step k
  have hsucc : (r.state (k + 1) (.inl u)).state = (true, endpointBase (r.state k) u) :=
    product_step_own_stop hstep_k
  have hstopped_succ : endpointStopped (r.state (k + 1)) u = true :=
    congrArg Prod.fst hsucc
  have hpers := run_stopped_persists r hstopped_succ (Nat.succ_le_of_lt hlt)
  exact hpers.trans hsucc

end ProductStopping

/-! ### Timely unique FIFO delivery and stopped-target persistence -/

section TimelyDelivery

variable {Node Edge M Input Output Local : Type} [DecidableEq Node] [DecidableEq Edge]
variable {State : Node → Type} {G : PointToPoint.Topology Node Edge}

/-- The exact FIFO occurrence at the two retained indices and its global receive. -/
structure TransitDelivery
    {hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes}
    {hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges}
    {P : PointToPoint.Endpoints G State M Input Output Local}
    {processTasks : ∀ i : Node, TaskPartition (P.process i)}
    {taskCount : Node → Nat}
    {taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i)}
    {I : StoppedTimedNetwork.ProcessInterval}
    {delay : Edge → Real}
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible) (e : Edge) (m : M) (i sendIndex receiveIndex j : Nat) : Prop where
  send_index : (linkProjection hNode hEdge P processTasks taskIndex I delay r hr e).index sendIndex = i
  receive_index :
    (linkProjection hNode hEdge P processTasks taskIndex I delay r hr e).index receiveIndex = j
  later : i < j
  receive : r.event j = .act (.receive e m)
  deadline : GeneralTimed.elapsed r.event j ≤ GeneralTimed.elapsed r.event i + delay e
  tracked :
    let fifo := linkFIFORun hNode hEdge P processTasks taskIndex I delay r hr e
    GeneralTimedFIFO.Tracked fifo (GeneralTimedFIFO.sentPacket (delay e) fifo sendIndex m)
      (sendIndex + 1) (r.state i (.inr e)).queue receiveIndex
  removal :
    let packet := GeneralTimedFIFO.sentPacket (delay e)
      (linkFIFORun hNode hEdge P processTasks taskIndex I delay r hr e) sendIndex m
    ∃ tail, (r.state j (.inr e)).queue = packet :: tail ∧ (r.state (j + 1) (.inr e)).queue = tail

/-- Main timely unique FIFO delivery theorem on the composed general timed network:
for any admissible product run `r` with nonnegative edge bounds `delay`, every
`send e m` at global index `i` is uniquely delivered as that exact FIFO packet
occurrence by `receive e m` at some global index `j > i` by time
`elapsed r.event i + delay e`, preserving the `GeneralTimedFIFO.Tracked`
occurrence certificate and before and after removal link queue identities. -/
theorem send_delivered_unique
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (hdelay : ∀ e : Edge, 0 ≤ delay e)
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible)
    {e : Edge} {m : M} {i : Nat}
    (hsend : r.event i = .act (.send e m)) :
    ∃ sendIndex, ∃! pair : Nat × Nat,
      TransitDelivery r hr e m i sendIndex pair.1 pair.2 := by
  let r_fifo := linkFIFORun hNode hEdge P processTasks taskIndex I delay r hr e
  let proj := linkProjection hNode hEdge P processTasks taskIndex I delay r hr e
  let r_link := linkProjectedRun hNode hEdge P processTasks taskIndex I delay r hr e
  have hr_link : r_link.Admissible :=
    GeneralTimedFamily.projectInfiniteRun_admissible
      (A := family P processTasks taskIndex I delay)
      (compat := compatible hNode hEdge P processTasks taskIndex I delay)
      r hr (.inr e)
  have hr_fifo : r_fifo.Admissible := toFIFORun_admissible r_link hr_link
  have hpresent :
      GeneralTimed.LabelPresent
        (family P processTasks taskIndex I delay (.inr e)).role (r.event i) := by
    rw [hsend]
    dsimp only [GeneralTimed.LabelPresent, family, timedLink, linkRole, edgeAction]
    simp [GeneralTimedFIFO.role]
  obtain ⟨i_loc, hi_loc⟩ := (proj.range_iff i).2 hpresent
  have hsend_link : r_link.event i_loc = .act (.send e m) := by
    rw [proj.event_eq i_loc, hi_loc, hsend]
  have hsend_fifo : r_fifo.event i_loc = .act (.send m) :=
    toFIFORun_event_send r_link hsend_link
  have hstate_i : r_fifo.state i_loc = r.state i (.inr e) := by
    change r_link.state i_loc = r.state i (.inr e)
    rw [proj.src_state_eq i_loc, hi_loc]
  have helapsed_i : GeneralTimed.elapsed r_fifo.event i_loc = GeneralTimed.elapsed r.event i := by
    calc
      _ = GeneralTimed.elapsed r_link.event i_loc := toFIFORun_elapsed r_link i_loc
      _ = GeneralTimed.elapsed r.event (proj.index i_loc) := proj.elapsed_eq i_loc
      _ = _ := by rw [hi_loc]
  obtain ⟨j_loc, hlt_loc, htrack_fifo, hrec_fifo,
    ⟨post, hq_before_fifo, hq_after_fifo⟩, htime_fifo⟩ :=
    GeneralTimedFIFO.send_delivered (hdelay e) r_fifo hr_fifo hsend_fifo
  let j := proj.index j_loc
  have hlt_glob : i < j := by
    rw [← hi_loc]
    exact proj.strictMono hlt_loc
  have hrec_link : r_link.event j_loc = .act (.receive e m) :=
    link_event_of_toFIFORun_receive r_link hrec_fifo
  have hrec_glob : r.event j = .act (.receive e m) := by
    rw [← proj.event_eq j_loc]
    exact hrec_link
  have helapsed_j : GeneralTimed.elapsed r_fifo.event j_loc = GeneralTimed.elapsed r.event j := by
    exact (toFIFORun_elapsed r_link j_loc).trans (proj.elapsed_eq j_loc)
  have htime_glob :
      GeneralTimed.elapsed r.event j ≤ GeneralTimed.elapsed r.event i + delay e := by
    rw [← helapsed_j, ← helapsed_i]
    exact htime_fifo
  have hstate_j : r_fifo.state j_loc = r.state j (.inr e) := by
    change r_link.state j_loc = r.state (proj.index j_loc) (.inr e)
    exact proj.src_state_eq j_loc
  have hstate_j_succ : r_fifo.state (j_loc + 1) = r.state (j + 1) (.inr e) := by
    change r_link.state (j_loc + 1) = r.state (proj.index j_loc + 1) (.inr e)
    exact proj.dst_state_eq j_loc
  have htrack_glob :
      GeneralTimedFIFO.Tracked r_fifo
        (GeneralTimedFIFO.sentPacket (delay e) r_fifo i_loc m)
        (i_loc + 1) (r.state i (.inr e)).queue j_loc := by
    rw [← hstate_i]
    exact htrack_fifo
  have hq_before_glob :
      (r.state j (.inr e)).queue =
        GeneralTimedFIFO.sentPacket (delay e) r_fifo i_loc m :: post := by
    rw [← hstate_j]
    exact hq_before_fifo
  have hq_after_glob : (r.state (j + 1) (.inr e)).queue = post := by
    rw [← hstate_j_succ]
    exact hq_after_fifo
  refine ⟨i_loc, (j_loc, j), ⟨hi_loc, rfl, hlt_glob, hrec_glob, htime_glob,
    htrack_glob, ⟨post, hq_before_glob, hq_after_glob⟩⟩, ?_⟩
  intro candidate h
  have tracked := h.tracked
  change GeneralTimedFIFO.Tracked r_fifo (GeneralTimedFIFO.sentPacket (delay e) r_fifo i_loc m)
    (i_loc + 1) (r.state i (.inr e)).queue candidate.1 at tracked
  rw [← hstate_i] at tracked
  have eq := tracked.unique htrack_fifo
  have indexEq : proj.index candidate.1 = candidate.2 := h.receive_index
  exact Prod.ext eq (indexEq.symm.trans (congrArg proj.index eq))

/-- If the destination has stopped by the matching receive, the destination state
at the receive and just after it is the same as at the given stopped boundary.
This also covers a stop after the send while the packet is still queued. -/
theorem send_delivered_stopped_target
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (hdelay : ∀ e : Edge, 0 ≤ delay e)
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible)
    {e : Edge} {m : M} {i : Nat}
    (hsend : r.event i = .act (.send e m)) :
    ∃ sendIndex receiveIndex j,
      TransitDelivery r hr e m i sendIndex receiveIndex j ∧
        ∀ k, k ≤ j → endpointStopped (r.state k) (G.target e) = true →
          (r.state j (.inl (G.target e))).state = (r.state k (.inl (G.target e))).state ∧
          (r.state (j + 1) (.inl (G.target e))).state = (r.state k (.inl (G.target e))).state := by
  obtain ⟨sendIndex, ⟨receiveIndex, j⟩, delivered, _⟩ :=
    send_delivered_unique hNode hEdge P processTasks taskIndex I delay hdelay r hr hsend
  refine ⟨sendIndex, receiveIndex, j, delivered, ?_⟩
  intro k le stopped
  exact ⟨run_stopped_persists r stopped le,
    run_stopped_persists r stopped (Nat.le_succ_of_le le)⟩

end TimelyDelivery

end DistributedAlgorithms.IOA.StoppedTimedTransit

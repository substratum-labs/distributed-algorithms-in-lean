import DistributedAlgorithms.IOA.AsyncGHSBranch
import DistributedAlgorithms.IOA.Invariants

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

def ActivePortUnrejected (s : State Port) : Prop :=
  ∀ p, s.testing = some p → s.status p ≠ .rejected

/-- An active slot after a step either refers to the same previously selected
port, which the step did not newly reject, or refers to a Basic port. -/
def ActiveSlotStep (s t : State Port) : Prop :=
  ∀ p, t.testing = some p →
    (s.testing = some p ∧ (s.status p ≠ .rejected → t.status p ≠ .rejected)) ∨
      t.status p = .basic

private theorem slot_unchanged {s t : State Port}
    (testing : t.testing = s.testing) (status : t.status = s.status) : ActiveSlotStep s t :=
  fun _ owned => Or.inl ⟨testing.symm ▸ owned, fun h => status.symm ▸ h⟩

private theorem ActiveSlotStep.unrejected {s t : State Port} (step : ActiveSlotStep s t)
    (safe : ActivePortUnrejected s) : ActivePortUnrejected t := by
  intro p owned
  rcases step p owned with ⟨old, keep⟩ | basic
  · exact keep (safe p old)
  · simp [basic]

variable [DecidableEq Port]

private theorem select_active_step (s : State Port) (e : Port) :
    ActiveSlotStep s (select s e) := by
  intro p owned
  refine Or.inl ⟨owned, fun old => ?_⟩
  by_cases same : p = e
  · simp [select,same]
  · simpa [select,same] using old

private theorem wake_active_step (ports : List Port) (w : Port → Nat) (s : State Port) :
    ActiveSlotStep s (wake ports w s) := by
  unfold wake
  split
  · split
    · exact slot_unchanged rfl rfl
    · intro p owned
      exact select_active_step _ _ p owned
  · exact slot_unchanged rfl rfl

omit [DecidableEq Port] in
private theorem relay_active_step (s : State Port) : ActiveSlotStep s (relayReport s) := by
  unfold relayReport
  split
  · split <;> exact slot_unchanged rfl rfl
  · exact slot_unchanged rfl rfl

omit [DecidableEq Port] in
private theorem relay_retains_slot (s : State Port) : (relayReport s).testing = s.testing := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem probe_selects_basic (ports : List Port) (w : Port → Nat) (s : State Port) :
    ∀ p, (probe ports w s).testing = some p → (probe ports w s).status p = .basic := by
  unfold probe
  split
  · intro p owned
    rw [relay_retains_slot] at owned
    cases owned
  · rename_i p chosen
    intro e owned
    have same : p = e := Option.some.inj owned
    subst e
    have basic := (List.mem_filter.mp (least_spec w chosen).1).2
    simpa [emit] using basic

private theorem follow_active_step (s : State Port) : ActiveSlotStep s (followBest s) := by
  unfold followBest
  split
  · exact slot_unchanged rfl rfl
  · split
    · exact slot_unchanged rfl rfl
    · intro p owned
      exact select_active_step _ _ p owned

private theorem connect_active_step (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) : ActiveSlotStep s (receiveConnect ports w s p l) := by
  have awake := wake_active_step ports w s
  have selected : ActiveSlotStep s (select (wake ports w s) p) := by
    intro q owned
    obtain ⟨old, retained⟩ | basic := awake q owned
    · exact Or.inl ⟨old, fun notRejected => by
        by_cases same : q = p
        · simp [select,same]
        · simpa [select,same] using retained notRejected⟩
    · exact Or.inl ⟨by
        unfold wake at owned
        split at owned
        · split at owned <;> exact owned
        · exact owned, fun _ => by
        by_cases same : q = p
        · simp [select,same]
        · simp [select,same,basic]⟩
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact selected
    · split <;> exact selected
  · split <;> exact awake

private theorem test_active_step (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) (f : Option Nat) :
    ActiveSlotStep s (receiveTest ports w s p l f) := by
  have awake := wake_active_step ports w s
  unfold receiveTest
  dsimp only
  split
  · exact awake
  · split
    · exact awake
    · split
      · exact fun q owned => Or.inr (probe_selects_basic _ _ _ q owned)
      · rename_i other
        intro q owned
        have slot : (wake ports w s).testing = some q := by
          change (rejectBasic (wake ports w s) p).testing = some q at owned
          unfold rejectBasic at owned
          split at owned <;> exact owned
        have different : q ≠ p := by
          rintro rfl
          exact other slot
        have status : (rejectBasic (wake ports w s) p).status q = (wake ports w s).status q := by
          unfold rejectBasic
          split
          · simp [different]
          · rfl
        change _ ∨ (rejectBasic (wake ports w s) p).status q = .basic
        have prior := awake q slot
        rw [← status] at prior
        exact prior

private theorem report_active_step (s : State Port) (p : Port) (v : Option Nat) :
    ActiveSlotStep s (receiveReport s p v) := by
  unfold receiveReport
  split
  · unfold updateBest
    split <;> intro q owned <;> exact relay_active_step _ q owned
  · split
    · exact slot_unchanged rfl rfl
    · split
      · exact follow_active_step _
      · split <;> exact slot_unchanged rfl rfl

private theorem dispatch_active_step (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (packet : Packet) :
    ActiveSlotStep s (dispatch ports w s p packet) := by
  cases packet with
  | connect => exact connect_active_step _ _ _ _ _
  | initiate =>
    unfold dispatch receiveInitiate
    dsimp only
    split
    · exact fun q owned => Or.inr (probe_selects_basic _ _ _ q owned)
    · exact slot_unchanged rfl rfl
  | test => exact test_active_step _ _ _ _ _ _
  | accept =>
    intro q owned
    change (relayReport (updateBest {s with testing := none} p (some (w p)))).testing =
      some q at owned
    rw [relay_retains_slot] at owned
    unfold updateBest at owned
    split at owned <;> cases owned
  | reject => exact fun q owned => Or.inr (probe_selects_basic _ _ _ q owned)
  | report => exact report_active_step _ _ _
  | changeRoot => exact follow_active_step _

variable {G : Links Node Port}

theorem local_active_slot_step {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) : ActiveSlotStep s t := by
  cases a with
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact slot_unchanged rfl rfl
    · exact wake_active_step _ _ _
  | respond _ x => exact x.elim
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact slot_unchanged rfl rfl
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact slot_unchanged rfl rfl
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,_,rfl⟩ := step
    cases head : s.inbox with
    | nil =>
      simp only [handle, head]
      exact slot_unchanged rfl rfl
    | cons packet tail =>
      obtain ⟨p,m⟩ := packet
      simp only [handle, head]
      intro q owned
      exact dispatch_active_step _ _ {s with inbox := tail} p m q owned

variable [DecidableEq Node]

theorem network_active_slot_step {s t : Config Node Port} {a : Action Node Port} {i : Node}
    (step : (network G).step s a t) : ActiveSlotStep (s (.inl i)) (t (.inl i)) := by
  have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
    exact slot_unchanged rfl rfl
  · exact local_active_slot_step part

/-- A process's active test slot is never on a port marked Rejected, including
during crossed retries. The property uses the executability of the local handlers
alone and needs neither fragment coherence nor a message-count hypothesis. -/
theorem active_port_unrejected_invariant :
    (network G).IsInvariant (fun s => ∀ i, ActivePortUnrejected (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have initialized : s (.inl i) = initial := init (.inl i)
    rw [initialized]
    simp [ActivePortUnrejected,initial]
  · intro s a t _ safe step i
    exact (network_active_slot_step step).unrejected (safe i)


end DistributedAlgorithms.GHS.Protocol


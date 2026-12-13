import DistributedAlgorithms.IOA.AsyncTurnClientReplay

/-! Decision observations and fairness of reconstructed turn-restricted clients. -/
namespace DistributedAlgorithms.IOA.AsyncTurnClient

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicSubstitution
open DistributedAlgorithms.SharedMemory.AtomicComposition (Completes)
open DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR

variable {n : Nat} {Addr Val Local User Decision : Type} [DecidableEq Addr]
variable {P : Client n Addr Val Local User Decision} {value : Addr → Val}

/-- User events and decisions retain their indices relative to every other
user event and decision. The internal tag can be erased by the observer. -/
theorem Run.originalObservation (r : Run P value) :
    r.atomicWord.filterMap SpecEvent.toUser = r.word.filterMap ImplEvent.toUser := by
  obtain ⟨_, eq, _⟩ := r.originalReplay
  have viaSpec : ∀ a : AtomicLabel n Addr Val User Decision,
      a.toUser = a.toExtern.bind ExternEvent.toUser := by intro a; cases a <;> rfl
  have viaImpl : ∀ a : Label n Addr Val User Decision,
      a.toUser = a.toExtern.bind ExternEvent.toUser := by intro a; cases a <;> rfl
  calc
    _ = (r.atomicWord.filterMap SpecEvent.toExtern).filterMap ExternEvent.toUser := by
      rw [Word.filterMap_filterMap]
      exact congrArg (fun f => r.atomicWord.filterMap f) (funext viaSpec)
    _ = (r.retimedWord.filterMap ImplEvent.toExtern).filterMap ExternEvent.toUser := by rw [eq]
    _ = r.retimedWord.filterMap ImplEvent.toUser := by
      rw [Word.filterMap_filterMap]
      exact congrArg (fun f => r.retimedWord.filterMap f) (funext viaImpl).symm
    _ = _ := retimeWord_filterMap_toUser id () r.stopCut r.word

theorem Run.originalStopped (r : Run P value) (i : Fin n) :
    (∃ k, r.atomicWord.get? k = some (.stop i ())) ↔
      (∃ k, r.emit k = some (.client i .stop)) := by
  obtain ⟨_, eq, _⟩ := r.originalReplay
  have stoppedSpec : (∃ k, r.atomicWord.get? k = some (.stop i ())) ↔
      ∃ k, (r.atomicWord.filterMap SpecEvent.toExtern).get? k = some (.stop i ()) := by
    constructor
    · rintro ⟨k, hit⟩
      have mapped : (r.atomicWord.get? k).bind SpecEvent.toExtern = some (.stop i ()) := by
        rw [hit]; rfl
      exact ⟨_, Word.filterMap_at_count _ _ mapped⟩
    · rintro ⟨k, hit⟩
      obtain ⟨j, _, preimage⟩ := (Word.filterMap_get?_iff _ _ k _).mp hit
      obtain ⟨event, he, eq⟩ := Option.bind_eq_some_iff.mp preimage
      cases event <;> simp [SpecEvent.toExtern] at eq
      rename_i p label
      cases label
      exact ⟨j, eq ▸ he⟩
  have stoppedImpl : (∃ k, r.retimedWord.get? k = some (.stop i ())) ↔
      ∃ k, (r.retimedWord.filterMap ImplEvent.toExtern).get? k = some (.stop i ()) := by
    constructor
    · rintro ⟨k, hit⟩
      have mapped : (r.retimedWord.get? k).bind ImplEvent.toExtern = some (.stop i ()) := by
        rw [hit]; rfl
      exact ⟨_, Word.filterMap_at_count _ _ mapped⟩
    · rintro ⟨k, hit⟩
      obtain ⟨j, _, preimage⟩ := (Word.filterMap_get?_iff _ _ k _).mp hit
      obtain ⟨event, he, eq⟩ := Option.bind_eq_some_iff.mp preimage
      cases event <;> simp [ImplEvent.toExtern] at eq
      rename_i p label
      cases label
      exact ⟨j, eq ▸ he⟩
  rw [stoppedSpec, eq, ← stoppedImpl]
  exact (retimeWord_exists_stop_iff (fun _ => rfl) (fun _ => rfl) (r.blockingReplay i) ()).trans
    r.word_stop_exists

private theorem Run.liveInvocationSelected (r : Run P value) (fair : r.RegisterFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed)
    {i : Fin n} (correct : i ∉ failed) {j x inp}
    (invoke : r.emit j = some (.client i (.invoke x inp))) :
    ∃ cut access, j < cut ∧ access.port = i ∧ (j, access) ∈ r.accessCuts cut := by
  classical
  obtain ⟨k, after, result, reply, _⟩ := r.registerCallCompletes fair bound majority stops correct invoke
  let follows t := j < t ∧ ∃ address out, r.emit t = some (.client i (.reply address out))
  have has : ∃ t, follows t := ⟨k, after, x, result, reply⟩
  obtain ⟨later, address, out, response⟩ := Nat.find_spec has
  have noEarlier t y res (lo : j < t) (hi : t < Nat.find has)
      (h : r.emit t = some (.client i (.reply y res))) : False :=
    Nat.find_min has hi ⟨lo, y, res, h⟩
  obtain ⟨rfl, quiet⟩ := r.firstReplyOrigin invoke later response noEarlier
  obtain ⟨cut, _, row, present, index, owner, _, _⟩ := r.cutRows_forReply later invoke quiet response
  have chosen : (j,row.access) ∈ r.accessCuts cut := r.accessCuts_iff.mpr
    ⟨row, (r.cutRows_origin x present).2.2.1.symm ▸ present, index, rfl⟩
  exact ⟨cut, row.access, r.accessCuts_valid.after cut j _ chosen, owner, chosen⟩

def AtomicLabel.systemAt (i : Fin n) : AtomicLabel n Addr Val User Decision → Prop
  | .access p _ | .user p (.decide _) | .user p .localStep => p = i
  | _ => False

private theorem Run.system_projection (r : Run P value) (fair : r.RegisterFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed)
    {i : Fin n} (correct : i ∉ failed) {j a}
    (physical : r.portEmit i j = some a) (system : a.system) :
    ∃ k ≥ origTick n j, ∃ event ∈ abstractBlock r.retimedWord r.chosen k,
      AtomicLabel.systemAt i event := by
  have actual := (r.portEmit_eq_some i j _).mp physical
  cases a with
  | invoke x inp =>
    obtain ⟨cut, access, later, owner, chosen⟩ :=
      r.liveInvocationSelected fair bound majority stops correct actual
    refine ⟨origTick n cut, origTick_le_origTick.mpr later.le, .ofAccess access, ?_, owner⟩
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨access, List.mem_map.mpr ⟨(origTick n j, access), ?_, rfl⟩, rfl⟩
    exact r.retimedCuts_iff.mpr ⟨j, cut, rfl, rfl, chosen⟩
  | localStep =>
    have atTick : r.retimedWord.get? (origTick n j) = some (.user i .localStep) :=
      retimeWord_get?_origTick_nonStop
        (show r.word.get? j = some (.user i .localStep) by
          simp [Run.word, Word.ofStream, Run.labelAt, actual, Event.label, Action.label]) rfl
    refine ⟨origTick n j, le_rfl, .user i .localStep, List.mem_append_right _ ?_, rfl⟩
    rw [atTick]
    simp [ImplEvent.toSpecList]
  | decide d =>
    have atTick : r.retimedWord.get? (origTick n j) = some (.user i (.decide d)) :=
      retimeWord_get?_origTick_nonStop
        (show r.word.get? j = some (.user i (.decide d)) by
          simp [Run.word, Word.ofStream, Run.labelAt, actual, Event.label, Action.label]) rfl
    refine ⟨origTick n j, le_rfl, .user i (.decide d), List.mem_append_right _ ?_, rfl⟩
    rw [atTick]
    simp [ImplEvent.toSpecList]
  | user | reply | stop => exact system.elim

theorem Run.cofinalSystem_projection (r : Run P value) (fair : r.RegisterFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed)
    {i : Fin n} (correct : i ∉ failed)
    (cofinal : UnboundedlyOften (fun j => ∃ a, r.portEmit i j = some a ∧ a.system)) :
    UnboundedlyOften (fun j => ∃ a, r.atomicWord.get? j = some a ∧ AtomicLabel.systemAt i a) := by
  intro lower
  obtain ⟨stage, late⟩ := later_blocks_have_late_events
    (abstractBlock r.retimedWord r.chosen) lower
  obtain ⟨j, hj, a, occurrence, system⟩ := cofinal stage
  obtain ⟨k, hk, event, member, own⟩ :=
    r.system_projection fair bound majority stops correct occurrence system
  have tick : j ≤ origTick n j := by
    unfold origTick
    rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨l, hl, hit⟩ := late k (hj.trans (tick.trans hk)) event member
  exact ⟨l, hl, event, by rwa [Run.atomicWord, contractWord_eq_flatten], own⟩

def systemDisabled (P : Client n Addr Val Local User Decision) (i : Fin n)
    (state : AtomicState n Addr Local Val) : Prop :=
  match state (.inl i) with
  | .active s => P.command i s = none
  | .stopped => True

def PortFair (P : Client n Addr Val Local User Decision) (i : Fin n)
    (w : Word (AtomicLabel n Addr Val User Decision))
    (state : Nat → AtomicState n Addr Local Val) : Prop :=
  UnboundedlyOften (fun j => ∃ a, w.get? j = some a ∧ a.systemAt i) ∨
    UnboundedlyOften (fun j => systemDisabled P i (state j))

private theorem Run.readyOften (r : Run P value) (registerFair : r.RegisterFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed)
    {i : Fin n} (correct : i ∉ failed) :
    UnboundedlyOften (fun j => ∃ s, (r.state j).client i = .ready s) := by
  intro j
  cases phase : (r.state j).client i with
  | ready s => exact ⟨j, le_rfl, s, phase⟩
  | stopped =>
    obtain ⟨k, _, stopped⟩ := r.stoppedOrigin phase
    exact (correct (stops k i stopped)).elim
  | waiting s address pending =>
    obtain ⟨k, le, out, hit⟩ := r.waitingResolves registerFair bound majority stops correct phase
    exact ⟨k + 1, le.trans (Nat.le_succ _), Action.step_reply_ready (r.portStep i k hit)⟩

private theorem Run.atomicReady (r : Run P value) {i j s}
    (nostop : ∀ k, r.emit k ≠ some (.client i .stop))
    (ready : (r.state j).client i = .ready s) :
    (r.retimedClients i).state (origTick n j) = .running s ∧
      ¬ Awaiting r.retimedWord (InvokesAt i) (RepliesAt i) (origTick n j) := by
  have nostopWord t (label : Unit) : r.word.get? t ≠ some (.stop i label) := by
    cases label
    exact fun h => nostop t (r.word_stop h)
  have nostopRetimed t (label : Unit) : r.retimedWord.get? t ≠ some (.stop i label) := by
    intro h
    obtain ⟨_, k, hit⟩ := (retimeWord_get?_eq_stop_iff (fun _ => rfl) (fun _ => rfl)
      (r.blockingReplay i)).mp h
    exact nostopWord k label hit
  have running : (r.retimedClients i).state (origTick n j) = .running s := by
    unfold Run.retimedClients
    rw [retimeReplay_state_origTick_noStop (hNoStop := nostopWord)]
    change ((r.state j).client i).blocking = _
    rw [ready]
    rfl
  refine ⟨running, ?_⟩
  rintro ⟨k, before, event, occurs, invocation, noReply⟩
  obtain ⟨req, rfl⟩ : ∃ req, event = .inv i req := by
    cases event <;> simp_all [InvokesAt]
  have noExit l e (lo : k < l) (hi : l < origTick n j) (hit : r.retimedWord.get? l = some e) :
      ¬ LeavesBlocked i e := by
    intro exit
    cases e with
    | resp p reply =>
      have equal : p = i := exit
      subst p
      exact noReply l lo hi ⟨.resp i reply, hit, rfl⟩
    | stop p label =>
      have equal : p = i := exit
      subst p
      exact nostopRetimed l label hit
    | user | inv | house => exact exit
  obtain ⟨_, _, _, wait⟩ := waiting_until_exit (r.retimedClients i) occurs before noExit
  have impossible := wait _ before le_rfl
  rw [running] at impossible
  cases impossible

private theorem origTick_ge (n j : Nat) : j ≤ origTick n j := by
  unfold origTick
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A fair physical run has an atomic replay fair at every port outside the
specified crash set. Safety replay itself requires neither fairness nor a
strict surviving majority. -/
theorem Run.fairOriginalReplay (r : Run P value) (registerFair : r.RegisterFair)
    (clientFair : r.ClientFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed) :
    ∃ replay : WordReplay (originalStep P) (rebuiltInitial P.initial value) r.atomicWord,
      ∀ i ∉ failed, PortFair P i r.atomicWord replay.state := by
  obtain ⟨replay, _, synchronized⟩ := r.originalReplay
  refine ⟨replay, ?_⟩
  intro i correct
  by_cases acts : UnboundedlyOften (fun j => ∃ a, r.portEmit i j = some a ∧ a.system)
  · exact Or.inl (r.cofinalSystem_projection registerFair bound majority stops correct acts)
  · right
    have noStop j (h : r.emit j = some (.client i .stop)) : False := correct (stops j i h)
    unfold UnboundedlyOften at acts
    push Not at acts
    obtain ⟨begin, quiet⟩ := acts
    unfold UnboundedlyOften
    by_contra! noDisabled
    obtain ⟨threshold, on⟩ := noDisabled
    let blocks := abstractBlock r.retimedWord r.chosen
    let clock j := Word.blockOffset blocks (origTick n j)
    have mono : Monotone clock := fun _ _ le => Word.blockOffset_mono blocks (origTick_le_origTick.mpr le)
    have covering k (seen : (replay.path.events.get? k).isSome) : ∃ j, k < clock j := by
      have present : (r.atomicWord.get? k).isSome := by
        simpa [WordReplay.path] using seen
      obtain ⟨a, aHit⟩ := Option.isSome_iff_exists.mp present
      have hit : (flattenBlocks blocks).get? k = some a := by
        simpa only [Run.atomicWord, contractWord_eq_flatten] using aHit
      obtain ⟨stage, full⟩ := flattenBlocks_clock_covers blocks hit
      exact ⟨stage, full.trans_le (Word.blockOffset_mono blocks (origTick_ge n stage))⟩
    have eventuallyOn : ∀ k ≥ threshold, ¬ systemDisabled P i (replay.path.stateAt k) := by
      intro k hk
      rw [replay.path_stateAt]
      exact on k hk
    obtain ⟨m, always⟩ := eventual_at_covering_clock replay.path clock mono covering
      (fun s => ¬ systemDisabled P i s) eventuallyOn
    obtain ⟨j, hj, s, ready⟩ := r.readyOften registerFair bound majority stops correct (max m begin)
    obtain ⟨running, waiting⟩ := r.atomicReady noStop ready
    have state := synchronized i (origTick n j) s waiting running
    have enabled := always j ((Nat.le_max_left _ _).trans hj)
    rw [replay.path_stateAt] at enabled
    have active : P.command i s ≠ none := by
      change ¬ systemDisabled P i (replay.state (Word.blockOffset blocks (origTick n j))) at enabled
      simpa [blocks, systemDisabled, state] using enabled
    obtain ⟨l, hl, a, hit, system⟩ := r.enabledCommandActs clientFair noStop ready
      (by simpa [nextAction] using active)
    exact quiet l ((Nat.le_max_right _ _).trans (hj.trans hl)) a hit system

/-- A decision task can use the entire observed port word, including user
actions, to specify safe participation. A correct port must decide under
that task's termination condition. -/
structure Task (n : Nat) (User Decision : Type) where
  safe : Word (Fin n × Observation User Decision) → Prop
  completeAt : Word (Fin n × Observation User Decision) → Fin n → Prop

structure Solves (D : Task n User Decision) (P : Client n Addr Val Local User Decision)
    (value : Addr → Val) (f : Nat) : Prop where
  safety : ∀ w, WordReplay (originalStep P) (rebuiltInitial P.initial value) w →
    D.safe (w.filterMap SpecEvent.toUser)
  termination : ∀ w (r : WordReplay (originalStep P) (rebuiltInitial P.initial value) w)
    (failed : Finset (Fin n)), failed.card ≤ f →
    (∀ k i, w.get? k = some (.stop i ()) → i ∈ failed) →
    (∀ i ∉ failed, PortFair P i w r.state) →
    ∀ i ∉ failed, D.completeAt (w.filterMap SpecEvent.toUser) i

/-- Turn-restricted decision-task transfer through a bank of concrete FIFO
SWMR ABD registers. Safety applies to every physical execution. Every
surviving port meets the same termination obligation under a fair physical
execution and the strict-majority crash bound. -/
theorem compile_solves {D : Task n User Decision} {f : Nat} (solution : Solves D P value f)
    (majority : 2 * f < n) (r : Run P value) :
    D.safe (r.word.filterMap ImplEvent.toUser) ∧
      ∀ (failed : Finset (Fin n)), failed.card ≤ f →
        (∀ j i, r.emit j = some (.client i .stop) → i ∈ failed) →
        r.RegisterFair → r.ClientFair →
        ∀ i ∉ failed, D.completeAt (r.word.filterMap ImplEvent.toUser) i := by
  constructor
  · obtain ⟨replay, _, _⟩ := r.originalReplay
    rw [← r.originalObservation]
    exact solution.safety _ replay
  · intro failed bound stops regFair clientFair i correct
    obtain ⟨replay, fair⟩ := r.fairOriginalReplay regFair clientFair bound majority stops
    rw [← r.originalObservation]
    refine solution.termination _ replay failed bound ?_ fair i correct
    intro j p h
    obtain ⟨k, physical⟩ := (r.originalStopped p).mp ⟨j, h⟩
    exact stops k p physical

end DistributedAlgorithms.IOA.AsyncTurnClient

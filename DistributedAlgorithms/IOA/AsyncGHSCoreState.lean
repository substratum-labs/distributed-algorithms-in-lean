import DistributedAlgorithms.IOA.AsyncGHSNetwork
import DistributedAlgorithms.IOA.Invariants

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

def SleepingCore (s : State Port) : Prop :=
  s.phase = .asleep → s.core = none

private structure CarriesCore (s t : State Port) : Prop where
  asleep : t.phase = .asleep → s.phase = .asleep
  coreEq : t.core = s.core
  parentEq : t.parent = s.parent
  level : t.level = s.level ∨ (t.level = 0 ∧ s.core = none)

private theorem CarriesCore.trans {s t u : State Port}
    (first : CarriesCore s t) (second : CarriesCore t u) : CarriesCore s u := by
  refine ⟨fun asleep => first.asleep (second.asleep asleep), second.coreEq.trans first.coreEq,
    second.parentEq.trans first.parentEq, ?_⟩
  rcases second.level with same | ⟨zero, empty⟩
  · rw [same]
    exact first.level
  · exact Or.inr ⟨zero, first.coreEq.symm.trans empty⟩

private theorem CarriesCore.stored {s t : State Port} (carry : CarriesCore s t)
    {f : Nat} (stored : t.core = some f) : s.core = some f ∧ t.level = s.level := by
  have old := carry.coreEq.symm.trans stored
  refine ⟨old, ?_⟩
  rcases carry.level with same | ⟨_, empty⟩
  · exact same
  · rw [old] at empty
    cases empty

private theorem same_core (s : State Port) : CarriesCore s s :=
  ⟨fun h => h, rfl, rfl, Or.inl rfl⟩

private inductive CoreEffect (s t : State Port) (installed : Nat → Nat → Prop) : Prop
  | carry (carry : CarriesCore s t)
  | install {l f : Nat} (awake : t.phase ≠ .asleep) (core : t.core = some f)
      (level : t.level = l) (incoming : installed l f)

private theorem CoreEffect.sleeping {s t : State Port} {installed : Nat → Nat → Prop}
    (effect : CoreEffect s t installed) (well : SleepingCore s) : SleepingCore t := by
  intro asleep
  cases effect with
  | carry keep => exact keep.coreEq.trans (well (keep.asleep asleep))
  | install awake => exact (awake asleep).elim

private theorem CoreEffect.stored {s t : State Port} {installed : Nat → Nat → Prop}
    (effect : CoreEffect s t installed) {f : Nat} (stored : t.core = some f) :
    (s.core = some f ∧ t.level = s.level) ∨ installed t.level f := by
  cases effect with
  | carry keep => exact Or.inl (keep.stored stored)
  | install _ core level incoming =>
    have same := Option.some.inj (core.symm.trans stored)
    exact Or.inr (level ▸ same ▸ incoming)

private theorem CoreEffect.coreless {s t : State Port} {installed : Nat → Nat → Prop}
    (effect : CoreEffect s t installed) (empty : t.core = none) :
    s.core = none ∧ (t.level = s.level ∨ t.level = 0) := by
  cases effect with
  | carry keep => exact ⟨keep.coreEq.symm.trans empty, keep.level.imp id And.left⟩
  | install _ core =>
    rw [core] at empty
    cases empty

variable [DecidableEq Port]

private theorem wake_carries {ports : List Port} {w : Port → Nat} {s : State Port}
    (well : SleepingCore s) : CarriesCore s (wake ports w s) := by
  unfold wake
  split
  · rename_i asleep
    split
    · exact ⟨Phase.noConfusion, rfl, rfl, Or.inl rfl⟩
    · exact ⟨Phase.noConfusion, rfl, rfl, Or.inr ⟨rfl, well asleep⟩⟩
  · exact same_core s

omit [DecidableEq Port] in
private theorem relay_carries (s : State Port) : CarriesCore s (relayReport s) := by
  unfold relayReport
  split
  · split
    · exact same_core s
    · exact ⟨Phase.noConfusion, rfl, rfl, Or.inl rfl⟩
  · exact same_core s

omit [DecidableEq Port] in
private theorem probe_carries (ports : List Port) (w : Port → Nat) (s : State Port) :
    CarriesCore s (probe ports w s) := by
  unfold probe
  split
  · have carried := relay_carries {s with testing := none}
    exact ⟨carried.asleep, carried.coreEq, carried.parentEq, carried.level⟩
  · exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩

omit [DecidableEq Port] in
private theorem best_carries (s : State Port) (p : Port) (w : Option Nat) :
    CarriesCore s (updateBest s p w) := by
  unfold updateBest
  split <;> exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩

private theorem rejected_carries (s : State Port) (p : Port) :
    CarriesCore s (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩

private theorem follow_carries (s : State Port) :
    CarriesCore s (followBest s) := by
  unfold followBest
  split
  · exact same_core s
  · split <;> exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩

private theorem connect_carries {ports : List Port} {w : Port → Nat} {s : State Port}
    (well : SleepingCore s) (p : Port) (k : Nat) :
    CarriesCore s (receiveConnect ports w s p k) := by
  refine (wake_carries (ports := ports) (w := w) well).trans ?_
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
    · split <;> exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
  · split <;> exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩

private theorem receive_test_carries {ports : List Port} {w : Port → Nat} {s : State Port}
    (well : SleepingCore s) (p : Port) (l : Nat) (f : Option Nat) :
    CarriesCore s (receiveTest ports w s p l f) := by
  refine (wake_carries (ports := ports) (w := w) well).trans ?_
  unfold receiveTest
  dsimp only
  split
  · exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
  · split
    · exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
    · split
      · exact (rejected_carries _ p).trans (probe_carries ports w _)
      · exact (rejected_carries _ p).trans ⟨fun h => h, rfl, rfl, Or.inl rfl⟩

private theorem report_carries (s : State Port) (p : Port) (w : Option Nat) :
    CarriesCore s (receiveReport s p w) := by
  unfold receiveReport
  split
  · have dec : CarriesCore s {s with reportsDue := s.reportsDue - 1} :=
      ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
    exact (dec.trans (best_carries _ p w)).trans (relay_carries _)
  · split
    · exact ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
    · split
      · exact follow_carries _
      · split
        · exact ⟨Phase.noConfusion, rfl, rfl, Or.inl rfl⟩
        · exact same_core s


omit [DecidableEq Port] in
private theorem probe_keeps_tag (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).core = s.core ∧ (probe ports w s).level = s.level ∧
      (probe ports w s).parent = s.parent := by
  unfold probe
  split
  · unfold relayReport
    split
    · split <;> exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

private theorem initiate_tag (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l f : Nat) (m : Mode) :
    (receiveInitiate ports w s p l f m).phase ≠ .asleep ∧
      (receiveInitiate ports w s p l f m).core = some f ∧
      (receiveInitiate ports w s p l f m).level = l ∧
      (receiveInitiate ports w s p l f m).parent = some p := by
  cases m with
  | settled => simp [receiveInitiate]
  | searching =>
    unfold receiveInitiate
    dsimp only
    rw [ite_eq_left rfl]
    refine ⟨?_, probe_keeps_tag ports w _⟩
    intro asleep
    have impossible := (probe_carries ports w _).asleep asleep
    cases impossible

theorem dispatch_initiate_stores_core (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l f : Nat) (m : Mode) :
    (dispatch ports w s p (.initiate l f m)).core = some f :=
  (initiate_tag ports w s p l f m).2.1

theorem dispatch_initiate_sets_level (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l f : Nat) (m : Mode) :
    (dispatch ports w s p (.initiate l f m)).level = l :=
  (initiate_tag ports w s p l f m).2.2.1

theorem dispatch_initiate_sets_parent (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l f : Nat) (m : Mode) :
    (dispatch ports w s p (.initiate l f m)).parent = some p :=
  (initiate_tag ports w s p l f m).2.2.2

private theorem dispatch_core_effect (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (m : Packet) (well : SleepingCore s) :
    CoreEffect s (dispatch ports w s p m) (fun l f => ∃ mode, m = .initiate l f mode ∧
      (dispatch ports w s p m).parent = some p) := by
  cases m with
  | connect k => exact .carry (connect_carries well p k)
  | initiate l f mode =>
    obtain ⟨awake, core, level, parent⟩ := initiate_tag ports w s p l f mode
    exact .install awake core level ⟨mode,rfl,parent⟩
  | test l f => exact .carry (receive_test_carries well p l f)
  | accept =>
    have clear : CarriesCore s {s with testing := none} := ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
    exact .carry ((clear.trans (best_carries _ p (some (w p)))).trans (relay_carries _))
  | reject => exact .carry ((rejected_carries s p).trans (probe_carries ports w _))
  | report v => exact .carry (report_carries s p v)
  | changeRoot => exact .carry (follow_carries s)

/-- Service either carries the stored core and level or takes the
replacement pair from the actual incoming Initiate. -/
theorem dispatch_core_cases (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (m : Packet) (well : SleepingCore s) :
    SleepingCore (dispatch ports w s p m) ∧
      ∀ f, (dispatch ports w s p m).core = some f →
        (s.core = some f ∧ (dispatch ports w s p m).level = s.level) ∨
          ∃ mode, m = .initiate (dispatch ports w s p m).level f mode := by
  have effect := dispatch_core_effect ports w s p m well
  exact ⟨effect.sleeping well, fun _ stored =>
    (effect.stored stored).imp id (fun ⟨mode,packet,_⟩ => ⟨mode,packet⟩)⟩

variable {G : Links Node Port}

private theorem local_core_effect {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (well : SleepingCore s) :
    CoreEffect s t (fun l f => ∃ p mode tail,
      a = .internal i () ∧ s.inbox = (p,.initiate l f mode) :: tail ∧ t.parent = some p) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_, rfl⟩ := step
    apply CoreEffect.carry
    unfold wakeInput
    split
    · exact same_core s
    · exact wake_carries well
  | stop | receive =>
    obtain ⟨_, rfl⟩ := step
    exact .carry ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
  | send =>
    obtain ⟨_, _, _, _, rfl⟩ := step
    exact .carry ⟨fun h => h, rfl, rfl, Or.inl rfl⟩
  | internal j x =>
    cases x
    obtain ⟨rfl, _, _, nonempty, _, rfl⟩ := step
    cases head : s.inbox with
    | nil => exact False.elim (nonempty head)
    | cons item tail =>
      obtain ⟨p,m⟩ := item
      simp only [handle, head]
      have effect := dispatch_core_effect (G.incident j) G.weight {s with inbox := tail} p m well
      cases effect with
      | carry keep => exact .carry ⟨keep.asleep,keep.coreEq,keep.parentEq,keep.level⟩
      | install awake core level incoming =>
        obtain ⟨mode, packet,parent⟩ := incoming
        exact .install awake core level ⟨p,mode,tail,True.intro,
          congrArg (fun payload => (p,payload) :: tail) packet,parent⟩

/-- A stored core/level pair either persists or is read from an Initiate
that is actually at the servicing process's inbox head. -/
theorem local_core_cases {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (well : SleepingCore s) :
    SleepingCore t ∧ ∀ f, t.core = some f →
      (s.core = some f ∧ t.level = s.level) ∨
      ∃ p mode tail, a = .internal i () ∧ s.inbox = (p,.initiate t.level f mode) :: tail := by
  have effect := local_core_effect step well
  exact ⟨effect.sleeping well, fun _ stored =>
    (effect.stored stored).imp id (fun ⟨p,mode,tail,service,head,_⟩ => ⟨p,mode,tail,service,head⟩)⟩

theorem local_sleep_persists_backwards {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (well : SleepingCore s) (asleep : t.phase = .asleep) :
    s.phase = .asleep := by
  cases local_core_effect step well with
  | carry kept => exact kept.asleep asleep
  | install awake => exact (awake asleep).elim

/-- Every genuine change to a local level is an actual Initiate installation,
with its carried level. Waking a level-zero singleton is not a level change. -/
theorem local_level_cases {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (well : SleepingCore s)
    (zero : s.core = none → s.level = 0) :
    t.level = s.level ∨ ∃ p f mode tail,
      a = .internal i () ∧ s.inbox = (p,.initiate t.level f mode) :: tail := by
  cases local_core_effect step well with
  | carry kept =>
    rcases kept.level with same | ⟨reset,empty⟩
    · exact Or.inl same
    · exact Or.inl (reset.trans (zero empty).symm)
  | install _ _ level incoming =>
    right
    rw [level]
    obtain ⟨p,mode,tail,service,head,_⟩ := incoming
    exact ⟨p,_,mode,tail,service,head⟩

/-- Outside an actual Initiate installation, a reachable local step carries
the core, level and parent together. -/
theorem local_noninstall_keeps_metadata {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (well : SleepingCore s)
    (zero : s.core = none → s.level = 0)
    (noInstall : ∀ p l f m tail, a = .internal i () → s.inbox ≠ (p,.initiate l f m) :: tail) :
    t.core = s.core ∧ t.level = s.level ∧ t.parent = s.parent := by
  cases local_core_effect step well with
  | carry kept =>
    exact ⟨kept.coreEq,kept.level.elim id (fun ⟨reset,empty⟩ => reset.trans (zero empty).symm),
      kept.parentEq⟩
  | install _ _ _ installed =>
    obtain ⟨p,m,tail,event,head,_⟩ := installed
    exact (noInstall p _ _ m tail event head).elim


theorem wake_stored_core {ports : List Port} {w : Port → Nat} {s : State Port}
    (well : SleepingCore s) {f : Nat} (stored : (wake ports w s).core = some f) :
    s.core = some f ∧ (wake ports w s).level = s.level :=
  (wake_carries well).stored stored

variable [DecidableEq Node]

theorem sleeping_core_invariant :
    (network G).IsInvariant (fun s => ∀ i, SleepingCore (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have initialized : s (.inl i) = initial := init (.inl i)
    rw [initialized]
    exact fun _ => rfl
  · intro s a t _ old step i
    have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]
      exact old i
    · exact (local_core_cases part (old i)).1

/-- A coreless process at a step's poststate was already coreless before that
step. Its level is carried forward or reset to zero by wake. -/
theorem network_coreless {s t : Config Node Port} {a : Action Node Port} {i : Node}
    (step : (network G).step s a t) (sleeping : SleepingCore (s (.inl i)))
    (empty : (t (.inl i)).core = none) :
    (s (.inl i)).core = none ∧ ((t (.inl i)).level = (s (.inl i)).level ∨
      (t (.inl i)).level = 0) := by
  have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part] at empty ⊢
    exact ⟨empty, Or.inl rfl⟩
  · exact (local_core_effect part sleeping).coreless empty

theorem coreless_level_invariant :
    (network G).IsInvariant (fun s => ∀ i, (s (.inl i)).core = none → (s (.inl i)).level = 0) := by
  apply Automaton.isInvariant_of_step
  · intro s init i _
    have initialized : s (.inl i) = initial := init (.inl i)
    rw [initialized]
    rfl
  · intro s a t reach ih step i empty
    obtain ⟨old, level⟩ := network_coreless step (sleeping_core_invariant s reach i) empty
    exact level.elim (fun same => same.trans (ih i old)) id

theorem wake_coreless_level {ports : List Port} {w : Port → Nat} {s : State Port}
    (well : SleepingCore s) (empty : s.core = none) (zero : s.level = 0) :
    (wake ports w s).core = none ∧ (wake ports w s).level = 0 := by
  have carried := wake_carries (ports := ports) (w := w) well
  exact ⟨carried.coreEq.trans empty, carried.level.elim (fun same => same.trans zero) And.left⟩

theorem core_present_persists {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {i : Node} {m n : Nat} (before : m ≤ n)
    (present : (r.stateAt m (.inl i)).core ≠ none) : (r.stateAt n (.inl i)).core ≠ none := by
  induction before with
  | refl => exact present
  | @step k _ ih =>
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt, event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      intro empty
      have atNext : (t (.inl i)).core = none := by simpa only [Path.stateAt,event] using empty
      exact ih (network_coreless (run.2 k a t event)
        (sleeping_core_invariant.stateAt run k i) atNext).1

/-- The current core, level and parent came together from an earlier
Initiate at the actual servicing inbox head. -/
theorem stored_core_parent_has_initiate {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i f}
    (named : (r.stateAt n (.inl i)).core = some f) :
    ∃ j < n, ∃ u p m tail, r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (p,.initiate (r.stateAt n (.inl i)).level f m) :: tail ∧
      (r.stateAt n (.inl i)).parent = some p := by
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,initialized,initial] at named
  | succ n ih =>
    have extend {t : State Port} (next : r.stateAt (n+1) (.inl i) = t)
        (core : t.core = (r.stateAt n (.inl i)).core)
        (level : t.level = (r.stateAt n (.inl i)).level)
        (parent : t.parent = (r.stateAt n (.inl i)).parent) :
        ∃ j < n+1, ∃ u p m tail, r.events.get? j = some (.internal i (),u) ∧
          (r.stateAt j (.inl i)).inbox =
            (p,.initiate (r.stateAt (n+1) (.inl i)).level f m) :: tail ∧
          (r.stateAt (n+1) (.inl i)).parent = some p := by
      have old : (r.stateAt n (.inl i)).core = some f := core.symm.trans (next ▸ named)
      obtain ⟨j,before,u,p,m,tail,event,inbox,installed⟩ := ih old
      exact ⟨j,before.trans (Nat.lt_succ_self n),u,p,m,tail,event,
        ((congrArg State.level next).trans level).symm ▸ inbox,
        (congrArg State.parent next).trans (parent.trans installed)⟩
    cases event : r.events.get? n with
    | none =>
      have next : r.stateAt (n+1) (.inl i) = r.stateAt n (.inl i) := by
        simp only [Path.stateAt,event]
      exact extend next rfl rfl rfl
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (n+1) (.inl i) = t (.inl i) := by
        simp only [Path.stateAt,event]
      have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
        (run.2 n a t event).2 (.inl i)
      unfold Participates at part
      split at part
      · exact extend (next.trans part) rfl rfl rfl
      · cases local_core_effect part (sleeping_core_invariant.stateAt run n i) with
        | carry kept =>
          exact extend next kept.coreEq (kept.stored (next ▸ named)).2 kept.parentEq
        | install _ core level incoming =>
          obtain ⟨p,m,tail,rfl,inbox,parent⟩ := incoming
          have sameCore := Option.some.inj (core.symm.trans (next ▸ named))
          have sameLevel := (congrArg State.level next).trans level
          refine ⟨n,Nat.lt_succ_self n,t,p,m,tail,event,?_,(congrArg State.parent next).trans parent⟩
          rw [sameLevel,← sameCore]
          exact inbox

/-- The core, level and parent are constant across a run interval with no
Initiate service at the observed endpoint. -/
theorem metadata_preserved_without_installation
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {i m n} (before : m ≤ n)
    (noInstall : ∀ k, m ≤ k → k < n → ∀ t p l f mode tail,
      r.events.get? k = some (.internal i (),t) →
      (r.stateAt k (.inl i)).inbox ≠ (p,.initiate l f mode) :: tail) :
    (r.stateAt n (.inl i)).core = (r.stateAt m (.inl i)).core ∧
      (r.stateAt n (.inl i)).level = (r.stateAt m (.inl i)).level ∧
      (r.stateAt n (.inl i)).parent = (r.stateAt m (.inl i)).parent := by
  induction before with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | @step k earlier ih =>
    obtain ⟨core,level,parent⟩ := ih
      (fun j start finish => noInstall j start (finish.trans (Nat.lt_succ_self k)))
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using ⟨core,level,parent⟩
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 k a t event).2 (.inl i)
      simp only [Path.stateAt,event]
      unfold Participates at part
      split at part
      · rw [part]
        exact ⟨core,level,parent⟩
      · obtain ⟨coreEq,levelEq,parentEq⟩ := local_noninstall_keeps_metadata part
          (sleeping_core_invariant.stateAt run k i) (coreless_level_invariant.stateAt run k i)
          (fun p l f mode tail h => noInstall k earlier (Nat.lt_succ_self k)
            t p l f mode tail (h ▸ event))
        exact ⟨coreEq.trans core,levelEq.trans level,parentEq.trans parent⟩

/-- A difference between two observed cores has an actual intervening
Initiate installation at that node. -/
theorem core_change_requires_installation
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {i m n} (before : m ≤ n)
    (changed : (r.stateAt n (.inl i)).core ≠ (r.stateAt m (.inl i)).core) :
    ∃ k, m ≤ k ∧ k < n ∧ ∃ t p l f mode tail,
      r.events.get? k = some (.internal i (),t) ∧
      (r.stateAt k (.inl i)).inbox = (p,.initiate l f mode) :: tail := by
  by_contra! none
  exact changed (metadata_preserved_without_installation run before none).1

/-- A newly observed named core enters at an actual Initiate service
carrying precisely that name. -/
theorem enter_core_has_initiate
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {i m n f} (before : m ≤ n) (old : (r.stateAt m (.inl i)).core ≠ some f)
    (named : (r.stateAt n (.inl i)).core = some f) :
    ∃ k, m ≤ k ∧ k < n ∧ ∃ u q l mode tail,
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate l f mode) :: tail ∧
      (r.stateAt k (.inl i)).core ≠ some f ∧ (u (.inl i)).core = some f ∧
      (u (.inl i)).level = l := by
  induction before with
  | refl => exact (old named).elim
  | @step k earlier ih =>
    by_cases previous : (r.stateAt k (.inl i)).core = some f
    · obtain ⟨j,start,finish,witness⟩ := ih previous
      exact ⟨j,start,finish.trans (Nat.lt_succ_self k),witness⟩
    · cases event : r.events.get? k with
      | none => exact (previous (by simpa only [Path.stateAt,event] using named)).elim
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
          (run.2 k a t event).2 (.inl i)
        have current : (t (.inl i)).core = some f := by
          simpa only [Path.stateAt,event] using named
        unfold Participates at part
        split at part
        · exact (previous (part ▸ current)).elim
        · obtain retained | ⟨q,mode,tail,rfl,head⟩ :=
            (local_core_cases part (sleeping_core_invariant.stateAt run k i)).2 f current
          · exact (previous retained.1).elim
          · exact ⟨k,earlier,Nat.lt_succ_self k,t,q,_,mode,tail,event,head,previous,current,rfl⟩



end DistributedAlgorithms.GHS.Protocol


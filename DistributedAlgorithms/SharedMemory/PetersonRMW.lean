import DistributedAlgorithms.SharedMemory.LockedRMW
import DistributedAlgorithms.MutualExclusion.PetersonNPTheorem

/-! Connect the lock interface of the protected read/modify/write implementation
to the verified n-process Peterson mutual exclusion algorithm. -/
namespace DistributedAlgorithms.SharedMemory.LockedRMW

open DistributedAlgorithms.SharedMemory.AtomicHistory

section Peterson

open IOA MutualExclusion
open SharedMemory.LocalReplay

variable {m : Nat} {U : Collection (PetersonNP.signature m)}
local notation "A" => PetersonNP.machine m

private def fromRegion : Region → MutexRegion
  | .remainder => .rem
  | .trying => .trying
  | .critical => .critical
  | .exit => .exiting

private theorem fromRegion_inj {r s : Region} (eq : fromRegion r = fromRegion s) : r = s := by
  cases r <;> cases s <;> simp_all [fromRegion]

private def mutexLabel (a : Label (PetersonNP.signature m)) : MutexAction (m + 2) :=
  match a with
  | ⟨i, .port .input .tryEntry⟩ => .tryEnter i
  | ⟨i, .port .output .grant⟩ => .crit i
  | ⟨i, .port .input .release⟩ => .exitCrit i
  | ⟨i, .port .output .done⟩ => .remExit i
  | _ => .internal

private theorem mutexLabel_release {a : Label (PetersonNP.signature m)} {p : Fin (m + 2)}
    (label : mutexLabel a = .exitCrit p) : a = ⟨p, .port .input .release⟩ := by
  obtain ⟨i, op⟩ := a
  cases op with
  | port d b =>
    cases d <;> cases b <;> simp_all [mutexLabel]
    subst i
    rfl
  | user | internal | access => cases label

/-- Retain the actual Peterson registers and per-port states. Internal
Peterson steps keep their effects on these states when their labels are hidden. -/
def petersonMutex (start : Config U) (initial : (closed A U).initial start) :
    MutexAutomaton (m + 2) where
  State := Config U
  init := start
  region s i := fromRegion (regionAt U s i)
  step s label t := Reachable A U s ∧
    ∃ a, mutexLabel a = label ∧ (closed A U).step s a t
  init_rem p := congrArg fromRegion (U.remainder (initial.2 p))
  try_region s t p step := by
    obtain ⟨reach, ⟨i, op⟩, label, move⟩ := step
    cases op with
    | port d b =>
      cases d <;> cases b <;> simp only [mutexLabel, MutexAction.tryEnter.injEq] at label
      all_goals try contradiction
      subst i
      have cyclic := PetersonNP.reachable_cyclic reach move
      exact ⟨congrArg fromRegion cyclic.1.1, congrArg fromRegion cyclic.1.2,
        fun q ne => congrArg fromRegion (cyclic.2 q ne)⟩
    | user | internal | access => cases label
  crit_region s t p step := by
    obtain ⟨reach, ⟨i, op⟩, label, move⟩ := step
    cases op with
    | port d b =>
      cases d <;> cases b <;> simp only [mutexLabel, MutexAction.crit.injEq] at label
      all_goals try contradiction
      subst i
      have cyclic := PetersonNP.reachable_cyclic reach move
      exact ⟨congrArg fromRegion cyclic.1.1, congrArg fromRegion cyclic.1.2,
        fun q ne => congrArg fromRegion (cyclic.2 q ne)⟩
    | user | internal | access => cases label
  exit_region s t p step := by
    obtain ⟨reach, a, label, move⟩ := step
    obtain rfl := mutexLabel_release label
    have cyclic := PetersonNP.reachable_cyclic reach move
    exact ⟨congrArg fromRegion cyclic.1.1, congrArg fromRegion cyclic.1.2,
      fun q ne => congrArg fromRegion (cyclic.2 q ne)⟩
  rem_region s t p step := by
    obtain ⟨reach, ⟨i, op⟩, label, move⟩ := step
    cases op with
    | port d b =>
      cases d <;> cases b <;> simp only [mutexLabel, MutexAction.remExit.injEq] at label
      all_goals try contradiction
      subst i
      have cyclic := PetersonNP.reachable_cyclic reach move
      exact ⟨congrArg fromRegion cyclic.1.1, congrArg fromRegion cyclic.1.2,
        fun q ne => congrArg fromRegion (cyclic.2 q ne)⟩
    | user | internal | access => cases label
  internal_region s t step q := by
    obtain ⟨reach, ⟨i, op⟩, label, move⟩ := step
    have cyclic := PetersonNP.reachable_cyclic reach move
    by_cases same : q = i
    · subst q
      cases op with
      | port d b => cases d <;> cases b <;> cases label
      | user | internal | access => exact congrArg fromRegion cyclic.1
    · exact congrArg fromRegion (cyclic.2 q same)

private theorem mutex_reachable_invariant {n : Nat} {M : MutexAutomaton n}
    (P : M.State → Prop) (start : P M.init)
    (preserved : ∀ {s a t}, M.step s a t → P s → P t)
    {s : M.State} (reach : M.Reachable s) : P s := by
  induction reach with
  | init => exact start
  | step _ move ih => exact preserved move ih

private theorem execution_snoc {S Act : Type} {B : Automaton S Act}
    {s t u : S} {as : List Act} {a : Act}
    (run : Execution B s as t) (step : B.step t a u) :
    Execution B s (as ++ [a]) u := by
  induction run with
  | nil => exact .cons step (.nil _)
  | cons first _ ih => exact .cons first (ih step)

private theorem concrete_reachable {start : Config U} {initial : (closed A U).initial start}
    {s : Config U} (reach : (petersonMutex start initial).Reachable s) : Reachable A U s := by
  apply mutex_reachable_invariant (M := petersonMutex start initial) (Reachable A U) _ _ reach
  · exact ⟨start, [], initial, .nil _⟩
  · intro _ _ _ move _
    obtain ⟨prior, label, _, transition⟩ := move
    obtain ⟨z, as, init, run⟩ := prior
    exact ⟨z, as ++ [label], init, execution_snoc run transition⟩

/-- The concrete mutex satisfies the safety obligation through Peterson's
proved mutual exclusion theorem. -/
theorem peterson_mutual_exclusion (start : Config U) (initial : (closed A U).initial start) :
    (petersonMutex start initial).MutualExclusion := by
  intro s reached p q pOwn qOwn
  exact (PetersonNP.solves m).mutex U s (concrete_reachable reached) p q
    (fromRegion_inj pOwn) (fromRegion_inj qOwn)

/-- Exact timing correspondence with the fair Peterson path. Stuttering
can repeat a path boundary but cannot skip a retained mutex transition. -/
structure PetersonProjection {start : Config U} {initial : (closed A U).initial start}
    (e : (petersonMutex start initial).StutterExec)
    (r : Path (Config U) (Label (PetersonNP.signature m))) where
  clock : Nat → Nat
  monotone : ∀ {i j}, i ≤ j → clock i ≤ clock j
  coversBoundaries : ∀ k, ∃ t, clock t = k
  states : ∀ t, e.state t = r.stateAt (clock t)
  advances : ∀ {t a}, e.act t = some a → clock (t + 1) = clock t + 1
  forward : ∀ {t a}, e.act t = some a →
    ∃ b s, r.events.get? (clock t) = some (b, s) ∧ mutexLabel b = a
  backward : ∀ {k b s}, r.events.get? k = some (b, s) →
    ∃ t, clock t = k ∧ e.act t = some (mutexLabel b)

private theorem PetersonProjection.event_after
    {start : Config U} {initial : (closed A U).initial start}
    {e : (petersonMutex start initial).StutterExec}
    {r : Path (Config U) (Label (PetersonNP.signature m))}
    (projection : PetersonProjection e r) {t k : Nat}
    (later : projection.clock t ≤ k) {b s}
    (event : r.events.get? k = some (b, s)) :
    ∃ l ≥ t, e.act l = some (mutexLabel b) := by
  obtain ⟨l, atK, action⟩ := projection.backward event
  refine ⟨l, ?_, action⟩
  by_cases before : l < t
  · have clockStep := projection.advances action
    have ordered : projection.clock (l + 1) ≤ projection.clock t :=
      projection.monotone (Nat.succ_le_of_lt before)
    omega
  · omega

private theorem PetersonProjection.holders_return
    {start : Config U} {initial : (closed A U).initial start}
    {e : (petersonMutex start initial).StutterExec}
    {r : Path (Config U) (Label (PetersonNP.signature m))}
    (projection : PetersonProjection e r)
    (allReturn : (petersonMutex start initial).NoStopInCritical e) :
    HoldersReturn r := by
  intro k p owns
  obtain ⟨t, atK⟩ := projection.coversBoundaries k
  have critical : (petersonMutex start initial).region (e.state t) p = .critical := by
    change fromRegion (regionAt U (e.state t) p) = .critical
    change regionAt U (r.stateAt k) p = .critical at owns
    rw [projection.states, atK, owns]
    rfl
  obtain ⟨l, after, release⟩ := allReturn p t critical
  obtain ⟨b, s, event, label⟩ := projection.forward release
  have later := projection.monotone after
  rw [atK] at later
  rw [mutexLabel_release label] at event
  exact ⟨projection.clock l, later, s, event⟩

/-- The fair projection supplies Peterson's concrete individual grant and
exit guarantees. Fairness is stated on the actual lock path, with its task
partition, and transferred through the exact transition correspondence. -/
def petersonContract (start : Config U) (initial : (closed A U).initial start) :
    MutexContract (petersonMutex start initial) where
  mutualExclusion := peterson_mutual_exclusion start initial
  fair e := ∃ (r : Path (Config U) (Label (PetersonNP.signature m)))
    (P : TaskPartition (closed A U)), ProcessTasks P ∧ r.IsFairExecution P ∧
      Nonempty (PetersonProjection e r)
  lockoutFree e fair returns := by
    obtain ⟨r, P, classes, run, ⟨projection⟩⟩ := fair
    have lockout := (PetersonNP.theorem_10_17 m).2 U P classes r run
    constructor
    · intro p t trying
      have ready : At r (projection.clock t) p = .trying := by
        apply fromRegion_inj
        change fromRegion (regionAt U (e.state t) p) = .trying at trying
        rwa [projection.states] at trying
      obtain ⟨k, later, s, event⟩ := lockout.1 (projection.holders_return returns) _ p ready
      exact projection.event_after later event
    · intro p t exiting
      have ready : At r (projection.clock t) p = .exit := by
        apply fromRegion_inj
        change fromRegion (regionAt U (e.state t) p) = .exiting at exiting
        rwa [projection.states] at exiting
      obtain ⟨k, later, s, event⟩ := lockout.2 _ p ready
      exact projection.event_after later event

/-- The Peterson instantiation supplies the lock contract of the read/write
construction. Each failure-free fair caller receives its own response. -/
theorem peterson_failure_free_reply
    {start : Config U} {initial : (closed A U).initial start}
    {V Input Output : Type} {apply : V → Input → Output × V} {v0 : V}
    (e : RMWInfExec (petersonMutex start initial) apply v0)
    (mutexFair : (petersonContract start initial).fair e.toMutex)
    (fair : ∀ p, PortFairness e p)
    {t : Nat} {p : Fin (m + 2)} {key : Key} {input : Input}
    (invocation : e.action t = .invoke p key input) :
    ∃ k > t, ∃ out, e.action k = .reply p key out :=
  failure_free_reply e (petersonContract start initial) mutexFair fair invocation

end Peterson

end DistributedAlgorithms.SharedMemory.LockedRMW

import DistributedAlgorithms.IOA.TracePropertyComposition

/-! Lynch, *Distributed Algorithms*, Example 9.1.1, pp. 240–241,
and Exercise 9.1(a). All processes share one atomic first-write register. -/
namespace DistributedAlgorithms.SharedMemory.AtomicFirstAgreement

open IOA

inductive Phase where
  | idle | access | decide | done
  deriving DecidableEq

structure Local (V : Type) where
  phase : Phase
  input : Option V
  output : Option V

structure State (n : Nat) (V : Type) where
  x : Option V
  proc : Fin n → Local V

inductive Action (n : Nat) (V : Type) where
  | init (i : Fin n) (v : V)
  | access (i : Fin n)
  | decide (i : Fin n) (v : V)
  | dummy (i : Fin n) -- private to the users of Example 9.2.1
  deriving DecidableEq

variable {n : Nat} {V : Type}

def start : State n V := ⟨none, fun _ => ⟨.idle, none, none⟩⟩

def nextPhase : Phase → Phase
  | .idle => .access
  | p => p

def receive (s : State n V) (i : Fin n) (v : V) : State n V :=
  { s with proc := Function.update s.proc i { s.proc i with phase := nextPhase (s.proc i).phase, input := some v } }

def access (s : State n V) (i : Fin n) : State n V :=
  let x := s.x <|> (s.proc i).input
  ⟨x, Function.update s.proc i { s.proc i with phase := .decide, output := x }⟩

def finish (s : State n V) (i : Fin n) : State n V :=
  { s with proc := Function.update s.proc i { s.proc i with phase := .done } }

inductive Step : State n V → Action n V → State n V → Prop where
  | init (s i v) : Step s (.init i v) (receive s i v)
  | access (s i) (ready : (s.proc i).phase = .access) : Step s (.access i) (access s i)
  | decide (s i v) (ready : (s.proc i).phase = .decide) (out : (s.proc i).output = some v) :
      Step s (.decide i v) (finish s i)

def system : Automaton (State n V) (Action n V) where
  initial s := s = start
  role
    | .init .. => .input
    | .access .. => .internal
    | .decide .. => .output
    | .dummy .. => .absent
  step := Step
  initialized := ⟨_, rfl⟩
  step_labeled := by intro s a t st; cases st <;> intro e <;> cases e
  input_enabled := by
    intro s a h
    cases a with
    | init i v => exact ⟨_, .init s i v⟩
    | _ => cases h

def owner : Action n V → Option (Fin n)
  | .init .. | .dummy .. => none
  | .access i | .decide i _ => some i

def tasks : TaskPartition (system (n := n) (V := V)) where
  Task := Fin n
  member i a := owner a = some i
  nonempty i := ⟨.access i, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, system, owner]
  disjoint h g := Option.some.inj (h.symm.trans g)

abbrev Run (n : Nat) (V : Type) := Path (State n V) (Action n V)

def Event (r : Run n V) (k : Nat) (a : Action n V) : Prop :=
  ∃ t, r.events.get? k = some (a, t)

def Before (r : Run n V) (k : Nat) (a : Action n V) : Prop :=
  ∃ j < k, Event r j a

private theorem past_mono {r : Run n V} {k m a} (le : k ≤ m) :
    Before r k a → Before r m a := fun ⟨j, hj, e⟩ => ⟨j, Nat.lt_of_lt_of_le hj le, e⟩

/-- Prefix evidence for one process. Every active process has received the value
in its current input slot. Decision-ready and finished processes also know x. -/
private inductive LocalHistory (past : Action n V → Prop) (i : Fin n) (x : Option V) :
    Local V → Prop where
  | idle : LocalHistory past i x ⟨.idle, none, none⟩
  | access {v} : past (.init i v) → LocalHistory past i x ⟨.access, some v, none⟩
  | decide {v d} : past (.init i v) → x = some d →
      LocalHistory past i x ⟨.decide, some v, some d⟩
  | done {v d} : past (.init i v) → x = some d → past (.decide i d) →
      LocalHistory past i x ⟨.done, some v, some d⟩

private structure History (past : Action n V → Prop) (s : State n V) : Prop where
  origin : ∀ v, s.x = some v → ∃ i, past (.init i v)
  locals : ∀ i, LocalHistory past i s.x (s.proc i)

private theorem Step.stable {s t : State n V} {a} (st : Step s a t) {v}
    (known : s.x = some v) : t.x = some v := by
  cases st with
  | access i _ =>
    change (s.x <|> (s.proc i).input) = some v
    rw [known]
    rfl
  | init | decide => exact known

private theorem LocalHistory.weaken {p q : Action n V → Prop} {i x y l}
    (h : LocalHistory p i x l) (more : ∀ a, p a → q a)
    (same : ∀ d, x = some d → y = some d) : LocalHistory q i y l := by
  cases h with
  | idle => exact .idle
  | access hv => exact .access (more _ hv)
  | decide hv hx => exact .decide (more _ hv) (same _ hx)
  | done hv hx hd => exact .done (more _ hv) (same _ hx) (more _ hd)

private theorem step_history {s t : State n V} {a} {p q : Action n V → Prop}
    (st : Step s a t) (h : History p s) (more : ∀ b, p b → q b) (now : q a) :
    History q t := by
  have carry i := (h.locals i).weaken more (fun _ => st.stable)
  cases st with
  | init i v =>
    refine ⟨fun d hx => (h.origin d hx).imp (fun _ => more _), ?_⟩
    intro j
    by_cases eq : j = i
    · subst j
      simp only [receive, Function.update_self]
      have loc := h.locals i
      generalize hl : s.proc i = l at loc ⊢
      cases loc with
      | idle | access => exact .access now
      | decide _ hx => exact .decide now hx
      | done _ hx hd => exact .done now hx (more _ hd)
    · simpa [receive, Function.update_of_ne eq] using carry j
  | access i ready =>
    generalize hl : s.proc i = l at ready
    have loc := h.locals i
    rw [hl] at loc
    cases loc with
    | access hv =>
      rename_i v
      obtain ⟨d, hx, orig⟩ : ∃ d, (access s i).x = some d ∧ ∃ j, q (.init j d) := by
        cases old : s.x with
        | none => exact ⟨v, by simp [access, old, hl], i, more _ hv⟩
        | some d => exact ⟨d, by simp [access, old], (h.origin d old).imp (fun _ => more _)⟩
      refine ⟨fun w hw => (Option.some.inj (hx.symm.trans hw)) ▸ orig, ?_⟩
      intro j
      by_cases eq : j = i
      · subst j
        simp only [access, Function.update_self]
        change LocalHistory q i _ ⟨.decide, (s.proc i).input, (access s i).x⟩
        rw [hl, hx]
        exact .decide (more _ hv) (by simpa [access, hl] using hx)
      · simpa [access, Function.update_of_ne eq] using carry j
    | idle | decide | done => cases ready
  | decide i v ready out =>
    refine ⟨fun d hx => (h.origin d hx).imp (fun _ => more _), ?_⟩
    intro j
    by_cases eq : j = i
    · subst j
      simp only [finish, Function.update_self]
      generalize hl : s.proc i = l at ready out ⊢
      have loc := h.locals i
      rw [hl] at loc
      cases loc with
      | decide hv hx => cases out; exact .done (more _ hv) hx now
      | idle | access | done => cases ready
    · simpa [finish, Function.update_of_ne eq] using carry j

variable {r : Run n V}

private theorem history (run : r.IsExecution system) (k : Nat) :
    History (Before r k) (r.stateAt k) := by
  induction k with
  | zero =>
    change History _ r.start
    rw [show r.start = start from run.1]
    exact ⟨(fun _ e => by cases e), fun _ => .idle⟩
  | succ k ih =>
    cases he : r.events.get? k with
    | none =>
      simp only [Path.stateAt, he]
      exact ⟨fun d hx => (ih.origin d hx).imp (fun _ => past_mono (Nat.le_succ k)),
        fun i => (ih.locals i).weaken (fun _ => past_mono (Nat.le_succ k)) (fun _ => id)⟩
    | some e =>
      obtain ⟨a,t⟩ := e
      simp only [Path.stateAt, he]
      exact step_history (run.2 k a t he) ih (fun _ => past_mono (Nat.le_succ k))
        ⟨k, Nat.lt_succ_self _, t, he⟩

private theorem propagate {P : State n V → Prop} (run : r.Legal system)
    (keep : ∀ {s a t}, Step s a t → P s → P t) {k m : Nat} (le : k ≤ m)
    (initial : P (r.stateAt k)) : P (r.stateAt m) := by
  induction le with
  | refl => exact initial
  | step _ ih =>
    rename_i j _
    cases he : r.events.get? j with
    | none => simpa only [Path.stateAt, he] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      simpa only [Path.stateAt, he] using keep (run j a t he) ih

theorem register_stable (run : r.Legal system) {k m v} (le : k ≤ m)
    (known : (r.stateAt k).x = some v) : (r.stateAt m).x = some v :=
  propagate (P := fun s => s.x = some v) run (fun st => st.stable) le known

private theorem decision_facts (run : r.IsExecution system) {k i v}
    (e : Event r k (.decide i v)) :
    (r.stateAt k).x = some v ∧ (∃ u, Before r k (.init i u)) ∧
      ((r.stateAt k).proc i).phase = .decide ∧ ((r.stateAt (k+1)).proc i).phase = .done := by
  obtain ⟨t, he⟩ := e
  have st : Step _ _ _ := run.2 k _ t he
  cases st with
  | decide _ _ ready out =>
    have donePhase : ((r.stateAt (k+1)).proc i).phase = .done := by simp [Path.stateAt, he, finish]
    have loc := (history run k).locals i
    generalize hl : (r.stateAt k).proc i = l at loc ready out ⊢
    cases loc with
    | decide hv hx => exact ⟨hx.trans out, ⟨_, hv⟩, rfl, donePhase⟩
    | idle | access | done => cases ready

theorem agreement (run : r.IsExecution system) {k m i j u v}
    (left : Event r k (.decide i u)) (right : Event r m (.decide j v)) : u = v := by
  have hu := register_stable run.2 (Nat.le_max_left k m) (decision_facts run left).1
  have hv := register_stable run.2 (Nat.le_max_right k m) (decision_facts run right).1
  exact Option.some.inj (hu.symm.trans hv)

theorem validity (run : r.IsExecution system) {k i v} (e : Event r k (.decide i v)) :
    ∃ j, Before r k (.init j v) := (history run k).origin v (decision_facts run e).1

theorem own_input (run : r.IsExecution system) {k i v} (e : Event r k (.decide i v)) :
    ∃ u, Before r k (.init i u) := (decision_facts run e).2.1

/-- The phase number increases strictly on every occurrence of the process task. -/
def level : Phase → Nat
  | .idle => 0
  | .access => 1
  | .decide => 2
  | .done => 3

private theorem step_level {s t : State n V} {a} (st : Step s a t) (i : Fin n) :
    level (s.proc i).phase ≤ level (t.proc i).phase ∧
    (owner a = some i → level (s.proc i).phase < level (t.proc i).phase) := by
  cases st with
  | init j v =>
    by_cases eq : i = j
    · subst j
      cases hp : (s.proc i).phase <;> simp [receive, hp, nextPhase, level, owner]
    · simp [receive, Function.update_of_ne eq, owner]
  | access j ready =>
    by_cases eq : i = j
    · subst j; simp [access, ready, level]
    · simp [access, Function.update_of_ne eq, owner, Ne.symm eq]
  | decide j v ready _ =>
    by_cases eq : i = j
    · subst j; simp [finish, ready, level]
    · simp [finish, Function.update_of_ne eq, owner, Ne.symm eq]

private theorem level_mono (run : r.Legal system) (i : Fin n) {k m : Nat} (le : k ≤ m) :
    level ((r.stateAt k).proc i).phase ≤ level ((r.stateAt m).proc i).phase :=
  propagate (P := fun s => level ((r.stateAt k).proc i).phase ≤ level (s.proc i).phase)
    run (fun st old => Nat.le_trans old (step_level st i).1) le (Nat.le_refl _)

theorem decision_unique (run : r.IsExecution system) {k m i u v}
    (left : Event r k (.decide i u)) (right : Event r m (.decide i v)) : k = m := by
  have impossible {a b w z} (earlier : Event r a (.decide i w))
      (later : Event r b (.decide i z)) (lt : a < b) : False := by
    have bound := level_mono run.2 i lt
    rw [(decision_facts run earlier).2.2.2, (decision_facts run later).2.2.1] at bound
    exact (by decide : ¬ 3 ≤ 2) bound
  exact Nat.le_antisymm (Nat.le_of_not_gt (impossible right left)) (Nat.le_of_not_gt (impossible left right))

private theorem enabled_pending (run : r.IsExecution system) {k i}
    (positive : 0 < level ((r.stateAt k).proc i).phase)
    (pending : level ((r.stateAt k).proc i).phase < 3) : tasks.Enabled i (r.stateAt k) := by
  have loc := (history run k).locals i
  generalize hl : (r.stateAt k).proc i = l at loc positive pending
  cases loc with
  | idle => exact False.elim ((Nat.lt_irrefl 0) positive)
  | done => exact False.elim ((Nat.lt_irrefl 3) pending)
  | access =>
    exact ⟨.access i, _, rfl, Step.access _ _ (by rw [hl])⟩
  | decide =>
    exact ⟨.decide i _, _, rfl, Step.decide _ _ _ (by rw [hl]) (by rw [hl])⟩

/-- Choose a boundary attaining the greatest phase reached after k. A pending
task there would stay enabled forever, but acting would exceed the maximum. -/
theorem fair_reaches_done (fair : r.IsFairExecution tasks) {k i}
    (active : 0 < level ((r.stateAt k).proc i).phase) :
    ∃ m ≥ k, ((r.stateAt m).proc i).phase = .done := by
  classical
  let reached (b : Nat) := ∃ m ≥ k, level ((r.stateAt m).proc i).phase = b
  have bound (m : Nat) : level ((r.stateAt m).proc i).phase ≤ 3 := by
    cases ((r.stateAt m).proc i).phase <;> decide
  have initial : reached (level ((r.stateAt k).proc i).phase) := ⟨k, le_rfl, rfl⟩
  obtain ⟨m, km, hm⟩ := Nat.findGreatest_spec (P := reached) (bound k) initial
  have steady (j) (mj : m ≤ j) :
      level ((r.stateAt j).proc i).phase = level ((r.stateAt m).proc i).phase := by
    apply Nat.le_antisymm _ (level_mono fair.1.2 i mj)
    rw [hm]
    exact Nat.le_findGreatest (P := reached) (bound j) ⟨j, km.trans mj, rfl⟩
  refine ⟨m, km, ?_⟩
  by_contra unfinished
  have pos := Nat.lt_of_lt_of_le active (level_mono fair.1.2 i km)
  have pending : level ((r.stateAt m).proc i).phase < 3 := by
    cases h : ((r.stateAt m).proc i).phase <;> first | exact (unfinished h).elim | decide
  rcases fair.2 i with acts | disabled
  · obtain ⟨j, mj, a, t, he, member⟩ := acts m
    have strict := (step_level (fair.1.2 j a t he) i).2 member
    have post : r.stateAt (j+1) = t := by simp [Path.stateAt, he]
    rw [← post, steady j mj, steady (j+1) (Nat.le_succ_of_le mj)] at strict
    exact (Nat.lt_irrefl _ strict)
  · obtain ⟨j, mj, off⟩ := disabled m
    exact off (enabled_pending fair.1 (by rwa [steady j mj]) (by rwa [steady j mj]))

theorem input_has_decision (fair : r.IsFairExecution tasks) {k i v}
    (e : Event r k (.init i v)) : ∃ m d, Event r m (.decide i d) := by
  obtain ⟨t, he⟩ := e
  have st : Step _ _ _ := fair.1.2 k _ t he
  cases st
  have active : 0 < level ((r.stateAt (k+1)).proc i).phase := by
    simp only [Path.stateAt, he, receive, Function.update_self]
    cases ((r.stateAt k).proc i).phase <;> decide
  obtain ⟨m, _, hm⟩ := fair_reaches_done fair active
  have loc := (history fair.1 m).locals i
  generalize hl : (r.stateAt m).proc i = l at loc hm
  cases loc with
  | done _ _ hd => obtain ⟨j, _, he⟩ := hd; exact ⟨j, _, he⟩
  | idle | access | decide => cases hm

theorem first_input_progress (fair : r.IsFairExecution tasks) {k i v}
    (input : Event r k (.init i v)) (first : ∀ u, ¬ Before r k (.init i u)) :
    ∃ m > k, ∃ d, Event r m (.decide i d) := by
  obtain ⟨m, d, hd⟩ := input_has_decision fair input
  obtain ⟨u, j, jm, hj⟩ := own_input fair.1 hd
  exact ⟨m, Nat.lt_of_le_of_lt (Nat.le_of_not_gt fun lt => first u ⟨j, lt, hj⟩) jm, d, hd⟩

def visibleLetter (e : Action n V × State n V) : Option (Action n V) :=
  Option.guard (external system) e.1

def visibleCount (r : Run n V) := r.events.count visibleLetter

/-- The position of a visible event counts exactly the preceding visible events. -/
theorem observable_iff {a : Action n V} (visible : external system a = true) (k : Nat) :
    (r.observable system).get? k = some a ↔ ∃ j, visibleCount r j = k ∧ Event r j a := by
  have word : r.observable system = r.events.filterMap visibleLetter := by
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    rfl
  rw [word, Word.filterMap_get?_iff]
  constructor
  · rintro ⟨j, rank, hit⟩
    obtain ⟨⟨b,t⟩, he, keep⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl, _⟩ := Option.guard_eq_some_iff.mp keep
    exact ⟨j, rank, t, he⟩
  · rintro ⟨j, rank, t, he⟩
    exact ⟨j, rank, by simp [he, visibleLetter, Option.guard, visible]⟩

private theorem visible_order {a : Action n V} (visible : external system a = true)
    {j k} (hit : Event r j a) (lt : j < k) : visibleCount r j < visibleCount r k := by
  obtain ⟨t, he⟩ := hit
  have le : visibleCount r (j+1) ≤ visibleCount r k := Word.rank_mono _ lt
  change visibleCount r j + 1 ≤ visibleCount r k
  simpa [visibleCount, Word.count_succ, he, visibleLetter, Option.guard, visible] using le

/-- These properties of visible positions already hold on unfair executions. -/
structure TraceSafety (w : Word (Action n V)) : Prop where
  agreement : ∀ {k m i j u v}, w.get? k = some (.decide i u) → w.get? m = some (.decide j v) → u = v
  validity : ∀ {k i v}, w.get? k = some (.decide i v) → ∃ m < k, ∃ j, w.get? m = some (.init j v)
  unique : ∀ {k m i u v}, w.get? k = some (.decide i u) → w.get? m = some (.decide i v) → k = m
  own_input : ∀ {k i v}, w.get? k = some (.decide i v) → ∃ m < k, ∃ u, w.get? m = some (.init i u)

private theorem observable_before {a : Action n V} (vis : external system a = true) {k}
    (h : Before r k a) : ∃ m < visibleCount r k, (r.observable system).get? m = some a := by
  obtain ⟨j, lt, he⟩ := h
  exact ⟨_, visible_order vis he lt, (observable_iff vis _).2 ⟨j, rfl, he⟩⟩

theorem trace_safety {w : Word (Action n V)} (tr : IsTrace system w) : TraceSafety w := by
  obtain ⟨r, run, rfl⟩ := tr
  constructor
  · intro k m i j u v left right
    obtain ⟨_, _, e⟩ := (observable_iff rfl _).1 left
    obtain ⟨_, _, f⟩ := (observable_iff rfl _).1 right
    exact agreement run e f
  · intro k i v hit
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 hit
    obtain ⟨p, h⟩ := validity run e
    obtain ⟨m, lt, input⟩ := observable_before rfl h
    exact ⟨m, lt, p, input⟩
  · intro k m i u v left right
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 left
    obtain ⟨l, rfl, f⟩ := (observable_iff rfl _).1 right
    exact congrArg (visibleCount r) (decision_unique run e f)
  · intro k i v hit
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 hit
    obtain ⟨u, h⟩ := own_input run e
    obtain ⟨m, lt, input⟩ := observable_before rfl h
    exact ⟨m, lt, u, input⟩

def InputAt (w : Word (Action n V)) (i : Fin n) (k : Nat) := ∃ v, w.get? k = some (.init i v)
def DecisionAt (w : Word (Action n V)) (i : Fin n) (k : Nat) := ∃ v, w.get? k = some (.decide i v)

/-- Fair progress on the external word, even when later inputs overwrite the slot. -/
theorem trace_first_input {w : Word (Action n V)} (tr : IsFairTrace tasks w) {i k}
    (input : InputAt w i k) (first : ∀ j < k, ¬ InputAt w i j) :
    ∃ m > k, DecisionAt w i m := by
  obtain ⟨r, fair, rfl⟩ := tr
  obtain ⟨v, hit⟩ := input
  obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 hit
  have firstEvent u (h : Before r j (.init i u)) : False := by
    obtain ⟨m, lt, earlier⟩ := observable_before rfl h
    exact first m lt ⟨u, earlier⟩
  obtain ⟨l, lt, d, dec⟩ := first_input_progress fair e firstEvent
  exact ⟨_, visible_order rfl e lt, d, (observable_iff rfl _).2 ⟨l, rfl, dec⟩⟩

/-- The four clauses quantify only over positions and values of the external word. -/
structure Clauses (w : Word (Action n V)) : Prop where
  one : ∀ i, (∃! k, InputAt w i k) → ∃! m, DecisionAt w i m
  none : ∀ i, (¬ ∃ k, InputAt w i k) → ¬ ∃ m, DecisionAt w i m
  agree : ∀ {k m i j u v}, w.get? k = some (.decide i u) → w.get? m = some (.decide j v) → u = v
  valid : ∀ {k i v}, w.get? k = some (.decide i v) → ∃ m < k, ∃ j, w.get? m = some (.init j v)

theorem fair_trace_clauses {w : Word (Action n V)} (tr : IsFairTrace tasks w) : Clauses w := by
  obtain ⟨r, fair, obs⟩ := tr
  have safe := trace_safety ⟨r, fair.1, obs⟩
  refine ⟨?_, ?_, safe.agreement, safe.validity⟩
  · rintro i ⟨k, input, only⟩
    obtain ⟨m, _, dec⟩ := trace_first_input ⟨r, fair, obs⟩ input
      (fun j lt earlier => (Nat.ne_of_lt lt) (only j earlier))
    refine ⟨m, dec, ?_⟩
    rintro j ⟨u, hu⟩
    obtain ⟨v, hv⟩ := dec
    exact safe.unique hu hv
  · rintro i empty ⟨m, v, hv⟩
    obtain ⟨k, _, u, hu⟩ := safe.own_input hv
    exact empty ⟨k, u, hu⟩

def interface : ExternalSignature (Action n V) where
  role
    | .init .. => .input
    | .access .. | .dummy .. => .absent
    | .decide .. => .output
  noInternal a := by cases a <;> intro h <;> cases h

def specification : TraceProperty (Action n V) where
  sig := interface
  accepts w := w.Over interface.external ∧ Clauses w
  accepts_over := And.left

/-- Exercise 9.1(a). The fair trace language is included in the specification. -/
theorem fair_satisfies : (specification (n := n) (V := V)).FairSatisfies tasks := by
  have matched : (interface (n := n) (V := V)).Matches system := by
    constructor <;> intro a <;> cases a <;> simp [interface, system]
  refine ⟨matched, fun w tr => ⟨?_, fair_trace_clauses tr⟩⟩
  obtain ⟨r, _, rfl⟩ := tr
  rw [matched.external_eq]
  exact r.actions.over_filter (external system)

/-- Transfer along inclusion of actual fair external words. The implementing
automaton may use different states, hidden steps, and task classes. -/
theorem fair_trace_transfer {S : Type} {B : Automaton S (Action n V)} (P : TaskPartition B)
    (matchesSig : interface.Matches B)
    (included : ∀ w, IsFairTrace P w → IsFairTrace tasks w) : specification.FairSatisfies P :=
  ⟨matchesSig, fun w tr => fair_satisfies.2 w (included w tr)⟩

/-- The input used by a ready process on an initialized execution was proposed
to that process earlier. This includes proposals that replaced an earlier input. -/
theorem ready_input (run : r.IsExecution system) {k i}
    (ready : ((r.stateAt k).proc i).phase = .access) :
    ∃ v, ((r.stateAt k).proc i).input = some v ∧ Before r k (.init i v) := by
  have loc := (history run k).locals i
  generalize hl : (r.stateAt k).proc i = l at loc ready ⊢
  cases loc with
  | access hv => exact ⟨_, rfl, hv⟩
  | idle | decide | done => cases ready

end DistributedAlgorithms.SharedMemory.AtomicFirstAgreement

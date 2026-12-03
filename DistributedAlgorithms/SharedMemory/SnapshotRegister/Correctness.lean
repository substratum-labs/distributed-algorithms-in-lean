import DistributedAlgorithms.SharedMemory.SnapshotRegister.Safety

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence

def WritePhase.instructions : WritePhase Val → Nat
  | .idle => 0
  | .survey _ => 3
  | .buffered _ => 2
  | .ready => 1

def ReadPhase.instructions : ReadPhase Val → Nat
  | .idle => 0
  | .survey => 2
  | .ready _ => 1

def State.instructions (s : State Meta writers readers Val) : Port writers readers → Nat
  | .inl p => (s.writer p).instructions
  | .inr p => (s.reader p).instructions

theorem Step.other_local {rules : Rules writers Meta} {s t : State Meta writers readers Val} {p q a}
    (step : Step rules p s a t) (other : q ≠ p) :
    t.instructions q = s.instructions q ∧ t.serial q = s.serial q := by
  cases q <;> cases step <;> subst_vars <;> simp_all [State.instructions, Function.update_of_ne]

theorem Step.pending_step {rules : Rules writers Meta} {s t : State Meta writers readers Val} {p a}
    (step : Step rules p s a t) (active : 0 < s.instructions p) :
    t.instructions p + 1 = s.instructions p ∧
      ((∃ out, a = .external (.respond (s.key p) out)) ∨
        (0 < t.instructions p ∧ t.serial p = s.serial p)) := by
  cases step <;> subst_vars <;>
    simp_all [State.instructions, WritePhase.instructions, ReadPhase.instructions]

theorem Step.invoke_credit {rules : Rules writers Meta} {s t : State Meta writers readers Val} {p k input}
    (step : Step rules p s (.external (.invoke k input)) t) :
    s.instructions p = 0 ∧ 0 < t.instructions p ∧ t.key p = k ∧ k = s.key p := by
  cases step <;> subst_vars <;>
    simp_all [State.instructions, WritePhase.instructions, ReadPhase.instructions, State.key]

theorem Step.internal_credit {rules : Rules writers Meta} {s t : State Meta writers readers Val} {p a}
    (step : Step rules p s a t) (hidden : a.event = none) :
    0 < t.instructions p ∧ t.serial p = s.serial p ∧ t.instructions p + 1 = s.instructions p := by
  cases step <;> subst_vars <;>
    simp_all [Action.event, State.instructions, WritePhase.instructions, ReadPhase.instructions]

theorem Run.append {rules : Rules writers Meta} {s mid t : State Meta writers readers Val} {left right}
    (first : Run rules s left mid) (second : Run rules mid right t) : Run rules s (left ++ right) t := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

structure InfiniteRun {writers readers : Nat} {Meta Val : Type} (rules : Rules writers Meta) where
  state : Nat → State Meta writers readers Val
  label : Nat → Label writers readers Val
  step : ∀ i, Step rules (label i).1 (state i) (label i).2 (state (i + 1))

variable {rules : Rules writers Meta}

private theorem key_eq_of_serial {s t : State Meta writers readers Val} {p : Port writers readers}
    (same : t.serial p = s.serial p) : t.key p = s.key p := by
  unfold State.key
  rw [same]

/-- A continuously pending caller receives steps from every sufficiently
late point in the execution. Other ports have no fairness premise. -/
def InfiniteRun.PortWeakFair (run : InfiniteRun (readers := readers) (Val := Val) rules) (p : Port writers readers) : Prop :=
  ∀ lo, (∀ i ≥ lo, 0 < (run.state i).instructions p) → ∃ i ≥ lo, (run.label i).1 = p

private theorem InfiniteRun.no_reply_keeps_pending (run : InfiniteRun (readers := readers) (Val := Val) rules)
    {p : Port writers readers} {lo : Nat} {k : Key} (active : 0 < (run.state lo).instructions p)
    (call : (run.state lo).key p = k)
    (noReply : ∀ i ≥ lo, ∀ out, run.label i ≠ (p, .external (.respond k out))) :
    ∀ i ≥ lo, 0 < (run.state i).instructions p ∧ (run.state i).key p = k ∧
      (run.state (i + 1)).instructions p + (if (run.label i).1 = p then 1 else 0) =
        (run.state i).instructions p := by
  have next {i : Nat} (after : lo ≤ i) (busy : 0 < (run.state i).instructions p) (same : (run.state i).key p = k) :
      0 < (run.state (i + 1)).instructions p ∧ (run.state (i + 1)).key p = k ∧
      (run.state (i + 1)).instructions p + (if (run.label i).1 = p then 1 else 0) =
        (run.state i).instructions p := by
    have step := run.step i
    by_cases own : (run.label i).1 = p
    · rw [own] at step
      obtain ⟨spent, reply | ⟨still, serial⟩⟩ := step.pending_step busy
      · obtain ⟨out, replied⟩ := reply
        rw [same] at replied
        exact (noReply i after out (Prod.ext own replied)).elim
      · exact ⟨still, (key_eq_of_serial serial).trans same, by simpa only [ite_eq_left own] using spent⟩
    · have unchanged := step.other_local (Ne.symm own)
      exact ⟨by rwa [unchanged.1],
        (key_eq_of_serial unchanged.2).trans same,
        by rw [ite_eq_right own, Nat.add_zero, unchanged.1]⟩
  have stays (d : Nat) : 0 < (run.state (lo + d)).instructions p ∧ (run.state (lo + d)).key p = k := by
    induction d with
    | zero => exact ⟨active, call⟩
    | succ d ih =>
      obtain ⟨newBusy, newKey, _⟩ := next (Nat.le_add_right lo d) ih.1 ih.2
      exact ⟨newBusy, newKey⟩
  intro i after
  have atI := stays (i - lo)
  rw [Nat.add_sub_of_le after] at atI
  exact ⟨atI.1, atI.2, (next after atI.1 atI.2).2.2⟩

theorem InfiniteRun.pending_completes (run : InfiniteRun (readers := readers) (Val := Val) rules)
    (p : Port writers readers) (fair : run.PortWeakFair p) (lo : Nat) (active : 0 < (run.state lo).instructions p) :
    ∃ i ≥ lo, ∃ out, run.label i = (p, .external (.respond ((run.state lo).key p) out)) := by
  classical
  by_contra! never
  have all := run.no_reply_keeps_pending active rfl never
  let credit (i : Nat) := (run.state i).instructions p
  have nonincrease (i j : Nat) (lower : lo ≤ i) (ordered : i ≤ j) : credit j ≤ credit i := by
    induction ordered with
    | refl => exact Nat.le_refl _
    | @step k bound ih =>
      have spent := (all k (lower.trans bound)).2.2
      change credit (k + 1) + _ = credit k at spent
      change credit (k + 1) ≤ credit i
      omega
  let attained (remaining : Nat) := ∃ i ≥ lo, credit i = remaining
  have someCredit : ∃ r, attained r := ⟨credit lo, lo, Nat.le_refl _, rfl⟩
  obtain ⟨minimumTime, lower, minimal⟩ := Nat.find_spec someCredit
  obtain ⟨j, later, scheduled⟩ := fair minimumTime (fun i iLater => (all i (lower.trans iLater)).1)
  have dropped := (all j (lower.trans later)).2.2
  rw [ite_eq_left scheduled] at dropped
  have before := nonincrease minimumTime j lower later
  have minimum := Nat.find_min' someCredit
    (show attained (credit (j + 1)) from ⟨j + 1, by omega, rfl⟩)
  change credit (j + 1) + 1 = credit j at dropped
  omega

theorem InfiniteRun.wait_free (run : InfiniteRun (readers := readers) (Val := Val) rules)
    {i : Nat} {p : Port writers readers} {k : Key} {input : Input Val} (fair : run.PortWeakFair p)
    (invoked : run.label i = (p, .external (.invoke k input))) :
    ∃ j > i, ∃ out, run.label j = (p, .external (.respond k out)) := by
  have step := run.step i
  rw [invoked] at step
  obtain ⟨_, active, matched, _⟩ := Step.invoke_credit step
  obtain ⟨j, later, out, response⟩ := run.pending_completes p fair (i + 1) active
  rw [matched] at response
  exact ⟨j, later, out, response⟩


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels
open scoped BigOperators

variable {rules : Rules writers Meta}

def InfiniteRun.prefixLabels (run : InfiniteRun (readers := readers) (Val := Val) rules) (n : Nat) :
    List (Label writers readers Val) := List.ofFn (fun i : Fin n => run.label i.val)

theorem InfiniteRun.prefixLabels_succ (run : InfiniteRun (readers := readers) (Val := Val) rules) (n : Nat) :
    run.prefixLabels (n + 1) = run.prefixLabels n ++ [run.label n] := by
  simp only [prefixLabels, List.ofFn_succ_last]; rfl

theorem InfiniteRun.prefixRun (run : InfiniteRun (readers := readers) (Val := Val) rules) (n : Nat) :
    Run rules (run.state 0) (run.prefixLabels n) (run.state n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [prefixLabels_succ]
    exact ih.append (.cons (run.step n) (.nil _))

private def credit (s : State Meta writers readers Val) : Nat :=
  ∑ p : Port writers readers, s.instructions p

private theorem silent_step_decreases {s t : State Meta writers readers Val} {p a}
    (step : Step rules p s a t) (silent : a.event = none) : credit t < credit s := by
  classical
  have spent := (step.internal_credit silent).2.2
  unfold credit
  let others := (Finset.univ : Finset (Port writers readers)).erase p
  have same : (∑ q ∈ others, t.instructions q) = ∑ q ∈ others, s.instructions q := by
    apply Finset.sum_congr rfl
    intro q member
    rw [(step.other_local (Finset.ne_of_mem_erase member)).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  change (∑ q ∈ others, t.instructions q) + t.instructions p <
    (∑ q ∈ others, s.instructions q) + s.instructions p
  rw [same]
  omega

/-- With finitely many ports, a silent suffix exhausts all outstanding
loads and stores. Observable events therefore occur arbitrarily late. -/
theorem InfiniteRun.visible_cofinal (run : InfiniteRun (readers := readers) (Val := Val) rules) (lo : Nat) :
    ∃ i, lo ≤ i ∧ (run.label i).2.event ≠ none := by
  by_contra! invisible
  have remaining (d : Nat) : credit (run.state (lo + d)) + d ≤ credit (run.state lo) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have less := silent_step_decreases (run.step (lo + d)) (invisible _ (Nat.le_add_right ..))
      change credit (run.state (lo + d + 1)) + (d + 1) ≤ credit (run.state lo)
      omega
  have impossible := remaining (credit (run.state lo) + 1)
  omega

private theorem InfiniteRun.prefix_get? (run : InfiniteRun (readers := readers) (Val := Val) rules) {n i : Nat}
    (within : i < n) : (run.prefixLabels n)[i]? = some (run.label i) := by
  have bounded : i < (run.prefixLabels n).length := by simpa [prefixLabels] using within
  rw [List.getElem?_eq_getElem bounded]
  simp [prefixLabels]

private theorem InfiniteRun.prefix_count (run : InfiniteRun (readers := readers) (Val := Val) rules) (n i : Nat) (inRange : i ≤ n) :
    (IOA.Word.ofList (run.prefixLabels n)).count (fun label => label.2.event) i =
      (IOA.Word.ofStream run.label).count (fun label => label.2.event) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [IOA.Word.count_succ, IOA.Word.count_succ, ih (by omega)]
    change _ + (if (((run.prefixLabels n)[i]?).bind (fun label => label.2.event)).isSome then 1 else 0) = _
    rw [run.prefix_get? (by omega)]
    rfl

private theorem InfiniteRun.count_length (run : InfiniteRun (readers := readers) (Val := Val) rules) (i : Nat) :
    (IOA.Word.ofStream run.label).count (fun label => label.2.event) i = (observe (run.prefixLabels i)).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [IOA.Word.count_succ, ih, run.prefixLabels_succ]
    cases hv : (run.label i).2.event <;>
      simp [IOA.Word.ofStream, observe, hv]

private theorem InfiniteRun.visible_event_in_packed (run : InfiniteRun (readers := readers) (Val := Val) rules) (n : Nat)
    (j : Fin (observe (run.prefixLabels n)).length) :
    ((IOA.Word.ofStream run.label).filterMap (fun label => label.2.event)).get? j.val =
      some ((observe (run.prefixLabels n)).get j) := by
  let physical := IOA.Word.ofList (run.prefixLabels n)
  have selected : (physical.filterMap (fun label => label.2.event)).get? j.val =
      some ((observe (run.prefixLabels n)).get j) := by
    rw [IOA.Word.filterMap_ofList]
    exact List.getElem?_eq_getElem j.isLt
  obtain ⟨i, rank, value⟩ := (IOA.Word.filterMap_get?_iff ..).mp selected
  have bounded : i < n := by
    by_contra! outside
    have length : (run.prefixLabels n).length ≤ i := by simpa [prefixLabels] using outside
    change ((run.prefixLabels n)[i]?).bind (fun label => label.2.event) = some _ at value
    rw [List.getElem?_eq_none length] at value
    cases value
  apply (IOA.Word.filterMap_get?_iff ..).mpr
  refine ⟨i, (run.prefix_count n i bounded.le).symm.trans rank, ?_⟩
  change ((run.prefixLabels n)[i]?).bind (fun label => label.2.event) = some _ at value
  rw [run.prefix_get? bounded] at value
  exact value

/-- The packed infinite observable execution has a single linearization.
The proof uses finite prefix safety and requires no scheduling fairness. -/
theorem InfiniteRun.packed_linearizable (run : InfiniteRun (readers := readers) (Val := Val) rules) {initial : Val}
    (verified : ∀ n, ∃ points : List (Placed (observe (run.prefixLabels n))),
      IntervalWitness (DeterministicStep transition) initial (observe (run.prefixLabels n)) points) :
    ∃ stream : Nat → Event (Input Val) (Output Val),
      (IOA.Word.ofStream run.label).filterMap (fun label => label.2.event) = IOA.Word.ofStream stream ∧
      Nonempty (InfiniteIntervalWitness transition initial stream) := by
  let physical := IOA.Word.ofStream run.label
  obtain ⟨stream, packed⟩ := IOA.Word.filterMap_infinite_of_cofinal physical (fun label => label.2.event)
    (fun lo => by
      obtain ⟨i, after, some⟩ := run.visible_cofinal lo
      refine ⟨i, after, ?_⟩
      cases h : (run.label i).2.event
      · exact (some h).elim
      · simp [physical, IOA.Word.ofStream, h])
  refine ⟨stream, packed, ?_⟩
  apply infiniteIntervalWitness_of_prefixes
  intro n
  have nth : (physical.filterMap (fun label => label.2.event)).get? n = some (stream n) := by rw [packed]; rfl
  obtain ⟨i, rank, event⟩ := (IOA.Word.filterMap_get?_iff ..).mp nth
  let h := observe (run.prefixLabels i)
  have count : n = h.length := rank.symm.trans (run.count_length i)
  have same : h = streamPrefix stream n := by
    apply List.ext_get
    · simp [streamPrefix, count]
    · intro j left right
      have entry := run.visible_event_in_packed i ⟨j, left⟩
      change (physical.filterMap (fun label => label.2.event)).get? j = some (h.get ⟨j, left⟩) at entry
      rw [packed] at entry
      have found : stream j = h.get ⟨j, left⟩ := Option.some.inj entry
      simpa [streamPrefix, List.get_eq_getElem] using found.symm
  obtain ⟨points, witness⟩ := verified i
  exact same ▸ ⟨points, witness⟩

theorem InfiniteRun.bounded_infinite_linearizable
    (run : InfiniteRun (readers := readers) (Val := Val) (boundedRules writers)) {initial : Val}
    (positive : 0 < writers) (initialized : run.state 0 = State.start (boundedRules writers) initial) :
    ∃ stream : Nat → Event (Input Val) (Output Val),
      (IOA.Word.ofStream run.label).filterMap (fun label => label.2.event) = IOA.Word.ofStream stream ∧
      Nonempty (InfiniteIntervalWitness transition initial stream) := by
  apply run.packed_linearizable
  intro n
  have prefixRun := run.prefixRun n
  rw [initialized] at prefixRun
  exact prefixRun.bounded_finite_linearizable positive


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

def WritePhase.armed : WritePhase Val → Bool
  | .buffered _ => true
  | _ => false

def State.aligned (s : State (Metadata writers) writers readers Val) : Prop :=
  ∀ p, s.tags.armed p = (s.writer p).armed

theorem Step.bounded_invariant {s t : State (Metadata writers) writers readers Val} {p a}
    (step : Step (boundedRules writers) p s a t) (valid : ReachableInv s.tags.timestamps)
    (align : s.aligned) : ReachableInv t.tags.timestamps ∧ t.aligned := by
  cases step with
  | @invokeWrite w value own idle =>
    refine ⟨valid, fun q => ?_⟩
    by_cases same : q = w
    · subst q
      simpa [WritePhase.armed, idle] using align w
    · simpa [same] using align q
  | @surveyWrite w value tags own phase chosen =>
    obtain ⟨winner, _, best, rfl⟩ := chosen
    refine ⟨s.tags.survey_inv valid best, fun q => ?_⟩
    by_cases same : q = w
    · subst q
      simp [Metadata.surveyAt, Metadata.armed, WritePhase.armed]
    · simpa [Metadata.surveyAt, Metadata.armed, same] using align q
  | @publish w value tags own phase updated =>
    obtain ⟨_, rfl⟩ := updated
    have freshInv : ReachableInv (s.tags.publishAt w).timestamps := by
      rw [s.tags.publish_timestamps]
      exact publishStep_preserves_reachableInv valid
    refine ⟨freshInv, fun q => ?_⟩
    by_cases same : q = w
    · subst q
      simp [Metadata.publishAt, Metadata.armed, WritePhase.armed]
    · simpa [Metadata.publishAt, Metadata.armed, same] using align q
  | @replyWrite w own phase =>
    refine ⟨valid, fun q => ?_⟩
    by_cases same : q = w
    · subst q
      simpa [WritePhase.armed, phase] using align w
    · simpa [same] using align q
  | invokeRead | surveyRead | replyRead => exact ⟨valid, align⟩

theorem Run.bounded_invariant {s t : State (Metadata writers) writers readers Val} {word}
    (run : Run (boundedRules writers) s word t) (valid : ReachableInv s.tags.timestamps)
    (align : s.aligned) : ReachableInv t.tags.timestamps ∧ t.aligned := by
  induction run with
  | nil => exact ⟨valid, align⟩
  | cons move _ ih =>
    obtain ⟨fresh, consistent⟩ := move.bounded_invariant valid align
    exact ih fresh consistent

theorem State.bounded_enabled (s : State (Metadata writers) writers readers Val)
    (valid : ReachableInv s.tags.timestamps) (align : s.aligned) (p : Port writers readers)
    (busy : 0 < s.instructions p) :
    ∃ a t, Step (boundedRules writers) p s a t := by
  cases p with
  | inl w =>
    cases phase : s.writer w with
    | idle => simp [State.instructions, phase, WritePhase.instructions] at busy
    | survey value =>
      obtain ⟨winner, incoming⟩ := valid
      have best : IsWinner s.tags.visible winner :=
        (winner_iff_rightmost _ _).mpr incoming.rightmostMax
      have idle : s.tags.armed w = false := by simpa [phase, WritePhase.armed] using align w
      exact ⟨_, _, .surveyWrite rfl phase ⟨winner, idle, best, rfl⟩⟩
    | buffered value =>
      have active : s.tags.armed w = true := by simpa [phase, WritePhase.armed] using align w
      exact ⟨_, _, .publish rfl phase ⟨active, rfl⟩⟩
    | ready => exact ⟨_, _, .replyWrite rfl phase⟩
  | inr r =>
    cases phase : s.reader r with
    | idle => simp [State.instructions, phase, ReadPhase.instructions] at busy
    | survey =>
      obtain ⟨winner, incoming⟩ := valid
      have best : IsWinner s.tags.visible winner :=
        (winner_iff_rightmost _ _).mpr incoming.rightmostMax
      exact ⟨_, _, .surveyRead rfl phase (Or.inr ⟨winner, best, rfl⟩)⟩
    | ready value => exact ⟨_, _, .replyRead rfl phase⟩

theorem Run.bounded_pending_enabled {initial : Val} {t : State (Metadata writers) writers readers Val} {word}
    (positive : 0 < writers) (run : Run (boundedRules writers) (State.start (boundedRules writers) initial) word t)
    (p : Port writers readers) (busy : 0 < t.instructions p) :
    ∃ a s, Step (boundedRules writers) p t a s := by
  obtain ⟨valid, align⟩ := run.bounded_invariant (initState_reachableInv positive) (fun _ => rfl)
  exact t.bounded_enabled valid align p busy


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence

variable {rules : Rules writers Meta}

def Action.isInvocation : Action Val writers → Bool
  | .external (.invoke ..) => true
  | _ => false

private theorem Step.reply_instructions {s t : State Meta writers readers Val} {p k output}
    (step : Step rules p s (.external (.respond k output)) t) : s.instructions p = 1 := by
  cases step <;> subst_vars <;>
    simp_all [State.instructions, WritePhase.instructions, ReadPhase.instructions]

def Action.primitiveCost : Action Val writers → Nat
  | .external _ => 0
  | .snapshot | .update _ => 1

def ownCost (p : Port writers readers) (label : Label writers readers Val) : Nat :=
  if label.1 = p then label.2.primitiveCost else 0

def State.accesses (s : State Meta writers readers Val) (p : Port writers readers) : Nat :=
  s.instructions p - 1

private theorem Step.spend_access {s t : State Meta writers readers Val} {p a}
    (step : Step rules p s a t) (noNewCall : a.isInvocation = false) :
    t.accesses p + a.primitiveCost = s.accesses p := by
  cases step <;> subst_vars <;>
    simp_all [Action.isInvocation, Action.primitiveCost, State.accesses, State.instructions,
      WritePhase.instructions, ReadPhase.instructions]

theorem Run.spend_accesses {s t : State Meta writers readers Val} {word}
    (run : Run rules s word t) (p : Port writers readers)
    (noNewCall : ∀ label ∈ word, label.1 = p → label.2.isInvocation = false) :
    t.accesses p + (word.map (ownCost p)).sum = s.accesses p := by
  induction run with
  | nil => simp
  | @cons actor before action mid tail after step rest ih =>
    have remaining := ih (fun label member => noNewCall label (List.mem_cons_of_mem _ member))
    have spend : mid.accesses p + ownCost p (actor, action) = before.accesses p := by
      by_cases same : actor = p
      · subst actor
        simpa [ownCost] using step.spend_access (noNewCall _ List.mem_cons_self rfl)
      · have unchanged := (step.other_local (Ne.symm same)).1
        simp [ownCost, same, State.accesses, unchanged]
    simp only [List.map_cons, List.sum_cons]
    omega

def callAccesses : Input Val → Nat
  | .read => 1
  | .write _ => 2

private theorem Step.invoke_accesses {s t : State Meta writers readers Val} {p k input}
    (step : Step rules p s (.external (.invoke k input)) t) : t.accesses p = callAccesses input := by
  cases step <;> subst_vars <;>
    simp [State.accesses, State.instructions, WritePhase.instructions, ReadPhase.instructions, callAccesses]

/-- Counting snapshot operations and single-slot updates as primitives, a
completed call executes one access for a read and two for a write. -/
theorem Run.completed_accesses {s first last t : State Meta writers readers Val} {word p k input output}
    (invoked : Step rules p s (.external (.invoke k input)) first)
    (body : Run rules first word last)
    (noNewCall : ∀ label ∈ word, label.1 = p → label.2.isInvocation = false)
    (replied : Step rules p last (.external (.respond k output)) t) :
    (word.map (ownCost p)).sum = callAccesses input := by
  have remaining := body.spend_accesses p noNewCall
  have atEnd : last.accesses p = 0 := by simp [State.accesses, replied.reply_instructions]
  simpa only [atEnd, invoked.invoke_accesses, Nat.zero_add] using remaining


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

open AtomicHistory RegisterPrecedence BoundedLabels

abbrev Configuration (Meta : Type) (writers readers : Nat) (Val : Type) :=
  Val × Meta × (Fin writers → Val) × (Fin writers → WritePhase Val) × (Fin readers → ReadPhase Val)

def State.configuration (s : State Meta writers readers Val) : Configuration Meta writers readers Val :=
  ⟨s.initial, s.tags, s.value, s.writer, s.reader⟩

private def WritePhase.encodeFinite : WritePhase Val → (Bool × Option Val)
  | .idle => (false, none)
  | .survey v => (false, some v)
  | .buffered v => (true, some v)
  | .ready => (true, none)

private def ReadPhase.encodeFinite : ReadPhase Val → (Bool × Option Val)
  | .idle => (false, none)
  | .survey => (true, none)
  | .ready v => (false, some v)

theorem finite_configuration {Val : Type} [Finite Val] (writers readers : Nat) :
    Finite (Configuration (Metadata writers) writers readers Val) := by
  let : Finite (WritePhase Val) := Finite.of_injective WritePhase.encodeFinite
    (by intro x y same; cases x <;> cases y <;> simp_all [WritePhase.encodeFinite])
  let : Finite (ReadPhase Val) := Finite.of_injective ReadPhase.encodeFinite
    (by intro x y same; cases x <;> cases y <;> simp_all [ReadPhase.encodeFinite])
  unfold Configuration
  infer_instance

inductive PhysicalAction (Val : Type) (writers : Nat)
  | invoke (input : Input Val)
  | respond (output : Output Val)
  | snapshot
  | update (writer : Fin writers)

def Action.physical : Action Val writers → PhysicalAction Val writers
  | .external (.invoke _ input) => .invoke input
  | .external (.respond _ output) => .respond output
  | .snapshot => .snapshot
  | .update w => .update w

def State.withSerial (s : State Meta writers readers Val) (serial : Port writers readers → Nat) :
    State Meta writers readers Val := {s with serial}

/-- Every possible reassignment of history serials permits the same physical
move and the same next configuration. Serial numbers are proof data. -/
theorem Step.relabel_serial {rules : Rules writers Meta} {p a} {s t : State Meta writers readers Val}
    (step : Step rules p s a t) (serial : Port writers readers → Nat) :
    ∃ a' t', Step rules p (s.withSerial serial) a' t' ∧
      a'.physical = a.physical ∧ t'.configuration = t.configuration := by
  cases step with
  | invokeWrite own idle => exact ⟨_, _, .invokeWrite own idle, rfl, rfl⟩
  | surveyWrite own pending sample => exact ⟨_, _, .surveyWrite own pending sample, rfl, rfl⟩
  | publish own pending update => exact ⟨_, _, .publish own pending update, rfl, rfl⟩
  | replyWrite own phase => exact ⟨_, _, .replyWrite own phase, rfl, rfl⟩
  | invokeRead own idle => exact ⟨_, _, .invokeRead own idle, rfl, rfl⟩
  | surveyRead own phase selected => exact ⟨_, _, .surveyRead own phase selected, rfl, rfl⟩
  | replyRead own phase => exact ⟨_, _, .replyRead own phase, rfl, rfl⟩


end DistributedAlgorithms.SharedMemory.SnapshotRegister.TimestampValue

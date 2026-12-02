import DistributedAlgorithms.IOA.FairExtension

open DistributedAlgorithms.IOA

namespace IOAFairExtensionChecks

-- Lynch §8.3, printed p. 215. Display the four signatures in source order.
#check fair_execution_extension
#check fair_trace_extension
#check fair_execution_extension_with_inputs
#check fair_trace_extension_with_inputs
#check Path.FairJoin.mk
#check Path.finite_observable_cut
#check isTrace_ofList_iff_finiteTrace

/-- Read both sides of an arbitrary returned split, including every boundary
state. Equal labels or equal states never require searching for the split. -/
theorem witness_alignment {A : Automaton S Act} {P : TaskPartition A} {r s e : Path S Act}
    {xs : List (Act × S)} (join : Path.FairJoin P r xs s e) :
    e.start = r.start ∧ (∀ i < xs.length, e.events.get? i = r.events.get? i) ∧
      (∀ i ≤ xs.length, e.stateAt i = r.stateAt i) ∧
      (∀ i, e.events.get? (xs.length + i) = s.events.get? i) ∧
      (∀ i, e.stateAt (xs.length + i) = s.stateAt i) := by
  rw [join.path_eq]
  exact ⟨rfl, fun _ hi => Path.join_event_lt r s join.prefix_events hi,
    fun _ hi => Path.join_state_le r s join.prefix_events hi,
    Word.prepend_get?_add xs s.events, Path.join_state_add r s join.prefix_events join.suffix_start⟩

private theorem nil_of_first_absent (w : Word α) (stop : w.get? 0 = none) : w = Word.ofList [] :=
  Word.ext (funext fun i => by simpa [Word.ofList] using w.none_of_le stop (Nat.zero_le i))

private theorem empty_inputs_exclude {A : Automaton S Act} {s : Path S Act}
    (empty : s.inputs A = Word.ofList []) {n a t}
    (he : s.events.get? n = some (a,t)) (input : A.role a = .input) : False := by
  have at_n : s.actions.get? n = some a := by
    unfold Path.actions
    rw [Word.get?_filterMap_some, he]; rfl
  have present := Word.filterMap_at_count s.actions (Option.guard (inputRole A))
    (show (s.actions.get? n).bind _ = some a by simp [at_n, Option.guard, inputRole, input])
  change (s.inputs A).get? _ = some a at present
  simp [empty, Word.ofList] at present

/-- No idle step is available to put in a path. If every task is disabled and
the suffix has no inputs, coverage rules out any remaining real event here. -/
private theorem absent_when_disabled {A : Automaton S Act} (P : TaskPartition A) {s : Path S Act}
    (legal : s.Legal A) (empty : s.inputs A = Word.ofList []) (n)
    (off : ∀ c, ¬ P.Enabled c (s.stateAt n)) : s.events.get? n = none := by
  cases he : s.events.get? n with
  | none => rfl
  | some e =>
    obtain ⟨a,t⟩ := e
    have step := legal n a t he
    have controlled : LocallyControlled A a := by
      cases hr : A.role a with
      | absent => exact (A.step_labeled step hr).elim
      | input => exact (empty_inputs_exclude empty he hr).elim
      | output => exact Or.inl hr
      | internal => exact Or.inr hr
    obtain ⟨c, member⟩ := (P.covers a).1 controlled
    exact (off c ⟨a,t,member,step⟩).elim

namespace Gate

inductive Label where
  | press | send
  deriving DecidableEq

/-- Press is an input in both states. Sending consumes the ready bit. -/
def machine : Automaton Bool Label where
  role | .press => .input | .send => .output
  initial s := s = false
  step s a t := match a with
    | .press => t = true
    | .send => s = true ∧ t = false
  initialized := ⟨false, rfl⟩
  step_labeled := by intro _ a _ _; cases a <;> decide
  input_enabled := by intro _ a h; cases a with
                      | press => exact ⟨true, rfl⟩
                      | send => contradiction

def tasks : TaskPartition machine where
  Task := Unit
  member _ a := a = .send
  nonempty _ := ⟨.send, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, machine]
  disjoint := by intros; rfl

private theorem enabled (s : Bool) : tasks.Enabled () s ↔ s = true := by
  constructor
  · rintro ⟨_, t, rfl, step⟩; exact step.1
  · rintro rfl; exact ⟨.send, false, rfl, rfl, rfl⟩

abbrev armed := Path.ofList false [(Label.press,true)]
abbrev settled := Path.ofList false [(Label.press,true),(.send,false)]

private theorem armed_run : armed.IsExecution machine := by
  refine ⟨rfl, ?_⟩
  intro n a t he
  cases n with
  | zero => cases Option.some.inj he; rfl
  | succ n => simp [armed, Path.ofList, Word.ofList] at he

private theorem settled_run : settled.IsExecution machine := by
  refine ⟨rfl, ?_⟩
  intro n a t he
  match n with
  | 0 => cases Option.some.inj he; rfl
  | 1 => cases Option.some.inj he; exact ⟨rfl,rfl⟩
  | n+2 => simp [settled, Path.ofList, Word.ofList] at he

/-- Apply (1) to a nonempty prefix. Its poststate forces precisely one send. -/
theorem pending_after_prefix :
    ∃ s e, Path.FairJoin tasks armed [(.press,true)] s e ∧
      e.events.get? 0 = some (.press,true) ∧ s.events = Word.ofList [(.send,false)] := by
  obtain ⟨s, e, join, empty⟩ := fair_execution_extension tasks armed_run rfl
  have start : s.start = true := join.suffix_start
  have first : s.events.get? 0 = some (.send,false) := by
    cases he : s.events.get? 0 with
    | none =>
      have nil := nil_of_first_absent s.events he
      have off := (s.fair_iff_of_finite tasks nil).1 join.suffix_fair ()
      exact (off ((enabled _).2 start)).elim
    | some ev =>
      obtain ⟨a,t⟩ := ev
      cases a with
      | press => exact (empty_inputs_exclude empty he rfl).elim
      | send => rw [(join.suffix_legal 0 _ _ he).2]
  have after : s.stateAt 1 = false := by simp [Path.stateAt, first]
  have stop := absent_when_disabled tasks join.suffix_legal empty 1 (fun () => by simp [enabled, after])
  refine ⟨s, e, join, by rw [join.path_eq]; rfl, Word.ext (funext fun n => ?_)⟩
  cases n with
  | zero => exact first
  | succ n => simpa [Word.ofList] using s.events.none_of_le stop (Nat.le_add_left 1 n)

/-- After the send all tasks are disabled. Clause (1) adds no real events
although the scheduler continues visiting the task. -/
theorem disabled_endpoint :
    ∃ s e, Path.FairJoin tasks settled [(.press,true),(.send,false)] s e ∧
      s.events = Word.ofList [] ∧ e = settled := by
  obtain ⟨s, e, join, empty⟩ := fair_execution_extension tasks settled_run rfl
  have start : s.start = false := join.suffix_start
  have stop := absent_when_disabled tasks join.suffix_legal empty 0
    (fun () => by simp [enabled, Path.stateAt, start])
  have nil := nil_of_first_absent s.events stop
  refine ⟨s,e,join,nil,?_⟩
  rw [join.path_eq]
  unfold Path.join
  simp [nil, settled, Path.ofList, Word.prepend, Word.ofList_cons]

private theorem presses (v : List Label) (all : ∀ a ∈ v, a = .press) :
    InputWord machine (Word.ofList v) := by
  intro i a h
  have mem := List.mem_of_getElem? (show v[i]? = some a from h)
  rw [all a mem]; rfl

/-- Once an input sets ready, fairness eventually forces an actual send. -/
private theorem serves_ready {s : Path Bool Label} (legal : s.Legal machine) (fair : s.Fair tasks)
    {i : Nat} (ready : s.stateAt i = true) : ∃ j ≥ i, s.TaskOccurs tasks () j := by
  by_contra! never
  have stays j (hj : i ≤ j) : s.stateAt j = true := by
    induction hj with
    | refl => exact ready
    | @step j le ih =>
      cases he : s.events.get? j with
      | none => simp [Path.stateAt, he, ih]
      | some ev =>
        obtain ⟨a,t⟩ := ev
        cases a with
        | press => simpa [Path.stateAt, he] using (show t = true from legal j .press t he)
        | send => exact (never j le ⟨.send,t,he,rfl⟩).elim
  rcases fair () with acts | off
  · obtain ⟨j, le, act⟩ := acts i
    exact never j le act
  · obtain ⟨j, le, disabled⟩ := off i
    exact disabled ((enabled _).2 (stays j le))

/-- From the disabled endpoint of a nonempty prefix the prescribed input
re-enables the task. Its subsequent occurrence is in that same suffix. -/
theorem later_input_enables :
    ∃ s e, Path.FairJoin tasks settled [(.press,true),(.send,false)] s e ∧
      s.inputs machine = Word.ofList [.press] ∧ s.events.get? 0 = some (.press,true) ∧
      ∃ j ≥ 1, s.TaskOccurs tasks () j := by
  obtain ⟨s, e, join, inputs⟩ := fair_execution_extension_with_inputs tasks settled_run rfl
    (presses [.press] (by simp))
  have start : s.start = false := join.suffix_start
  have first : s.events.get? 0 = some (.press,true) := by
    cases he : s.events.get? 0 with
    | none =>
      have nil := nil_of_first_absent s.events he
      have eq : s.inputs machine = Word.ofList [] := by
        simp [Path.inputs, Path.actions, nil]
      have := Word.ofList_injective (eq.symm.trans inputs)
      contradiction
    | some ev =>
      obtain ⟨a,t⟩ := ev
      cases a with
      | press => rw [show t = true from join.suffix_legal _ _ _ he]
      | send => exact (Bool.noConfusion (start.symm.trans (join.suffix_legal _ _ _ he).1))
  exact ⟨s,e,join,inputs,first,serves_ready join.suffix_legal join.suffix_fair
    (by simp [Path.stateAt, first])⟩

/-- Clause (4) counts one visible press on the prefix side and two new
occurrences on the suffix side, with their common boundary in the fair path. -/
theorem repeated_across_split :
    ∃ (r : Path Bool Label) (xs : List (Label × Bool)) (s e : Path Bool Label),
      r.IsExecution machine ∧ r.events = Word.ofList xs ∧ r.observable machine = Word.ofList [.press] ∧
      Path.FairJoin tasks r xs s e ∧ e.stateAt xs.length = s.start ∧
      s.inputs machine = Word.ofList [.press,.press] := by
  have tr : FiniteTrace machine [.press] := ⟨false,true,[.press], rfl, .cons rfl (.nil _), rfl⟩
  obtain ⟨r,xs,s,e,run,finite,obs,join,inputs⟩ := fair_trace_extension_with_inputs tasks tr
    (presses [.press,.press] (by simp))
  exact ⟨r,xs,s,e,run,finite,obs,join,join.boundary,inputs⟩

theorem output_rejected : ¬ InputWord machine (Word.ofList [.send]) := by
  intro hw
  exact Bool.noConfusion (hw 0 .send rfl)

end Gate

namespace Persistent

inductive Label where
  | press | work (task : Bool)
  deriving DecidableEq

def machine : Automaton Unit Label where
  role | .press => .input | .work _ => .internal
  initial _ := True
  step _ _ _ := True
  initialized := ⟨(), trivial⟩
  step_labeled := by intro _ a _ _; cases a <;> intro h <;> cases h
  input_enabled := fun _ _ _ => ⟨(), trivial⟩

def tasks : TaskPartition machine where
  Task := Bool
  member c a := a = .work c
  nonempty c := ⟨.work c, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, machine]
  disjoint := fun h₁ h₂ => Label.work.inj (h₁.symm.trans h₂)

def presses := Word.ofStream (fun _ => Label.press)
def only (a : Label) : Path Unit Label := ⟨(), Word.ofStream (fun _ => (a,()))⟩
def empty : Path Unit Label := Path.ofList () []

private theorem run (r : Path Unit Label) : r.IsExecution machine :=
  ⟨trivial, fun _ _ _ _ => trivial⟩

private theorem on (c : tasks.Task) (s : Unit) : tasks.Enabled c s :=
  ⟨.work c, (), rfl, trivial⟩

private theorem acts {r : Path Unit Label} (fair : r.Fair tasks) (c : tasks.Task) :
    UnboundedlyOften (r.TaskOccurs tasks c) := by
  rcases fair c with often | disabled
  · exact often
  · obtain ⟨i, _, off⟩ := disabled 0
    exact (off (on c (r.stateAt i))).elim

private theorem never_acts (a : Label) (c : tasks.Task) (ne : a ≠ .work c) (n) :
    ¬ (only a).TaskOccurs tasks c n := by
  rintro ⟨b,t,he,hb⟩
  cases Option.some.inj he
  exact ne hb

/-- Every input position is press. Both persistent tasks act unboundedly
often in the very execution with that input word. -/
theorem infinite_repeated_input :
    ∃ s e, Path.FairJoin tasks empty [] s e ∧ s.inputs machine = presses ∧
      e.inputs machine = presses ∧ ∀ c, UnboundedlyOften (e.TaskOccurs tasks c) := by
  have hw : InputWord machine presses := by
    intro i a he; cases Option.some.inj he; rfl
  obtain ⟨s, e, join, inputs⟩ := fair_execution_extension_with_inputs tasks (run empty) rfl hw
  exact ⟨s,e,join,inputs,join.path_eq ▸ inputs,acts join.execution.2⟩

/-- Legal input-only execution with precisely the same infinite input word. -/
theorem input_only_unfair :
    (only .press).IsExecution machine ∧ (only .press).inputs machine = presses ∧
      ¬ (only .press).Fair tasks := by
  refine ⟨run _, ?_, ?_⟩
  · unfold Path.inputs Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    exact Word.filterMap_ofStream _ _ _ (fun _ => rfl)
  · intro fair
    obtain ⟨n, _, hit⟩ := acts fair false 0
    exact never_acts .press false (by decide) n hit

abbrev silent := only (.work false)

private theorem invisible : silent.observable machine = Word.ofList [] := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  exact Word.filterMap_eq_nil _ _ (fun _ => rfl)

/-- Infinitely many silent steps starve the other always-enabled internal task.
The finite cut of this execution for its empty trace has zero events. -/
theorem silent_starvation_empty_cut :
    silent.IsExecution machine ∧ silent.observable machine = Word.ofList [] ∧
      (∀ n, tasks.Enabled true (silent.stateAt n) ∧ ¬ silent.TaskOccurs tasks true n) ∧
      ¬ silent.Fair tasks ∧
      ∃ xs : List (Label × Unit), xs = [] ∧ (Path.ofList silent.start xs).IsExecution machine ∧
        (Path.ofList silent.start xs).observable machine = silent.observable machine := by
  obtain ⟨xs, _, cut, obs, zero, _⟩ := Path.finite_observable_cut (run silent) invisible
  refine ⟨run _, invisible, fun n => ⟨on _ _, never_acts _ _ (by decide) n⟩, ?_,
    xs, zero rfl, cut, obs.trans invisible.symm⟩
  intro fair
  obtain ⟨n, _, hit⟩ := acts fair true 0
  exact never_acts _ _ (by decide) n hit

/-- One visible event followed by infinitely many silent events is a finite
trace. Apply the bridge to that particular infinite execution, then clause (2). -/
theorem visible_then_silent :
    ∃ u : Word Label, IsFairTrace tasks u ∧ u.get? 0 = some .press := by
  let one := Path.ofList () [(Label.press,())]
  let r := one.join [(Label.press,())] silent
  have image : r.observable machine = Word.ofList [.press] := by
    rw [show r = _ from rfl, Path.join_observable, invisible]
    exact (Word.ofList_cons _ []).symm
  have tr := (isTrace_ofList_iff_finiteTrace machine [.press]).1 ⟨r,run r,image⟩
  obtain ⟨u, fair, agrees⟩ := fair_trace_extension tasks tr
  exact ⟨u,fair,agrees 0 (by decide)⟩

end Persistent

#print axioms FairExtension.exists_suffix
#print axioms Path.join_state_add
#print axioms Path.join_event_lt
#print axioms Path.join_state_le
#print axioms Path.finite_observable_cut
#print axioms isTrace_ofList_iff_finiteTrace
#print axioms fair_execution_extension
#print axioms fair_trace_extension
#print axioms fair_execution_extension_with_inputs
#print axioms fair_trace_extension_with_inputs
#print axioms witness_alignment
#print axioms Gate.pending_after_prefix
#print axioms Gate.disabled_endpoint
#print axioms Gate.later_input_enables
#print axioms Gate.repeated_across_split
#print axioms Gate.output_rejected
#print axioms Persistent.infinite_repeated_input
#print axioms Persistent.input_only_unfair
#print axioms Persistent.silent_starvation_empty_cut
#print axioms Persistent.visible_then_silent

end IOAFairExtensionChecks

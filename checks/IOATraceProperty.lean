import DistributedAlgorithms.IOA.TraceProperty

open DistributedAlgorithms.IOA

namespace IOATracePropertyChecks

inductive Action where
  | receive | ack | alarm | other
  deriving DecidableEq

def sig : ExternalSignature Action where
  role
    | .receive => .input
    | .ack | .alarm => .output
    | .other => .absent
  noInternal := by intro a; cases a <;> decide

/-- Words using any letter from the indicated subset of the signature. -/
private def alphabetProperty (s : ExternalSignature Act) (allow : Act → Bool)
    (typed : ∀ a, allow a = true → s.external a = true) : TraceProperty Act where
  sig := s
  accepts w := w.Over allow
  accepts_over hw i a ha := typed a (hw i a ha)

private theorem alphabetProperty_safe (s : ExternalSignature Act) (allow : Act → Bool) (typed) :
    (alphabetProperty s allow typed).IsSafety where
  nonempty := ⟨Word.ofList [], (Word.over_ofList_iff [] allow).2 (by simp)⟩
  prefixClosed hw pre := Word.over_of_prefix pre hw
  limitClosed xs inc accepted w limit := by
    intro i a ha
    obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit i a).1 ha
    exact accepted n i a hn

def allWords (s : ExternalSignature Act) : TraceProperty Act :=
  alphabetProperty s s.external (fun _ h => h)

private theorem allWords_live (s : ExternalSignature Act) : (allWords s).IsLive :=
  fun xs over => ⟨Word.ofList xs, over, le_rfl⟩

/-- The acknowledgement output remains permitted. Only the alarm output is forbidden. -/
private def alarmFree (a : Action) : Bool := sig.external a && a != .alarm

def noAlarm : TraceProperty Action :=
  alphabetProperty sig alarmFree (fun _ h => (Bool.and_eq_true_iff.mp h).1)

theorem forbiddenOutput_isSafety : noAlarm.IsSafety := alphabetProperty_safe ..

def firstFailure : List Action := [.ack, .receive, .alarm]

theorem proper_prefixes_before_alarm {w : Word Action}
    (proper : w < Word.ofList firstFailure) : noAlarm.accepts w := by
  obtain ⟨xs, rfl⟩ | ⟨f, rfl⟩ := w.eq_ofList_or_ofStream
  case inr =>
    have pre : Word.ofStream f ≤ Word.ofList firstFailure := proper.le
    have : (none : Option Action) = some (f 3) := pre (i := 3) rfl
    contradiction
  have pre := (Word.ofList_le_ofList_iff ..).1 proper.le
  have shorter : xs.length < firstFailure.length := by
    apply lt_of_le_of_ne pre.length_le
    exact fun eq => proper.ne (congrArg Word.ofList (pre.eq_of_length eq))
  have before (n : Nat) (hn : n < firstFailure.length) :
      noAlarm.accepts (Word.ofList (firstFailure.take n)) := by
    change n < 3 at hn
    apply (Word.over_ofList_iff _ alarmFree).2
    have small : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases small with rfl | rfl | rfl <;> simp [firstFailure, alarmFree, sig, ExternalSignature.external]
  exact (List.prefix_iff_eq_take.1 pre) ▸ before xs.length shorter

theorem first_alarm_irreversible {w : Word Action} (ext : Word.ofList firstFailure ≤ w) :
    ¬ noAlarm.accepts w := by
  intro hw
  have bad := hw 2 .alarm (ext (i := 2) (a := .alarm) rfl)
  exact Bool.noConfusion bad

theorem first_alarm_rejected : ¬ noAlarm.accepts (Word.ofList firstFailure) :=
  first_alarm_irreversible le_rfl

theorem forbiddenOutput_not_live : ¬ noAlarm.IsLive := by
  intro live
  have admissible : (Word.ofList firstFailure).Over sig.external := by
    apply (Word.over_ofList_iff ..).2
    simp [firstFailure, sig, ExternalSignature.external]
  obtain ⟨w, accepted, ext⟩ := live firstFailure admissible
  exact first_alarm_irreversible ext accepted

/-- All finite admissible words, with the word itself available as its live extension. -/
def finiteOnly : TraceProperty Action where
  sig := sig
  accepts w := w.Over sig.external ∧ ∃ xs, w = Word.ofList xs
  accepts_over := And.left

theorem finiteOnly_nonempty : ∃ w, finiteOnly.accepts w :=
  ⟨Word.ofList [], (Word.over_ofList_iff ..).2 (by simp), [], rfl⟩

theorem finiteOnly_prefixClosed {w : Word Action} {xs : List Action}
    (hw : finiteOnly.accepts w) (pre : Word.ofList xs ≤ w) : finiteOnly.accepts (Word.ofList xs) :=
  ⟨Word.over_of_prefix pre hw.1, xs, rfl⟩

theorem finiteOnly_live : finiteOnly.IsLive :=
  fun xs over => ⟨Word.ofList xs, ⟨over, xs, rfl⟩, le_rfl⟩

def inputStream := Word.ofStream (fun _ => Action.receive)

def inputRepeats (n : Nat) := Word.ofList (List.replicate n Action.receive)

private theorem input_cut (n : Nat) : Word.ofList (inputStream.finiteCut n) = inputRepeats n := by
  apply Word.ext
  funext i
  change (inputStream.finiteCut n)[i]? = (List.replicate n Action.receive)[i]?
  rw [Word.get?_finiteCut, List.getElem?_replicate]
  rfl

theorem inputRepeats_increasing : Monotone inputRepeats := by
  simpa only [input_cut] using inputStream.finiteCut_mono

theorem inputRepeats_isLUB : IsLUB (Set.range inputRepeats) inputStream := by
  simpa only [input_cut] using inputStream.isLUB_finiteCuts

theorem inputRepeats_accepted (n : Nat) : finiteOnly.accepts (inputRepeats n) := by
  have over : inputStream.Over sig.external := (Word.over_ofStream_iff ..).2 (fun _ => rfl)
  exact ⟨Word.over_of_prefix (inputRepeats_isLUB.1 (Set.mem_range_self n)) over, _, rfl⟩

theorem inputStream_rejected : ¬ finiteOnly.accepts inputStream := by
  rintro ⟨_, xs, eq⟩
  have last := congrArg (fun w : Word Action => w.get? xs.length) eq
  simp [inputStream, Word.ofList, Word.ofStream] at last

theorem finiteOnly_not_safety : ¬ finiteOnly.IsSafety := by
  intro safe
  exact inputStream_rejected (safe.limitClosed (fun n => List.replicate n Action.receive)
    inputRepeats_increasing inputRepeats_accepted inputRepeats_isLUB)

/-- After the first `k` inputs the chain repeats its last word forever. -/
theorem bounded_repeats_union (k : Nat) :
    ∃ inc : Monotone (fun n => inputRepeats (min n k)),
      Word.chainUnion (fun n => inputRepeats (min n k)) inc = inputRepeats k := by
  have inc : Monotone (fun n => inputRepeats (min n k)) :=
    fun _ _ le => inputRepeats_increasing (by omega)
  refine ⟨inc, ?_⟩
  simpa only [Nat.min_self] using Word.chainUnion_eq_of_stable _ inc k
    (fun n hn => by simp [Nat.min_eq_right hn])

def emptySig : ExternalSignature Action := ⟨fun _ => .absent, fun _ => by decide⟩

theorem empty_signature_cases :
    (allWords emptySig).accepts (Word.ofList []) ∧
    ¬ (allWords emptySig).accepts (Word.ofList [.other]) ∧
    ¬ (allWords emptySig).accepts (Word.ofStream (fun _ => .other)) := by
  have language := TraceProperty.accepts_iff_over_of_safety_liveness (P := allWords emptySig)
    (alphabetProperty_safe ..) (allWords_live _)
  simp only [language, Word.over_ofList_iff, Word.over_ofStream_iff]
  simp [allWords, alphabetProperty, emptySig, ExternalSignature.external]

theorem outside_signature_rejected : ¬ (allWords sig).accepts (Word.ofList [.receive, .other]) := by
  intro h
  exact Bool.noConfusion ((allWords sig).accepts_over h 1 .other rfl)

/-- The ambient action outside the property's signature is internal to this automaton. -/
def machine : Automaton Unit Action where
  role a := if a = .other then .internal else sig.role a
  initial _ := True
  step _ _ _ := True
  initialized := ⟨(), trivial⟩
  step_labeled := by intro _ a _ _; cases a <;> decide
  input_enabled := fun _ _ _ => ⟨(), trivial⟩

def tasks : TaskPartition machine where
  Task := Unit
  member _ a := LocallyControlled machine a
  nonempty _ := ⟨.alarm, Or.inl rfl⟩
  covers _ := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  disjoint := fun _ _ => Subsingleton.elim ..

private theorem observable_over (r : Path Unit Action) : (r.observable machine).Over sig.external := by
  intro i a ha
  obtain ⟨_, _, h⟩ := (Word.filterMap_get?_iff r.actions (Option.guard (external machine)) i a).1 ha
  obtain ⟨b, _, guard⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, visible⟩ := Option.guard_eq_some_iff.mp guard
  cases b <;> exact visible

theorem matching_roles_satisfy : (allWords sig).Satisfies machine ∧ (allWords sig).FairSatisfies tasks := by
  have roles : sig.Matches machine := by
    constructor <;> intro a <;> cases a <;> decide
  exact ⟨⟨roles, fun _ ⟨r, _, eq⟩ => eq ▸ observable_over r⟩,
         ⟨roles, fun _ ⟨r, _, eq⟩ => eq ▸ observable_over r⟩⟩

def swapped : ExternalSignature Action where
  role
    | .receive | .ack => .output
    | .alarm => .input
    | .other => .absent
  noInternal := by intro a; cases a <;> decide

theorem swapped_roles_same_vocabulary : swapped.external = sig.external := by
  funext a
  cases a <;> rfl

theorem swapped_roles_fail_satisfaction :
    ¬ (allWords swapped).Satisfies machine ∧ ¬ (allWords swapped).FairSatisfies tasks := by
  have mismatch : ¬ swapped.Matches machine := fun roles => Role.noConfusion ((roles.1 .receive).2 rfl)
  exact ⟨fun h => mismatch h.1, fun h => mismatch h.1⟩

#print axioms Word.instPartialOrder
#print axioms Word.over_of_prefix
#print axioms Word.over_ofList_iff
#print axioms Word.over_ofStream_iff
#print axioms Word.ofList_le_ofList_iff
#print axioms Word.isLUB_of_get?_iff
#print axioms Word.chainUnion_get?_iff
#print axioms Word.isLUB_chainUnion
#print axioms Word.get?_iff_of_isLUB
#print axioms Word.chainUnion_eq_of_stable
#print axioms Word.finiteChain_stabilizes_of_bounded
#print axioms Word.get?_finiteCut
#print axioms Word.finiteCut_mono
#print axioms Word.isLUB_finiteCuts
#print axioms Word.eq_ofList_or_ofStream
#print axioms TraceProperty.accepts_ofList
#print axioms TraceProperty.accepts_ofStream
#print axioms TraceProperty.accepts_iff_over_of_safety_liveness

#print axioms forbiddenOutput_isSafety
#print axioms proper_prefixes_before_alarm
#print axioms first_alarm_irreversible
#print axioms first_alarm_rejected
#print axioms forbiddenOutput_not_live
#print axioms finiteOnly_nonempty
#print axioms finiteOnly_prefixClosed
#print axioms finiteOnly_live
#print axioms inputRepeats_increasing
#print axioms inputRepeats_isLUB
#print axioms inputRepeats_accepted
#print axioms inputStream_rejected
#print axioms finiteOnly_not_safety
#print axioms bounded_repeats_union
#print axioms empty_signature_cases
#print axioms outside_signature_rejected
#print axioms matching_roles_satisfy
#print axioms swapped_roles_same_vocabulary
#print axioms swapped_roles_fail_satisfaction

end IOATracePropertyChecks

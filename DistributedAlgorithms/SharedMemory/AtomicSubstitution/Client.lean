import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import DistributedAlgorithms.SharedMemory.AtomicSubstitution.Stream

/-! Blocking client semantics and recovery of original client continuations. -/

namespace DistributedAlgorithms.SharedMemory.AtomicSubstitution

section RecordedCalls

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc : Type}

/-- An entry records a selected call and its actual serialization cut.
Its source slot is its observed invocation index. -/
abbrev CallEntries (P Acc : Type) := Nat → Option (Call P Acc × Nat)

def recordedCalls (entries : CallEntries P Acc) (n : Nat) : List (Call P Acc) :=
  (List.range n).filterMap (fun i => (entries i).map Prod.fst)

def recordedCut (entries : CallEntries P Acc) (a : Call P Acc) : Nat :=
  ((entries a.invocation).map Prod.snd).getD 0

def recordedSchedule (entries : CallEntries P Acc) (cut : Call P Acc → Nat) :
    CutSchedule P Acc :=
  fun k => schedule cut (recordedCalls entries k) k

/-- Contract for the selected calls of the implementation. In addition to the
serialization point itself, record the actual invocation and the window
during which the client cannot perform a retained local action. -/
structure RecordedCalls (entries : CallEntries P Acc) (w : Word (ImplEvent P U S Inv Resp H))
    : Prop where
  origin : ∀ i a k, entries i = some (a,k) → a.invocation = i
  invocation : ∀ i a k, entries i = some (a,k) →
    ∃ req, w.get? i = some (.inv a.access.port req)
  window : ∀ i a k, entries i = some (a,k) → i < k ∧ k ≤ a.boundary
  ordered : ∀ i j a b x y, i < j →
    entries i = some (a,x) → entries j = some (b,y) →
    a.access.port = b.access.port → a.boundary ≤ j
  blocked : ∀ i a k j event, entries i = some (a,k) →
    i < j → j < a.boundary → w.get? j = some event → ¬ event.isRelevantAt a.access.port

private theorem mem_recordedCalls {entries : CallEntries P Acc} {n : Nat} {a : Call P Acc} :
    a ∈ recordedCalls entries n ↔ ∃ i < n, ∃ k, entries i = some (a,k) := by
  constructor
  · intro member
    obtain ⟨i, hi, someA⟩ := List.mem_filterMap.mp member
    obtain ⟨⟨b,k⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp someA
    exact ⟨i, List.mem_range.mp hi, k, hit⟩
  · rintro ⟨i, hi, k, hit⟩
    exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by simp [hit]⟩

theorem recordedCut_ok {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w) {i a k} (entry : entries i = some (a,k)) :
    recordedCut entries a = k := by
  simp [recordedCut, valid.origin i a k entry, entry]

private theorem recordedCalls_separate {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (valid : RecordedCalls entries w) (n : Nat) :
    (recordedCalls entries n).Pairwise Call.Separate := by
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_lt_range.imp
  intro i j lt a first b second
  obtain ⟨⟨a',x⟩, hitA, rfl⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨⟨b',y⟩, hitB, rfl⟩ := Option.map_eq_some_iff.mp second
  intro port
  exact Or.inl ((valid.origin j b' y hitB).symm ▸ valid.ordered i j a' b' x y lt hitA hitB port)

private theorem schedule_filter_owner [DecidableEq P] (p : P)
    (cut : Call P Acc → Nat) (calls : List (Call P Acc)) (k : Nat) :
    accessProj p (schedule cut (calls.filter fun a => decide (a.access.port = p)) k) =
      accessProj p (schedule cut calls k) := by
  induction calls with
  | nil => rfl
  | cons a tail ih =>
    by_cases owner : a.access.port = p
    · by_cases atCut : k = cut a
      · simpa [schedule, addAccessAt, atCut, accessProj, owner] using congrArg (a.access :: ·) ih
      · simpa [schedule, addAccessAt, atCut, owner] using ih
    · by_cases atCut : k = cut a
      · simpa [schedule, addAccessAt, atCut, accessProj, owner] using ih
      · simpa [schedule, addAccessAt, atCut, owner] using ih

private theorem recordedSchedule_through {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (valid : RecordedCalls entries w)
    (cut : Call P Acc → Nat) (after : ∀ n, ∀ a ∈ recordedCalls entries n, a.invocation < cut a)
    {k n : Nat} (bound : k ≤ n) :
    recordedSchedule entries cut k = schedule cut (recordedCalls entries n) k := by
  let suffix := ((List.range (n-k)).map (k + ·)).filterMap (fun i => (entries i).map Prod.fst)
  have splitAt : recordedCalls entries n = recordedCalls entries k ++ suffix := by
    have sum : k + (n-k) = n := by omega
    unfold recordedCalls
    conv_lhs => rw [← sum, List.range_add, List.filterMap_append]
  have empty : schedule cut suffix k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro op present
    obtain ⟨a, ha, atK, _⟩ := mem_schedule present
    obtain ⟨source, hs, known⟩ := List.mem_filterMap.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨⟨b, pos⟩, entry, rfl⟩ := Option.map_eq_some_iff.mp known
    have origin := valid.origin (k+j) b pos entry
    have sameCut : cut b = k := atK
    have late := after n b (splitAt ▸ List.mem_append_right _ ha)
    omega
  rw [recordedSchedule, splitAt, schedule_append, empty, List.append_nil]

/-- At a complete checkpoint for the port, every previously issued selected
call to that port has a completed window. Other ports may still be waiting. -/
def PortClosedBelow (entries : CallEntries P Acc) (p : P) (n : Nat) : Prop :=
  ∀ i < n, ∀ a k, entries i = some (a,k) → a.access.port = p → a.boundary < n

noncomputable def checkpointOfRecords [DecidableEq P] {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (valid : RecordedCalls entries w)
    (p : P) (n : Nat) (present : ∀ i < n, (w.get? i).isSome)
    (closed : PortClosedBelow entries p n) :
    PortCheckpoint w p (recordedSchedule entries (fun a => a.invocation + 1))
      (recordedSchedule entries (recordedCut entries)) n := by
  let calls := (recordedCalls entries n).filter fun a => decide (a.access.port = p)
  have member : ∀ a ∈ calls, ∃ i < n, ∃ k, entries i = some (a,k) ∧ a.access.port = p := by
    intro a ha
    obtain ⟨hm, owner⟩ := List.mem_filter.mp ha
    obtain ⟨i, hi, k, entry⟩ := mem_recordedCalls.mp hm
    exact ⟨i, hi, k, entry, of_decide_eq_true owner⟩
  have before : ∀ a ∈ calls, a.boundary < n := by
    intro a ha
    obtain ⟨i, hi, k, entry, owner⟩ := member a ha
    exact closed i hi a k entry owner
  have legalSource : ∀ a ∈ calls, a.invocation < a.invocation + 1 ∧ a.invocation + 1 ≤ a.boundary := by
    intro a ha
    obtain ⟨i, _, k, entry, _⟩ := member a ha
    have bounds := valid.window i a k entry
    have origin := valid.origin i a k entry
    omega
  have legalTarget : ∀ a ∈ calls, a.invocation < recordedCut entries a ∧
      recordedCut entries a ≤ a.boundary := by
    intro a ha
    obtain ⟨i, _, k, entry, _⟩ := member a ha
    rw [recordedCut_ok valid entry, valid.origin i a k entry]
    exact valid.window i a k entry
  have coverage (cut : Call P Acc → Nat)
      (leg : ∀ m a, a ∈ recordedCalls entries m → a.invocation < cut a)
      (k : Nat) (hk : k ≤ n) :
      accessProj p (recordedSchedule entries cut k) = accessProj p (schedule cut calls k) := by
    rw [recordedSchedule_through valid cut leg hk]
    exact (schedule_filter_owner p cut _ k).symm
  have sourceAt := coverage (fun a => a.invocation + 1) (fun _ _ _ => Nat.lt_succ_self _)
  have targetAt := coverage (recordedCut entries) (fun m a ha => by
    obtain ⟨i, _, k, entry⟩ := mem_recordedCalls.mp ha
    rw [recordedCut_ok valid entry, valid.origin i a k entry]
    exact (valid.window i a k entry).1)
  refine ⟨present, calls, (fun a => a.invocation + 1), recordedCut entries,
    (recordedCalls_separate valid n).filter _, fun a ha => (before a ha).le,
    ?_, legalSource, legalTarget, sourceAt, targetAt, ?_, ?_⟩
  · intro a ha j hj lower upper
    obtain ⟨i, _, k, entry, _⟩ := member a ha
    have jj : j < n := by
      have len : (observedPrefix w n).length = n := eventBlocks_length_full w n present
      omega
    have atJ : (observedPrefix w n)[j]? = w.get? j := by
      simpa only [observedPrefix, ite_eq_left jj] using eventBlocks_prefix w n j
    have hit : w.get? j = some ((observedPrefix w n)[j]'hj) :=
      atJ.symm.trans (List.getElem?_eq_getElem hj)
    exact valid.blocked i a k j _ entry ((valid.origin i a k entry) ▸ lower) upper hit
  · rw [sourceAt n le_rfl]
    apply accessProj_nil_of_other
    intro op hop
    obtain ⟨a, ha, cutEq, _⟩ := mem_schedule hop
    have cb := (legalSource a ha).2
    have lt := before a ha
    omega
  · rw [targetAt n le_rfl]
    apply accessProj_nil_of_other
    intro op hop
    obtain ⟨a, ha, cutEq, _⟩ := mem_schedule hop
    have cb := (legalTarget a ha).2
    have lt := before a ha
    omega

/-- Port-local readiness cuts certify the movement of the selected access
records through the entire word. The two schedules are constructed from the
same recorded implementation calls. -/
theorem recorded_port_relocation [DecidableEq P] {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (valid : RecordedCalls entries w)
    (p : P) (cofinal : UnboundedlyOften (fun n =>
      PortClosedBelow entries p n ∧ ∀ i < n, (w.get? i).isSome)) :
    (contractWord (recordedSchedule entries (fun a => a.invocation+1)) w).filter
      (fun a => decide (a.port = p)) =
    (contractWord (recordedSchedule entries (recordedCut entries)) w).filter
      (fun a => decide (a.port = p)) := by
  exact port_word_relocation w p _ _ _ cofinal
    (fun n h => checkpointOfRecords valid p n h.2 h.1)

end RecordedCalls

section BlockingWrapper

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Local : Type}

/-- A client performs its original local transition when it takes its
response. Until that response it is suspended with its saved pre-access state. -/
inductive ClientPhase (Local Inv : Type) where
  | running (s : Local)
  | blocked (s : Local) (invocation : Inv)
  | stopped

/-- Actions at other ports and object-internal steps leave the client alone.
`visibleStep` includes the retained local-client actions as well as user actions. -/
inductive BlockingStep (p : P)
    (visibleStep : Local → U → Local → Prop)
    (invokes : Local → Inv → Prop)
    (returns : Local → Inv → Resp → Local → Prop) :
    ClientPhase Local Inv → ImplEvent P U S Inv Resp H → ClientPhase Local Inv → Prop
  | remote {event state} (other : event.portOf ≠ some p) :
      BlockingStep p visibleStep invokes returns state event state
  | visible {pre post label} (legal : visibleStep pre label post) :
      BlockingStep p visibleStep invokes returns (.running pre) (.user p label) (.running post)
  | invoke {pre req} (legal : invokes pre req) :
      BlockingStep p visibleStep invokes returns (.running pre) (.inv p req) (.blocked pre req)
  | respond {pre post req reply} (legal : returns pre req reply post) :
      BlockingStep p visibleStep invokes returns (.blocked pre req) (.resp p reply) (.running post)
  | stopRunning {pre label} :
      BlockingStep p visibleStep invokes returns (.running pre) (.stop p label) .stopped
  | stopBlocked {pre req label} :
      BlockingStep p visibleStep invokes returns (.blocked pre req) (.stop p label) .stopped

/-- A response or stop ends this port's blocked interval. -/
def LeavesBlocked (p : P) : ImplEvent P U S Inv Resp H → Prop
  | .resp q _ | .stop q _ => q = p
  | _ => False

private theorem blockingStep_after_invoke
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {pre post : ClientPhase Local Inv} {req : Inv}
    (step : BlockingStep (S := S) (H := H) p visibleStep invokes returns pre (.inv p req) post) :
    ∃ s, pre = .running s ∧ post = .blocked s req ∧ invokes s req := by
  cases step with
  | invoke permits => exact ⟨_, rfl, rfl, permits⟩
  | remote disjoint => exact (disjoint rfl).elim

private theorem blockingStep_stays_blocked
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {s : Local} {req : Inv} {post : ClientPhase Local Inv} {e : ImplEvent P U S Inv Resp H}
    (step : BlockingStep p visibleStep invokes returns (.blocked s req) e post)
    (notExit : ¬ LeavesBlocked p e) :
    post = .blocked s req ∧ e.portOf ≠ some p := by
  cases step with
  | remote disjoint => exact ⟨rfl, disjoint⟩
  | respond _ => exact (notExit rfl).elim
  | stopBlocked => exact (notExit rfl).elim

private theorem blockingStep_stopped
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {post : ClientPhase Local Inv} {e : ImplEvent P U S Inv Resp H}
    (step : BlockingStep p visibleStep invokes returns .stopped e post) :
    post = .stopped := by
  cases step; rfl

theorem waiting_until_exit
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {i boundary : Nat} {req : Inv} (hit : w.get? i = some (.inv p req))
    (_before : i < boundary)
    (noExit : ∀ k event, i < k → k < boundary → w.get? k = some event → ¬ LeavesBlocked p event) :
    ∃ s, run.state i = .running s ∧ invokes s req ∧
      ∀ n, i < n → n ≤ boundary → run.state n = .blocked s req := by
  obtain ⟨s, base, waiting, permitted⟩ := blockingStep_after_invoke (run.occurs i _ hit)
  refine ⟨s, base, permitted, ?_⟩
  intro n after le
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases atI : n = i
    · subst n; exact waiting
    · have inside : i < n := by omega
      have state := ih inside (by omega)
      cases event : w.get? n with
      | none => exact (run.idle n event).trans state
      | some a =>
        have step := run.occurs n a event
        rw [state] at step
        exact (blockingStep_stays_blocked step (noExit n a inside (by omega) event)).1

/-- The original port actions cannot occur in a blocked interval. This
discharges the finite checkpoint's local quietness condition from the wrapper. -/
theorem no_retained_while_waiting
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {i boundary : Nat} {req : Inv} (hit : w.get? i = some (.inv p req))
    (before : i < boundary)
    (noExit : ∀ k event, i < k → k < boundary → w.get? k = some event → ¬ LeavesBlocked p event) :
    ∀ k event, i < k → k < boundary → w.get? k = some event → ¬ event.isRelevantAt p := by
  obtain ⟨s, _, _, waiting⟩ := waiting_until_exit run hit before noExit
  intro k e after inner occurs relevant
  have step := run.occurs k e occurs
  rw [waiting k after inner.le] at step
  have other := (blockingStep_stays_blocked step (noExit k e after inner occurs)).2
  cases e with
  | user q label => exact other (by simp [ImplEvent.portOf, ImplEvent.isRelevantAt] at relevant ⊢; exact relevant)
  | stop q label => exact other (by simp [ImplEvent.portOf, ImplEvent.isRelevantAt] at relevant ⊢; exact relevant)
  | inv => exact relevant
  | resp => exact relevant
  | house => exact relevant

theorem quiet_after_stop
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {i : Nat} {label : S} (stop : w.get? i = some (.stop p label)) :
    ∀ j > i, ∀ e, w.get? j = some e → e.portOf ≠ some p := by
  have afterStop {pre post : ClientPhase Local Inv}
      (s : BlockingStep (H := H) p visibleStep invokes returns pre (.stop p label) post) :
      post = .stopped := by
    cases s with
    | stopRunning => rfl
    | stopBlocked => rfl
    | remote other => exact (other rfl).elim
  have base := afterStop (run.occurs i (.stop p label) stop)
  have stopped : ∀ n ≥ i+1, run.state n = .stopped := by
    intro n hn
    induction hn with
    | refl => exact base
    | @step n _ ih =>
      cases hit : w.get? n with
      | none => exact (run.idle n hit).trans ih
      | some a =>
        have st := run.occurs n a hit
        rw [ih] at st
        exact blockingStep_stopped st
  have mustBeRemote {post : ClientPhase Local Inv} {e : ImplEvent P U S Inv Resp H}
      (step : BlockingStep p visibleStep invokes returns .stopped e post) :
      e.portOf ≠ some p := by
    cases step with
    | remote other => exact other
  intro j later e hit
  have step := run.occurs j e hit
  rw [stopped j later] at step
  exact mustBeRemote step

/-- A second actual invocation requires an earlier response to this port.
A stop cannot be the exit that permitted it to run again. -/
theorem earlier_invocation_returned
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {i j : Nat} {first second : Inv}
    (hi : w.get? i = some (.inv p first)) (hj : w.get? j = some (.inv p second)) (lt : i < j) :
    ∃ k, i < k ∧ k < j ∧ ∃ reply, w.get? k = some (.resp p reply) := by
  classical
  by_contra none
  have noExit : ∀ k e, i < k → k < j → w.get? k = some e → ¬ LeavesBlocked p e := by
    intro k e lo high hit exit
    cases e with
    | resp q reply =>
      have same : q = p := exit
      exact none ⟨k, lo, high, reply, same ▸ hit⟩
    | stop q label =>
      have same : q = p := exit
      exact quiet_after_stop run (same ▸ hit) j high (.inv p second) hj rfl
    | user => exact exit
    | inv => exact exit
    | house => exact exit
  obtain ⟨s, _, _, waiting⟩ := waiting_until_exit run hi lt noExit
  obtain ⟨t, ready, _, _⟩ := blockingStep_after_invoke (run.occurs j _ hj)
  rw [waiting j lt le_rfl] at ready
  contradiction

end BlockingWrapper

section WrapperWindows

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicComposition

variable {P U S Inv Resp H Acc : Type}

def InvokesAt (p : P) : ImplEvent P U S Inv Resp H → Prop
  | .inv q _ => q = p
  | _ => False

def RepliesAt (p : P) (_ : ImplEvent P U S Inv Resp H) : ImplEvent P U S Inv Resp H → Prop
  | .resp q _ => q = p
  | _ => False

theorem wrapper_serial
    {Local : Type} {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w) :
    SerialPort w (InvokesAt p) (RepliesAt p) := by
  constructor
  · intro i j a b before first second callA callB
    have form {e : ImplEvent P U S Inv Resp H} (call : InvokesAt p e) :
        ∃ req, e = .inv p req := by
      cases e <;> simp_all [InvokesAt]
    obtain ⟨req, rfl⟩ := form callA
    obtain ⟨req', rfl⟩ := form callB
    obtain ⟨k, after, prior, reply, response⟩ := earlier_invocation_returned run first second before
    exact ⟨k, after, prior, .resp p reply, response, rfl⟩
  · intro a b call reply
    cases b <;> contradiction

/-- Compile the placement selected by the object into invocation-indexed
records. A boundary ends at the first reply, the first stop, or a finite
prefix of a call that has not taken either transition yet. -/
structure WindowSelection (entries : CallEntries P Acc)
    (w : Word (ImplEvent P U S Inv Resp H)) : Prop where
  origin : ∀ i a k, entries i = some (a,k) → a.invocation = i
  invocation : ∀ i a k, entries i = some (a,k) →
    ∃ req, w.get? i = some (.inv a.access.port req)
  window : ∀ i a k, entries i = some (a,k) → i < k ∧ k ≤ a.boundary
  noEarlyExit : ∀ i a k j event, entries i = some (a,k) →
    i < j → j < a.boundary → w.get? j = some event → ¬ LeavesBlocked a.access.port event

/-- The blocking wrapper, rather than a separate commutation premise,
supplies separation and absence of intervening original client actions. -/
theorem records_of_wrapper
    {Local : P → Type} {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w) :
    RecordedCalls entries w := by
  refine ⟨selected.origin, selected.invocation, selected.window, ?_, ?_⟩
  · intro i j a b x y before first second owner
    by_contra! within
    obtain ⟨req, begin⟩ := selected.invocation i a x first
    obtain ⟨req', next⟩ := selected.invocation j b y second
    have noExitBetween : ∀ k e, i < k → k < a.boundary → w.get? k = some e →
        ¬ LeavesBlocked a.access.port e := fun k e => selected.noEarlyExit i a x k e first
    obtain ⟨s, _, _, waiting⟩ := waiting_until_exit (runs a.access.port) begin
      (by omega) noExitBetween
    have atJ : w.get? j = some (.inv a.access.port req') := owner.symm ▸ next
    obtain ⟨t, ready, _, _⟩ := blockingStep_after_invoke ((runs a.access.port).occurs j _ atJ)
    rw [waiting j before within.le] at ready
    contradiction
  · intro i a k j event entry low high hit
    obtain ⟨req, begin⟩ := selected.invocation i a k entry
    have noExit : ∀ l e, i < l → l < a.boundary → w.get? l = some e →
        ¬ LeavesBlocked a.access.port e := fun l e => selected.noEarlyExit i a k l e entry
    exact no_retained_while_waiting (runs a.access.port) begin (by omega) noExit j event low high hit

/-- A ready local boundary closes every old selected window for a live port.
An earlier matching response could not lie inside its selected blocked window. -/
theorem ready_closes_recorded_windows {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (selected : WindowSelection entries w)
    {p : P} {n : Nat} (ready : ¬ Awaiting w (InvokesAt p) (RepliesAt p) n) :
    PortClosedBelow entries p n := by
  intro i hi a k entry owner
  by_contra! openWindow
  obtain ⟨req, occurrence⟩ := selected.invocation i a k entry
  have call : w.get? i = some (.inv p req) := owner ▸ occurrence
  apply ready
  refine ⟨i, hi, .inv p req, call, rfl, ?_⟩
  rintro j low high ⟨event, seen, matching⟩
  have exits : LeavesBlocked a.access.port event := by
    cases event with
    | resp q reply =>
      have same : q = p := matching
      exact same.trans owner.symm
    | user => exact matching
    | stop => exact False.elim matching
    | inv => exact matching
    | house => exact matching
  exact selected.noEarlyExit i a k j event entry low (Nat.lt_of_lt_of_le high openWindow) seen exits

/-- A live wrapped process that receives replies has arbitrarily late local
checkpoints. Finite prefixes at those checkpoints lift the relocation proof
to its complete projection in a continuing implementation. -/
theorem wrapper_live_port_relocation [DecidableEq P]
    {Local : P → Type} {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (p : P) (present : ∀ i, (w.get? i).isSome)
    (complete : Completes (InvokesAt p) (RepliesAt p) w) :
    (contractWord (recordedSchedule entries (fun a => a.invocation + 1)) w).filter
        (fun a => decide (a.port = p)) =
      (contractWord (recordedSchedule entries (recordedCut entries)) w).filter
        (fun a => decide (a.port = p)) := by
  apply recorded_port_relocation (records_of_wrapper selected runs) p
  intro n
  obtain ⟨k, hk, ready⟩ := ready_unboundedly_often (wrapper_serial (runs p)) complete n
  exact ⟨k, hk, ready_closes_recorded_windows selected ready, fun i _ => present i⟩

/-- All selected windows at a stopped port end no later than the stop.
Calls with no response can still contribute a selected access before it. -/
theorem wrapper_stopped_port_relocation [DecidableEq P]
    {Local : P → Type} {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (p : P) (n : Nat) {label : S} (stop : w.get? n = some (.stop p label)) :
    (contractWord (recordedSchedule entries (fun a => a.invocation + 1)) w).filter
        (fun a => decide (a.port = p)) =
      (contractWord (recordedSchedule entries (recordedCut entries)) w).filter
        (fun a => decide (a.port = p)) := by
  let valid := records_of_wrapper selected runs
  let calls := (recordedCalls entries n).filter fun a => decide (a.access.port = p)
  have present : ∀ j < n, (w.get? j).isSome :=
    fun j hj => w.noHoles hj (by simp [stop])
  have endAtStop {i a k} (entry : entries i = some (a,k)) (same : a.access.port = p) :
      i < n ∧ a.boundary ≤ n := by
    obtain ⟨req, begin⟩ := selected.invocation i a k entry
    have begins : w.get? i = some (.inv p req) := same ▸ begin
    have earlier : i < n := by
      by_contra! late
      rcases Nat.eq_or_lt_of_le late with equal | later
      · subst i; rw [stop] at begins; exact nomatch Option.some.inj begins
      · exact quiet_after_stop (runs p) stop i later (.inv p req) begins rfl
    refine ⟨earlier, ?_⟩
    by_contra! late
    exact selected.noEarlyExit i a k n (.stop p label) entry earlier late stop same.symm
  have member : ∀ a ∈ calls, ∃ i < n, ∃ k, entries i = some (a,k) ∧ a.access.port = p := by
    intro a ha
    obtain ⟨hm, owner⟩ := List.mem_filter.mp ha
    obtain ⟨i, hi, k, entry⟩ := mem_recordedCalls.mp hm
    exact ⟨i, hi, k, entry, of_decide_eq_true owner⟩
  have immediate : ∀ m a, a ∈ recordedCalls entries m →
      a.invocation < a.invocation+1 ∧ a.invocation+1 ≤ a.boundary := by
    intro m a hm
    obtain ⟨i, _, k, entry⟩ := mem_recordedCalls.mp hm
    have interval := valid.window i a k entry
    have origin := valid.origin i a k entry
    omega
  have placed : ∀ m a, a ∈ recordedCalls entries m →
      a.invocation < recordedCut entries a ∧ recordedCut entries a ≤ a.boundary := by
    intro m a hm
    obtain ⟨i, _, k, entry⟩ := mem_recordedCalls.mp hm
    rw [recordedCut_ok valid entry, valid.origin i a k entry]
    exact valid.window i a k entry
  have covers (cut : Call P Acc → Nat)
      (after : ∀ m a, a ∈ recordedCalls entries m → a.invocation < cut a) :
      ∀ k ≤ n, accessProj p (recordedSchedule entries cut k) =
        accessProj p (schedule cut calls k) := by
    intro k hk
    rw [recordedSchedule_through valid cut after hk]
    exact (schedule_filter_owner p cut _ k).symm
  have quiet (cut : Call P Acc → Nat)
      (bound : ∀ m a, a ∈ recordedCalls entries m → cut a ≤ a.boundary)
      (k : Nat) (late : n < k) :
      portProj p (abstractBlock w (recordedSchedule entries cut) k) = [] := by
    have noAccess : accessProj p (recordedSchedule entries cut k) = [] := by
      apply accessProj_nil_of_other
      intro op atK owner
      obtain ⟨a, ha, cutEq, rfl⟩ := mem_schedule atK
      obtain ⟨i, _, s, entry⟩ := mem_recordedCalls.mp ha
      exact Nat.not_lt_of_ge (cutEq ▸ Nat.le_trans (bound k a ha)
        (endAtStop entry owner).2) late
    have noAction : portProj p ((w.get? k).toList.flatMap
        (ImplEvent.toSpecList (Acc := Acc))) = [] := by
      cases hk : w.get? k with
      | none => rfl
      | some e =>
        have remote := quiet_after_stop (runs p) stop k late e hk
        rw [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        apply portProj_toSpecList_eq_nil
        intro relevant
        cases e with
        | user q label => exact remote (by simpa [ImplEvent.portOf, ImplEvent.isRelevantAt] using relevant)
        | stop q label => exact remote (by simpa [ImplEvent.portOf, ImplEvent.isRelevantAt] using relevant)
        | inv => exact relevant
        | resp => exact relevant
        | house => exact relevant
    rw [abstractBlock, portProj_append, portProj_mapAccess, noAccess, noAction]
    rfl
  refine port_word_relocation_terminal w p _ _ n present
    (fun k hk => ⟨quiet _ (fun m a ha => (immediate m a ha).2) k hk,
      quiet _ (fun m a ha => (placed m a ha).2) k hk⟩)
    calls (fun a => a.invocation+1) (recordedCut entries) ((recordedCalls_separate valid n).filter _) ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨i, _, k, entry, owner⟩ := member a ha
    exact (endAtStop entry owner).2
  · intro a ha j hj low high
    obtain ⟨i, _, k, entry, _⟩ := member a ha
    have jj : j < n := by
      have len : (observedPrefix w n).length = n := eventBlocks_length_full w n present
      omega
    have atJ : (observedPrefix w n)[j]? = w.get? j := by
      simpa only [observedPrefix, ite_eq_left jj] using eventBlocks_prefix w n j
    have hit := atJ.symm.trans (List.getElem?_eq_getElem hj)
    exact valid.blocked i a k j _ entry ((valid.origin i a k entry) ▸ low) high hit
  · exact fun a ha => immediate n a (List.mem_filter.mp ha).1
  · exact fun a ha => placed n a (List.mem_filter.mp ha).1
  · exact covers _ (fun m a ha => (immediate m a ha).1)
  · exact covers _ (fun m a ha => (placed m a ha).1)

theorem recorded_index_before_end
    {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (records : RecordedCalls entries w)
    {n i : Nat} {a : Call P Acc} {k : Nat} (terminal : w.get? n = none)
    (entry : entries i = some (a,k)) :
    i < n := by
  obtain ⟨request,seen⟩ := records.invocation i a k entry
  by_contra! late
  rw [w.none_of_le terminal late] at seen
  contradiction

/-- A live port whose responses have all arrived has a final relocation
checkpoint even when the entire implementation word is finite. -/
theorem finished_live_port_relocation [DecidableEq P]
    {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (records : RecordedCalls entries w)
    (selected : WindowSelection entries w) (p : P) (n : Nat)
    (present : ∀ i < n, (w.get? i).isSome) (terminal : w.get? n = none)
    (complete : Completes (InvokesAt p) (RepliesAt p) w) :
    (contractWord (recordedSchedule entries (fun a => a.invocation + 1)) w).filter
        (fun a => decide (a.port = p)) =
      (contractWord (recordedSchedule entries (recordedCut entries)) w).filter
        (fun a => decide (a.port = p)) := by
  let closed := ready_closes_recorded_windows selected (ready_at_finished_word complete n terminal)
  let cert := checkpointOfRecords records p n present closed
  have quiet (cut : Call P Acc → Nat)
      (bounded : ∀ i a k, entries i = some (a,k) → cut a ≤ a.boundary)
      (k : Nat) (late : n < k) :
      portProj p (abstractBlock w (recordedSchedule entries cut) k) = [] := by
    have empty : accessProj p (recordedSchedule entries cut k) = [] := by
      apply accessProj_nil_of_other
      intro op atK owner
      obtain ⟨a,ha,hcut,rfl⟩ := mem_schedule atK
      obtain ⟨i,_,indexed⟩ := List.mem_filterMap.mp ha
      obtain ⟨⟨b,j⟩,entry,rfl⟩ := Option.map_eq_some_iff.mp indexed
      have endBefore := closed i (recorded_index_before_end records terminal entry) b j entry owner
      have equal : cut b = k := hcut
      have cutBefore := bounded i b j entry
      omega
    rw [abstractBlock, portProj_append, portProj_mapAccess, empty, w.none_of_le terminal late.le]
    rfl
  refine port_word_relocation_terminal w p _ _ n present
    (fun k late => ⟨quiet _ ?_ k late, quiet _ ?_ k late⟩) cert.calls cert.sourceCut cert.targetCut
    cert.separate cert.bound cert.blocked cert.legalSource cert.legalTarget cert.sourceCovers cert.targetCovers
  · intro i a j entry
    have origin := records.origin i a j entry
    have interval := records.window i a j entry
    omega
  · intro i a j entry
    rw [recordedCut_ok records entry]
    exact (records.window i a j entry).2

/-- The completed operation and the stop-bounded operation are both covered
by the relocation proof. Global replay follows from the client's
invocation-order witness and the variable's serialization-order witness. -/
theorem wrapper_stream_substitution [DecidableEq P]
    {X : Type} [DecidableEq X] {Local : P → Type} {Cell : X → Type}
    {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (portCases : ∀ p, Completes (InvokesAt p) (RepliesAt p) w ∨
      ∃ n label, w.get? n = some (.stop p label))
    (address : Acc → X)
    (clientStep : (p : P) → Local p → SpecEvent P U S Acc → Local p → Prop)
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (init : (i : P ⊕ X) → Coordinate Local Cell i)
    (ports : ∀ p, WordReplay (clientStep p) (init (.inl p))
      ((contractWord (recordedSchedule entries (fun a => a.invocation+1)) w).filter
        fun a => decide (a.port = p)))
    (cells : ∀ x, WordReplay (cellStep x) (init (.inr x))
      ((contractWord (recordedSchedule entries (recordedCut entries)) w).filter
        fun e => participates address e (.inr x))) :
    Nonempty (WordReplay (jointStep (participates address) (coordinateStep clientStep cellStep))
      init (contractWord (recordedSchedule entries (recordedCut entries)) w)) ∧
    (contractWord (recordedSchedule entries (recordedCut entries)) w).filterMap SpecEvent.toExtern =
      w.filterMap ImplEvent.toExtern := by
  apply stream_substitution_of_local_runs address _ w clientStep cellStep init _ cells
  intro p
  have same := match portCases p with
    | Or.inl complete => by
      rcases word_extent w with infinite | ⟨n,finite,terminal⟩
      · exact wrapper_live_port_relocation selected runs p infinite complete
      · exact finished_live_port_relocation (records_of_wrapper selected runs)
          selected p n finite terminal complete
    | Or.inr ⟨n, _, stop⟩ => wrapper_stopped_port_relocation selected runs p n stop
  exact same ▸ ports p

/-- Original client-internal actions survive contraction for replay but
are removed when reading the external observer. -/
def userAndStops {User LocalAction : Type} :
    ExternEvent P (User ⊕ LocalAction) S → Option (ExternEvent P User S)
  | .user p (.inl a) => some (.user p a)
  | .user _ (.inr _) => none
  | .stop p reason => some (.stop p reason)

theorem wrapper_contract_user_and_stops {User LocalAction : Type}
    (cuts : CutSchedule P Acc) (w : Word (ImplEvent P (User ⊕ LocalAction) S Inv Resp H)) :
    ((contractWord cuts w).filterMap SpecEvent.toExtern).filterMap
      (userAndStops (LocalAction := LocalAction)) =
    (w.filterMap ImplEvent.toExtern).filterMap userAndStops := by
  rw [contractWord_preserves_external]

end WrapperWindows

section ActIndex

open DistributedAlgorithms.IOA

/-- Every event in a block occurs at its offset in the full word, including
when individual blocks or a suffix of the blocks are empty. -/
theorem flattenBlocks_occurrence {Ev : Type} (blocks : Nat → List Ev)
    {k : Nat} {a : Ev} (ha : a ∈ blocks k) :
    ∃ i, Word.blockOffset blocks k ≤ i ∧ (flattenBlocks blocks).get? i = some a := by
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp ha
  refine ⟨Word.blockOffset blocks k + j, Nat.le_add_right _ _, ?_⟩
  apply (Word.chainUnion_get?_iff _ (blockPrefixes_increasing blocks) _ a).mpr
  refine ⟨k+1, ?_⟩
  change (Word.blockPrefix blocks (k+1))[Word.blockOffset blocks k + j]? = some a
  rw [Word.blockPrefix_getElem?_block, atJ]

/-- Once a finite output prefix has appeared, any event in a later block is
at or beyond it. This remains true when the output word is finite. -/
theorem later_blocks_have_late_events {Ev : Type} (blocks : Nat → List Ev) (bound : Nat) :
    ∃ stage, ∀ k ≥ stage, ∀ a ∈ blocks k,
      ∃ i ≥ bound, (flattenBlocks blocks).get? i = some a := by
  let word := flattenBlocks blocks
  have absorb (n : Nat) : ∃ stage, ∀ i < n, ∀ a,
      word.get? i = some a → (Word.ofList (Word.blockPrefix blocks stage)).get? i = some a := by
    induction n with
    | zero => exact ⟨0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ n ih =>
      obtain ⟨old, settled⟩ := ih
      cases hit : word.get? n with
      | none =>
        refine ⟨old, ?_⟩
        intro i hi a atI
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with equal | lower
        · subst i; rw [hit] at atI; contradiction
        · exact settled i lower a atI
      | some e =>
        obtain ⟨new, settledNew⟩ :=
          (Word.chainUnion_get?_iff _ (blockPrefixes_increasing blocks) n e).mp hit
        refine ⟨max old new, ?_⟩
        intro i hi a atI
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with equal | lower
        · subst i
          have eq : e = a := Option.some.inj (hit.symm.trans atI)
          subst a
          exact blockPrefixes_increasing blocks (Nat.le_max_right _ _) settledNew
        · exact blockPrefixes_increasing blocks (Nat.le_max_left _ _) (settled i lower a atI)
  obtain ⟨stage, absorbed⟩ := absorb bound
  refine ⟨stage, ?_⟩
  intro k hk a ha
  obtain ⟨i, off, occurrence⟩ := flattenBlocks_occurrence blocks ha
  refine ⟨i, ?_, occurrence⟩
  by_contra! short
  have seen := absorbed i short a occurrence
  change (Word.blockPrefix blocks stage)[i]? = some a at seen
  have inside := (List.getElem?_eq_some_iff.mp seen).1
  rw [Word.blockPrefix_length] at inside
  exact Nat.not_lt_of_ge (Nat.le_trans (Word.blockOffset_mono blocks hk) off) inside

theorem selected_access_in_block {P U S Inv Resp H Acc : Type}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w) {i a k} (entry : entries i = some (a,k)) :
    SpecEvent.ofAccess a.access ∈ abstractBlock w (recordedSchedule entries (recordedCut entries)) k := by
  have age := (valid.window i a k entry).1
  have aRecorded : a ∈ recordedCalls entries k := mem_recordedCalls.mpr ⟨i, age, k, entry⟩
  have occurs : a.access ∈ schedule (recordedCut entries) (recordedCalls entries k) k := by
    have cutEq := recordedCut_ok valid entry
    generalize recordedCalls entries k = xs at aRecorded
    induction xs with
    | nil => cases aRecorded
    | cons b tail ih =>
      rcases List.mem_cons.mp aRecorded with rfl | rest
      · simp [schedule, addAccessAt, cutEq]
      · have ht := ih rest
        unfold schedule addAccessAt
        split
        · exact List.mem_cons_of_mem _ ht
        · exact ht
  exact List.mem_append_left _ (List.mem_map_of_mem occurs)

/-- Eventual task silence in the contracted word rules out later selected
invocations of that task. The proof uses each actual access occurrence in
its serialization block. It applies to finite contracted words, too. -/
theorem no_late_selected_calls {P U S Inv Resp H Acc : Type}
    (entries : CallEntries P Acc) (w : Word (ImplEvent P U S Inv Resp H))
    (valid : RecordedCalls entries w) (isTask : SpecEvent P U S Acc → Prop)
    (bound : Nat) (silent : ∀ i ≥ bound, ∀ e,
      (contractWord (recordedSchedule entries (recordedCut entries)) w).get? i = some e →
      ¬ isTask e) :
    ∃ start, ∀ i ≥ start, ∀ a k, entries i = some (a,k) → ¬ isTask (SpecEvent.ofAccess a.access) := by
  let blocks := abstractBlock w (recordedSchedule entries (recordedCut entries))
  obtain ⟨start, next⟩ := later_blocks_have_late_events blocks bound
  refine ⟨start, ?_⟩
  intro i hi a k entry task
  have age := (valid.window i a k entry).1
  have seen : SpecEvent.ofAccess a.access ∈ blocks k := selected_access_in_block valid entry
  obtain ⟨j, later, actual⟩ := next k (Nat.le_trans hi age.le) _ seen
  exact silent j later _ actual task

end ActIndex

section WrapperTaskAlignment

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Si Sa : Type}

/-- For a wrapped process, task occurrences are its retained client actions
and its invocations. Every selected invocation gives an actual original
access. This constructs the two event-side task alignment laws. -/
noncomputable def wrapperTaskAlignment
    {implementation : Automaton Si (ImplEvent P U S Inv Resp H)}
    {original : Automaton Sa (SpecEvent P U S Acc)}
    (source : Path Si (ImplEvent P U S Inv Resp H))
    (target : Path Sa (SpecEvent P U S Acc))
    (sourceTasks : TaskPartition implementation) (targetTasks : TaskPartition original)
    (c : sourceTasks.Task) (d : targetTasks.Task)
    (entries : CallEntries P Acc) (p : P)
    (valid : RecordedCalls entries source.actions)
    (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (targetWord : target.actions = contractWord chosen source.actions)
    (visibleMember : ∀ u, sourceTasks.member c (.user p u) → targetTasks.member d (.user p u))
    (accessMember : ∀ a, a.port = p → targetTasks.member d (SpecEvent.ofAccess a))
    (sourceMember : ∀ e, sourceTasks.member c e →
      (∃ u, e = .user p u) ∨ (∃ req, e = .inv p req))
    (selected : ∀ i req, source.actions.get? i = some (.inv p req) →
      ∃ a k, entries i = some (a,k))
    (readyEnabled : ∀ bound, (∀ n ≥ bound, targetTasks.Enabled d (target.stateAt n)) →
      ∃ begin, ∀ m ≥ begin, ¬ Awaiting source.actions (InvokesAt p) (RepliesAt p) m →
        sourceTasks.Enabled c (source.stateAt m)) :
    TaskAlignment source target sourceTasks targetTasks c d source.actions (InvokesAt p) (RepliesAt p) := by
  let blocks := abstractBlock source.actions chosen
  have placed {i a k} (entry : entries i = some (a,k)) :
      SpecEvent.ofAccess a.access ∈ blocks k := by
    have perm : (blocks k).Perm
        (abstractBlock source.actions (recordedSchedule entries (recordedCut entries)) k) :=
      ((sameCalls k).map SpecEvent.ofAccess).append_right _
    exact perm.mem_iff.mpr (selected_access_in_block valid entry)
  have accessOwner {i req a k} (atI : source.actions.get? i = some (.inv p req))
      (entry : entries i = some (a,k)) : a.access.port = p := by
    obtain ⟨otherReq, otherHit⟩ := valid.invocation i a k entry
    exact (ImplEvent.inv.inj (Option.some.inj (otherHit.symm.trans atI))).1
  have targetOccurs {i e} (hit : (flattenBlocks blocks).get? i = some e)
      (mem : targetTasks.member d e) : target.TaskOccurs targetTasks d i := by
    have same : target.actions.get? i = some e := by rw [targetWord]; exact hit
    rw [Path.actions_get?] at same
    obtain ⟨⟨_, s⟩, seen, eq⟩ := Option.map_eq_some_iff.mp same
    cases eq
    exact ⟨_, s, seen, mem⟩
  refine ⟨id, fun _ _ le => le, ?_, ?_, ?_, readyEnabled⟩
  · intro j a _
    exact ⟨j+1, Nat.lt_succ_self _⟩
  · intro bound
    obtain ⟨begin, late⟩ := later_blocks_have_late_events blocks bound
    refine ⟨begin, ?_⟩
    rintro i hi ⟨e, t, occurrence, member⟩
    have seen : source.actions.get? i = some e := by
      rw [Path.actions_get?, occurrence]; rfl
    rcases sourceMember e member with ⟨u, rfl⟩ | ⟨req, rfl⟩
    · have kept : SpecEvent.user p u ∈ blocks i := by
        simp [blocks, abstractBlock, seen, ImplEvent.toSpecList]
      obtain ⟨j, hj, hit⟩ := late i hi _ kept
      exact ⟨j, hj, targetOccurs hit (visibleMember u member)⟩
    · obtain ⟨a, k, entry⟩ := selected i req seen
      have legal := (valid.window i a k entry).1
      obtain ⟨j, hj, hit⟩ := late k (Nat.le_trans hi legal.le) _ (placed entry)
      exact ⟨j, hj, targetOccurs hit (accessMember a.access (accessOwner seen entry))⟩
  · intro bound silent
    obtain ⟨start, late⟩ := later_blocks_have_late_events blocks bound
    refine ⟨start, ?_⟩
    intro i hi e hit invocation
    cases e with
    | inv q req =>
      have owner : q = p := invocation
      subst q
      obtain ⟨a,k,entry⟩ := selected i req hit
      have before := (valid.window i a k entry).1
      obtain ⟨j,after,atJ⟩ := late k (Nat.le_trans hi before.le) _ (placed entry)
      exact silent j after (targetOccurs atJ (accessMember a.access (accessOwner hit entry)))
    | user => exact invocation
    | stop => exact invocation
    | resp => exact invocation
    | house => exact invocation

end WrapperTaskAlignment

section WrapperStateBridge

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Local : Type}

private theorem blockingStep_to_blocked
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {before : ClientPhase Local Inv} {s : Local} {req : Inv}
    {e : ImplEvent P U S Inv Resp H}
    (step : BlockingStep p visible invokes returns before e (.blocked s req)) :
    e = .inv p req ∨ (before = .blocked s req ∧ e.portOf ≠ some p) := by
  cases step with
  | remote other => exact Or.inr ⟨rfl, other⟩
  | invoke _ => exact Or.inl rfl

theorem blocked_has_pending_call
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    (n : Nat) {s : Local} {req : Inv} (blocked : run.state n = .blocked s req) :
    Awaiting w (InvokesAt p) (RepliesAt p) n := by
  induction n with
  | zero =>
    rw [run.start] at blocked
    contradiction
  | succ n ih =>
    have carry (old : Awaiting w (InvokesAt p) (RepliesAt p) n)
        (noReply : ∀ e, ¬ ResponseAt w (RepliesAt p) e n) :
        Awaiting w (InvokesAt p) (RepliesAt p) (n+1) := by
      obtain ⟨i, hi, a, hit, inv, outstanding⟩ := old
      refine ⟨i, Nat.lt_succ_of_lt hi, a, hit, inv, ?_⟩
      intro j after before
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ before) with eq | lt
      · exact eq ▸ noReply a
      · exact outstanding j after lt
    cases atN : w.get? n with
    | none =>
      have previous : run.state n = .blocked s req :=
        (run.idle n atN).symm.trans blocked
      refine carry (ih previous) ?_
      rintro a ⟨reply, seen, _⟩
      rw [atN] at seen
      contradiction
    | some e =>
      have step := run.occurs n e atN
      rw [blocked] at step
      rcases blockingStep_to_blocked step with incoming | ⟨previous, remote⟩
      · subst e
        exact ⟨n, Nat.lt_succ_self _, .inv p req, atN, rfl,
          fun j after before => (Nat.not_lt_of_ge (Nat.le_of_lt_succ before) after).elim⟩
      · refine carry (ih previous) ?_
        rintro a ⟨reply, seen, matchesReply⟩
        have eq : e = reply := Option.some.inj (atN.symm.trans seen)
        subst reply
        cases e with
        | resp q label =>
          have own : q = p := matchesReply
          exact remote (by simp [ImplEvent.portOf, own])
        | user => exact matchesReply
        | stop => exact matchesReply
        | house => exact matchesReply
        | inv => exact matchesReply

private theorem blockingStep_to_stop
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {before : ClientPhase Local Inv} {e : ImplEvent P U S Inv Resp H}
    (step : BlockingStep p visible invokes returns before e .stopped) :
    before = .stopped ∨ ∃ label, e = .stop p label := by
  cases step with
  | remote _ => exact Or.inl rfl
  | stopRunning => exact Or.inr ⟨_, rfl⟩
  | stopBlocked => exact Or.inr ⟨_, rfl⟩

theorem stopped_has_stop_event
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    (n : Nat) (stopped : run.state n = .stopped) :
    ∃ k < n, ∃ label, w.get? k = some (.stop p label) := by
  induction n with
  | zero => rw [run.start] at stopped; contradiction
  | succ n ih =>
    have old (h : run.state n = .stopped) : ∃ k < n+1, ∃ label, w.get? k = some (.stop p label) := by
      obtain ⟨k, before, label, stop⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt before, label, stop⟩
    cases atN : w.get? n with
    | none => exact old ((run.idle n atN).symm.trans stopped)
    | some e =>
      have step := run.occurs n e atN
      rw [stopped] at step
      rcases blockingStep_to_stop step with previous | ⟨label, stoppedHere⟩
      · exact old previous
      · exact ⟨n, Nat.lt_succ_self _, label, stoppedHere ▸ atN⟩

/-- A live wrapped process with no outstanding request is in a running
state. In particular, an object-induced block cannot explain disabledness
at such a ready boundary. -/
theorem running_at_ready_live_boundary
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    (n : Nat) (live : ∀ k label, w.get? k ≠ some (.stop p label))
    (ready : ¬ Awaiting w (InvokesAt p) (RepliesAt p) n) :
    ∃ s, run.state n = .running s := by
  cases state : run.state n with
  | running s => exact ⟨s, rfl⟩
  | blocked s req => exact (ready (blocked_has_pending_call run n state)).elim
  | stopped =>
    obtain ⟨k, _, label, seen⟩ := stopped_has_stop_event run n state
    exact (live k label seen).elim

end WrapperStateBridge

section PlacementWindows

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc : Type}

/-- An object supplies the selected operation and its cut. Only selected
operations, including pending operations that take effect, have an entry. -/
abbrev SelectedCuts (P Acc : Type) := Nat → Option (Access P Acc × Nat)

def ClientExit (w : Word (ImplEvent P U S Inv Resp H)) (p : P) (i j : Nat) : Prop :=
  i < j ∧ ∃ event, w.get? j = some event ∧ LeavesBlocked p event

noncomputable def windowEnd (w : Word (ImplEvent P U S Inv Resp H))
    (p : P) (i cut : Nat) : Nat := by
  classical
  exact if h : ∃ j, ClientExit w p i j then Nat.find h else cut

/-- Exactly the cut constraints from an atomic witness, expressed at the
ambient positions of the chosen operations. -/
structure PlacementWindows (seeds : SelectedCuts P Acc)
    (w : Word (ImplEvent P U S Inv Resp H)) : Prop where
  source : ∀ i access k, seeds i = some (access,k) →
    ∃ req, w.get? i = some (.inv access.port req)
  afterCall : ∀ i access k, seeds i = some (access,k) → i < k
  beforeExit : ∀ i access k, seeds i = some (access,k) →
    ∀ j < k, ¬ ClientExit w access.port i j

/-- Pick the first exit after this invocation. For a call with no exit, its
serialization cut itself suffices for the selected window. -/
noncomputable def windowsFromPlacement (seeds : SelectedCuts P Acc)
    (w : Word (ImplEvent P U S Inv Resp H)) : CallEntries P Acc :=
  fun i => (seeds i).map fun (access, cut) => (⟨access, i, windowEnd w access.port i cut⟩, cut)

/-- The stop-aware placement constraints imply the log's blocked-window
conditions. No caller-supplied endpoint is necessary. -/
theorem windowsFromPlacement_valid {seeds : SelectedCuts P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (placed : PlacementWindows seeds w) :
    WindowSelection (windowsFromPlacement seeds w) w := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a k entry
    obtain ⟨⟨access, cut⟩, hit, eq⟩ := Option.map_eq_some_iff.mp entry
    cases eq
    rfl
  · intro i a k entry
    obtain ⟨⟨access, cut⟩, hit, eq⟩ := Option.map_eq_some_iff.mp entry
    cases eq
    exact placed.source i access _ hit
  · intro i a k entry
    obtain ⟨⟨access, cut⟩, hit, eq⟩ := Option.map_eq_some_iff.mp entry
    cases eq
    refine ⟨placed.afterCall i access _ hit, ?_⟩
    unfold windowEnd
    split
    next existsExit =>
      apply Nat.le_of_not_gt
      intro before
      exact placed.beforeExit i access _ hit _ before (Nat.find_spec existsExit)
    next => exact Nat.le_refl _
  · intro i a k j event entry after before occurrence exit
    obtain ⟨⟨access, cut⟩, hit, eq⟩ := Option.map_eq_some_iff.mp entry
    cases eq
    have ends : ClientExit w access.port i j := ⟨after, event, occurrence, exit⟩
    unfold windowEnd at before
    split at before
    next existsExit => exact Nat.not_lt_of_ge (Nat.find_min' existsExit ends) before
    next noExit => exact noExit ⟨j, ends⟩

end PlacementWindows

section SparseTransitions

open DistributedAlgorithms.IOA

variable {St Ev : Type}

/-- Clock ticks with no emitted transition leave the state alone. A present
transition has the state of the next tick as its poststate. -/
noncomputable def sparseTransitionPath
    (state : Nat → St) (emit : Nat → Option Ev) : Path St Ev :=
  ⟨state 0, (Word.ofStream fun n => (emit n).map fun a => (a,state (n+1))).filterMap id⟩

theorem sparseTransitionPath_stateAt
    (state : Nat → St) (emit : Nat → Option Ev)
    (silent : ∀ n, emit n = none → state (n+1) = state n) (n : Nat) :
    (sparseTransitionPath state emit).stateAt (Word.rank (fun j => (emit j).isSome) n) =
      state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases occurrence : emit n with
    | none =>
      rw [Word.rank]
      simp only [occurrence, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih.trans (silent n occurrence).symm
    | some a =>
      have hit : (sparseTransitionPath state emit).events.get?
          (Word.rank (fun j => (emit j).isSome) n) = some (a, state (n+1)) := by
        let expanded := Word.ofStream fun j => (emit j).map fun b => (b,state (j+1))
        have rankEq : expanded.count id n = Word.rank (fun j => (emit j).isSome) n := by
          unfold Word.count
          congr 1
          funext j
          simp [expanded, Word.ofStream]
        rw [← rankEq]
        change (expanded.filterMap id).get? (expanded.count id n) = _
        exact Word.filterMap_at_count expanded id (by simp [expanded, Word.ofStream, occurrence])
      rw [Word.rank]
      simp only [occurrence, Option.isSome_some, ite_true, Path.stateAt, hit]

theorem sparseTransitionPath_actions (state : Nat → St) (emit : Nat → Option Ev) :
    (sparseTransitionPath state emit).actions =
      flattenBlocks (fun n => (emit n).toList) := by
  unfold Path.actions sparseTransitionPath
  rw [Word.filterMap_filterMap]
  -- The full padded stream contains one optional letter per tick.
  have flat : flattenBlocks (fun n => (emit n).toList) =
      (Word.ofStream emit).filterMap id := by
    rw [← flattenBlocks_events (Word.ofStream emit), flattenBlocks_filterMap]
    congr 1
  rw [flat]
  apply Word.ext
  funext k
  apply Option.ext
  intro a
  rw [Word.filterMap_get?_iff, Word.filterMap_get?_iff]
  let expanded := Word.ofStream fun j => (emit j).map fun b => (b,state (j+1))
  have rankEq (n : Nat) : expanded.count (fun e => (id e).bind fun x => some x.1) n =
      (Word.ofStream emit).count id n := by
    unfold Word.count
    congr 1
    funext j
    cases h : emit j <;> simp [expanded, Word.ofStream, h]
  constructor
  · rintro ⟨j, rank, hit⟩
    refine ⟨j, ?_, ?_⟩
    · exact (rankEq j).symm.trans rank
    · change (emit j) = some a
      cases h : emit j <;> simp [Word.ofStream, h] at hit ⊢
      exact hit
  · rintro ⟨j, rank, hit⟩
    refine ⟨j, (rankEq j).trans rank, ?_⟩
    change emit j = some a at hit
    simp [Word.ofStream, hit]

/-- Assemble an actual replay from legal local nonempty blocks and
stuttering empty blocks. The construction also yields its clock-state law. -/
noncomputable def sparseReplay
    (step : St → Ev → St → Prop) (state : Nat → St) (emit : Nat → Option Ev)
    (silent : ∀ n, emit n = none → state (n+1) = state n)
    (valid : ∀ n a, emit n = some a → step (state n) a (state (n+1))) :
    WordReplay step (state 0) (flattenBlocks fun n => (emit n).toList) := by
  let path := sparseTransitionPath state emit
  have words : path.actions = flattenBlocks (fun n => (emit n).toList) :=
    sparseTransitionPath_actions state emit
  refine ⟨path.stateAt, rfl, ?_, ?_⟩
  · intro k a hit
    have seen : path.actions.get? k = some a := by rwa [words]
    rw [Path.actions_get?] at seen
    obtain ⟨⟨letter, next⟩, event, eq⟩ := Option.map_eq_some_iff.mp seen
    change letter = a at eq
    subst letter
    let expanded := Word.ofStream fun j => (emit j).map fun b => (b,state (j+1))
    obtain ⟨n, rank, preimage⟩ := (Word.filterMap_get?_iff expanded id k _).mp event
    have same : expanded.count id n = Word.rank (fun j => (emit j).isSome) n := by
      unfold Word.count
      congr 1
      funext j
      simp [expanded, Word.ofStream]
    obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.mp (show
      (emit n).map (fun e => (e,state (n+1))) = some (a,next) by simpa [expanded, Word.ofStream] using preimage)
    obtain ⟨rfl, post⟩ := Prod.mk.inj eq
    have atK : k = Word.rank (fun j => (emit j).isSome) n := rank.symm.trans same
    have clock := sparseTransitionPath_stateAt state emit silent n
    rw [Path.stateAt, event, ← post]
    have stateEarlier : path.stateAt k = state n := atK ▸ clock
    rw [stateEarlier]
    exact valid n _ he
  · intro n empty
    have absent : path.events.get? n = none := by
      have noAction : path.actions.get? n = none := by rwa [words]
      rw [Path.actions_get?] at noAction
      cases someEvent : path.events.get? n <;> simp_all
    simp [Path.stateAt, absent]

end SparseTransitions

section ImmediateClientClock

open DistributedAlgorithms.IOA
variable {Ev : Type}

/-- Move each access from just before the next tick to just after its
own invocation. These block layouts have the same complete word. -/
theorem flatten_shift_after (ordinary access : Nat → List Ev) :
    flattenBlocks (fun n => (match n with | 0 => [] | k+1 => access k) ++ ordinary n) =
      flattenBlocks (fun n => ordinary n ++ access n) := by
  let left := fun n => (match n with | 0 => [] | k+1 => access k) ++ ordinary n
  let right := fun n => ordinary n ++ access n
  -- Each prefix of either layout is a prefix of a stage of the other.
  have adjusted (n : Nat) :
      Word.blockPrefix right (n+1) = Word.blockPrefix left (n+1) ++ access n := by
    induction n with
    | zero => simp [left, right]
    | succ n ih =>
      rw [Word.blockPrefix_succ right (n+1), Word.blockPrefix_succ left (n+1), ih]
      simp [left, right, List.append_assoc]
  apply le_antisymm
  · intro k a hit
    obtain ⟨stage, seen⟩ := (Word.chainUnion_get?_iff _ (blockPrefixes_increasing left) _ _).mp hit
    apply (Word.chainUnion_get?_iff _ (blockPrefixes_increasing right) _ _).mpr
    use stage
    cases stage with
    | zero => exact seen
    | succ n =>
      exact ((Word.ofList_le_ofList_iff ..).mpr ⟨access n, (adjusted n).symm⟩) seen
  · intro k a hit
    obtain ⟨stage, seen⟩ := (Word.chainUnion_get?_iff _ (blockPrefixes_increasing right) _ _).mp hit
    apply (Word.chainUnion_get?_iff _ (blockPrefixes_increasing left) _ _).mpr
    cases stage with
    | zero => exact ⟨0, seen⟩
    | succ n =>
      refine ⟨n+2, ?_⟩
      have append : Word.blockPrefix left (n+2) =
          Word.blockPrefix right (n+1) ++ ordinary (n+1) := by
        rw [Word.blockPrefix_succ left (n+1), adjusted n]
        simp [left, List.append_assoc]
      exact ((Word.ofList_le_ofList_iff ..).mpr ⟨ordinary (n+1), append.symm⟩) seen

end ImmediateClientClock

section PreparedClient

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Local : Type}

inductive OriginalPhase (Local : Type) where
  | active (s : Local)
  | stopped

structure Continuation (Acc Local : Type) where
  op : Acc
  next : Local

inductive PreparedPhase (Local Inv Acc : Type) where
  | running (s : Local)
  | blocked (saved : Local) (request : Inv) (pick : Option (Continuation Acc Local))
  | stopped

def PreparedPhase.erase : PreparedPhase Local Inv Acc → ClientPhase Local Inv
  | .running s => .running s
  | .blocked saved request _ => .blocked saved request
  | .stopped => .stopped

def PreparedPhase.original : PreparedPhase Local Inv Acc → OriginalPhase Local
  | .running s => .active s
  | .blocked s _ pick => .active ((pick.map Continuation.next).getD s)
  | .stopped => .stopped

inductive OriginalClientStep (p : P)
    (visible : Local → U → Local → Prop) (access : Local → Acc → Local → Prop) :
    OriginalPhase Local → SpecEvent P U S Acc → OriginalPhase Local → Prop
  | visible {s t u} (legal : visible s u t) :
      OriginalClientStep p visible access (.active s) (.user p u) (.active t)
  | access {s t op} (legal : access s op t) :
      OriginalClientStep p visible access (.active s) (.access p op) (.active t)
  | stop {s label} :
      OriginalClientStep p visible access (.active s) (.stop p label) .stopped

abbrev PreparedEvent (P U S Inv Resp H Acc Local : Type) :=
  ImplEvent P U S Inv Resp H × Option (Continuation Acc Local)

/-- Attach the selected legal original continuation at the invocation.
The physical process applies it upon its actual response. An interrupted
call may have no selected access, or may leave its selected continuation
unapplied by the physical process. -/
inductive PreparedStep (p : P)
    (visible : Local → U → Local → Prop) (invokes : Local → Inv → Prop)
    (returns : Local → Inv → Resp → Local → Prop) (access : Local → Acc → Local → Prop)
    (result : Acc → Resp) :
    PreparedPhase Local Inv Acc → PreparedEvent P U S Inv Resp H Acc Local →
      PreparedPhase Local Inv Acc → Prop
  | remote {s e} (other : e.portOf ≠ some p) :
      PreparedStep p visible invokes returns access result s (e,none) s
  | visible {s t u} (legal : visible s u t) :
      PreparedStep p visible invokes returns access result (.running s)
        (.user p u,none) (.running t)
  | invoke {s req pick} (legal : invokes s req)
      (originalAccess : ∀ c, pick = some c → access s c.op c.next) :
      PreparedStep p visible invokes returns access result (.running s)
        (.inv p req,pick) (.blocked s req pick)
  | respond {s req cont} (legal : returns s req (result cont.op) cont.next) :
      PreparedStep p visible invokes returns access result (.blocked s req (some cont))
        (.resp p (result cont.op),none) (.running cont.next)
  | stopRunning {s label} :
      PreparedStep p visible invokes returns access result (.running s) (.stop p label,none) .stopped
  | stopBlocked {s req pick label} :
      PreparedStep p visible invokes returns access result (.blocked s req pick) (.stop p label,none) .stopped

def clientOriginalAction [DecidableEq P] (p : P) :
    PreparedEvent P U S Inv Resp H Acc Local → Option (SpecEvent P U S Acc)
  | (.user q u,_) => if q = p then some (.user p u) else none
  | (.inv q _,pick) => if q = p then pick.map (fun c => .access p c.op) else none
  | (.stop q label,_) => if q = p then some (.stop p label) else none
  | _ => none

theorem PreparedStep.erased {p : P}
    {visible : Local → U → Local → Prop} {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop} {access : Local → Acc → Local → Prop}
    {result : Acc → Resp} {s t : PreparedPhase Local Inv Acc}
    {event : PreparedEvent P U S Inv Resp H Acc Local}
    (step : PreparedStep p visible invokes returns access result s event t) :
    BlockingStep p visible invokes returns s.erase event.1 t.erase := by
  cases step with
  | remote other => exact BlockingStep.remote other
  | visible legal => exact BlockingStep.visible legal
  | invoke permitted _ => exact BlockingStep.invoke permitted
  | respond legal => exact BlockingStep.respond legal
  | stopRunning => exact BlockingStep.stopRunning
  | stopBlocked => exact BlockingStep.stopBlocked

theorem PreparedStep.original_transition [DecidableEq P] {p : P}
    {visible : Local → U → Local → Prop} {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop} {access : Local → Acc → Local → Prop}
    {result : Acc → Resp} {s t : PreparedPhase Local Inv Acc}
    {event : PreparedEvent P U S Inv Resp H Acc Local}
    (step : PreparedStep p visible invokes returns access result s event t) :
    match clientOriginalAction p event with
    | none => t.original = s.original
    | some a => OriginalClientStep p visible access s.original a t.original := by
  cases step with
  | remote other =>
    rename_i state e
    have quiet : clientOriginalAction p ((e, none) : PreparedEvent P U S Inv Resp H Acc Local) = none := by
      cases e <;> simp_all [clientOriginalAction, ImplEvent.portOf]
    rw [quiet]
  | visible legal =>
    simpa [clientOriginalAction, PreparedPhase.original] using
      OriginalClientStep.visible (p := p) (access := access) legal
  | invoke _ legal =>
    rename_i saved req pick permitted
    cases h : pick with
    | none => simp [clientOriginalAction, PreparedPhase.original]
    | some c =>
      simpa [clientOriginalAction, PreparedPhase.original] using
        OriginalClientStep.access (p := p) (visible := visible) (legal c h)
  | respond _ => rfl
  | stopRunning =>
    simpa [clientOriginalAction, PreparedPhase.original] using
      (OriginalClientStep.stop (p := p) (visible := visible) (access := access))
  | stopBlocked =>
    simpa [clientOriginalAction, PreparedPhase.original] using
      (OriginalClientStep.stop (p := p) (visible := visible) (access := access))

def annotatedWord {Ev Tag : Type} (w : Word Ev) (tag : Nat → Tag) : Word (Ev × Tag) where
  get? n := (w.get? n).map fun e => (e,tag n)
  noHoles := by simp only [Option.isSome_map]; exact w.noHoles

def clientEmit [DecidableEq P] (w : Word (ImplEvent P U S Inv Resp H))
    (p : P) (plan : Nat → Option (Continuation Acc Local)) (n : Nat) :
    Option (SpecEvent P U S Acc) :=
  (w.get? n).bind fun e => clientOriginalAction p (e,plan n)

/-- An annotated blocking run yields an original client replay at the
immediate invocation cuts, including selected pending effects. -/
noncomputable def preparedOriginalReplay [DecidableEq P]
    {p : P} {visible : Local → U → Local → Prop} {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop} {access : Local → Acc → Local → Prop}
    {result : Acc → Resp} {initial : Local}
    {w : Word (ImplEvent P U S Inv Resp H)} {plan : Nat → Option (Continuation Acc Local)}
    (run : WordReplay (PreparedStep p visible invokes returns access result) (.running initial)
      (annotatedWord w plan)) :
    WordReplay (OriginalClientStep (S := S) p visible access) (.active initial)
      (flattenBlocks fun n => (clientEmit w p plan n).toList) := by
  let state := fun n => (run.state n).original
  let emit := clientEmit w p plan
  have advance (n : Nat) :
      match emit n with
      | none => state (n+1) = state n
      | some a => OriginalClientStep p visible access (state n) a (state (n+1)) := by
    cases atN : w.get? n with
    | none =>
      have absent : (annotatedWord w plan).get? n = none := by simp [annotatedWord, atN]
      have hold := run.idle n absent
      simp [emit, clientEmit, atN, state, hold]
    | some a =>
      have atTick : (annotatedWord w plan).get? n = some (a,plan n) := by simp [annotatedWord, atN]
      simpa [state, emit, clientEmit, atN] using
        (run.occurs n (a,plan n) atTick).original_transition
  have sparse := sparseReplay (OriginalClientStep p visible access) state emit
    (fun n h => by simpa only [h] using advance n)
    (fun n a h => by simpa only [h] using advance n)
  have start : state 0 = OriginalPhase.active initial := congrArg PreparedPhase.original run.start
  exact ⟨sparse.state, sparse.start.trans start, sparse.occurs, sparse.idle⟩

end PreparedClient

section RecordedClientClock

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Local : Type}

private theorem schedule_immediate_step {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (valid : RecordedCalls entries w) (n : Nat) :
    recordedSchedule entries (fun a => a.invocation + 1) (n+1) =
      ((entries n).map fun item => item.1.access).toList := by
  have update :
      recordedCalls entries (n+1) =
        recordedCalls entries n ++ ((entries n).map Prod.fst).toList := by
    simp only [recordedCalls, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases entries n <;> rfl
  rw [recordedSchedule, update, schedule_append]
  have empty : schedule (fun a => a.invocation + 1) (recordedCalls entries n) (n+1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a member
    obtain ⟨c, recorded, cut, _⟩ := mem_schedule member
    obtain ⟨i, earlier, j, entry⟩ := mem_recordedCalls.mp recorded
    have origin := valid.origin i c j entry
    change c.invocation + 1 = n+1 at cut
    omega
  rw [empty, List.nil_append]
  cases seed : entries n with
  | none => rfl
  | some pair =>
    obtain ⟨a,k⟩ := pair
    have origin := valid.origin n a k seed
    simp [schedule, addAccessAt, origin]

/-- On a fixed port, the attached continuation must name the operation
actually selected by the object, with the same owner. -/
def PlansSelected [DecidableEq P] (p : P) (entries : CallEntries P Acc)
    (plan : Nat → Option (Continuation Acc Local)) : Prop :=
  ∀ n, (plan n).map Continuation.op =
    (entries n).bind fun (a,_) => if a.access.port = p then some a.access.op else none

def originalOrdinary [DecidableEq P] (p : P)
    (w : Word (ImplEvent P U S Inv Resp H)) (n : Nat) : List (SpecEvent P U S Acc) :=
  portProj p ((w.get? n).toList.flatMap ImplEvent.toSpecList)

private def originalAccessAt [DecidableEq P] (p : P)
    (plan : Nat → Option (Continuation Acc Local)) (n : Nat) : List (SpecEvent P U S Acc) :=
  ((plan n).map fun c => SpecEvent.access p c.op).toList

theorem clientTickLayouts [DecidableEq P]
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w) (p : P) (plan : Nat → Option (Continuation Acc Local))
    (coherent : PlansSelected p entries plan) :
    (∀ n, (clientEmit w p plan n).toList =
      originalOrdinary (Acc := Acc) p w n ++ originalAccessAt (U := U) (S := S) p plan n) ∧
    (∀ n, portProj p ((recordedSchedule entries (fun a => a.invocation + 1) (n+1)).map
        (SpecEvent.ofAccess (U := U) (S := S))) = originalAccessAt p plan n) := by
  let ordinary := originalOrdinary (Acc := Acc) p w
  let access := originalAccessAt (U := U) (S := S) p plan
  have planNone {n : Nat} (unselected : entries n = none) : plan n = none := by
    have eq := coherent n
    cases atN : plan n with
    | none => rfl
    | some c => simp [unselected, atN] at eq
  have byInvocation {n : Nat} {a : Call P Acc} {k : Nat} (entry : entries n = some (a,k)) :
      ∃ req, w.get? n = some (.inv a.access.port req) := valid.invocation n a k entry
  have tick (n : Nat) : (clientEmit w p plan n).toList = ordinary n ++ access n := by
    cases entry : entries n with
    | none =>
      have noPlan := planNone entry
      cases event : w.get? n with
      | none => simp [clientEmit, ordinary, originalOrdinary, access, originalAccessAt, event, noPlan, portProj]
      | some e =>
        cases e <;> simp [clientEmit, clientOriginalAction, ordinary, originalOrdinary,
          access, originalAccessAt, event, noPlan, portProj, ImplEvent.toSpecList,
          SpecEvent.port] <;> split <;> simp_all
    | some item =>
      obtain ⟨a,k⟩ := item
      obtain ⟨req, called⟩ := byInvocation entry
      by_cases owner : a.access.port = p
      · simp [clientEmit, clientOriginalAction, ordinary, originalOrdinary, access,
          originalAccessAt, called, owner, portProj, ImplEvent.toSpecList]
      · have eq := coherent n
        have noPlan : plan n = none := by
          cases atN : plan n with
          | none => rfl
          | some c => simp [entry, owner, atN] at eq
        simp [clientEmit, clientOriginalAction, ordinary, originalOrdinary,
          access, originalAccessAt, called, owner, noPlan, portProj, ImplEvent.toSpecList]
  have atCut (n : Nat) :
      portProj p ((recordedSchedule entries (fun a => a.invocation + 1) (n+1)).map
        (SpecEvent.ofAccess (U := U) (S := S))) = access n := by
    rw [schedule_immediate_step valid]
    have eq := coherent n
    cases entry : entries n with
    | none => simp [planNone entry, portProj, access, originalAccessAt]
    | some pair =>
      obtain ⟨a,k⟩ := pair
      by_cases owner : a.access.port = p
      · cases h : plan n with
        | none => simp [entry, owner, h] at eq
        | some c =>
          have op : c.op = a.access.op := by simpa [entry, owner, h] using eq
          simp [owner, h, op, portProj, access, originalAccessAt, SpecEvent.ofAccess, SpecEvent.port]
      · have noPlan : plan n = none := by
          cases atN : plan n with
          | none => rfl
          | some c => simp [entry, owner, atN] at eq
        simp [owner, noPlan, portProj, access, originalAccessAt, SpecEvent.ofAccess, SpecEvent.port]
  exact ⟨tick, atCut⟩

/-- The client's local replay words are the immediate schedule of the same
selected object calls, with the original action placed after its invocation. -/
theorem clientEmit_word_eq_immediate [DecidableEq P]
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w) (p : P) (plan : Nat → Option (Continuation Acc Local))
    (coherent : PlansSelected p entries plan) :
    flattenBlocks (fun n => (clientEmit w p plan n).toList) =
      (contractWord (recordedSchedule entries (fun a => a.invocation + 1)) w).filter
        (fun a => decide (a.port = p)) := by
  let ordinary := originalOrdinary (Acc := Acc) p w
  let access := originalAccessAt (U := U) (S := S) p plan
  obtain ⟨tick, atCut⟩ := clientTickLayouts valid p plan coherent
  have expanded :
      (contractWord (recordedSchedule entries (fun a => a.invocation+1)) w).filter
        (fun a => decide (a.port = p)) =
      flattenBlocks (fun n => (match n with | 0 => [] | k+1 => access k) ++ ordinary n) := by
    unfold Word.filter
    rw [contractWord_eq_flatten, flattenBlocks_filterMap]
    congr 1
    funext n
    rw [List.filterMap_eq_filter]
    change portProj p (abstractBlock w (recordedSchedule entries (fun a => a.invocation + 1)) n) = _
    rw [abstractBlock, portProj_append]
    cases n with
    | zero => rfl
    | succ n => rw [atCut n]; rfl
  rw [expanded, flatten_shift_after, show (fun n => (clientEmit w p plan n).toList) =
    (fun n => ordinary n ++ access n) from funext tick]

/-- The local client replay required by substitution is obtained from its
actual annotated blocking execution and the same selected-access schedule. -/
noncomputable def recordedClientReplay [DecidableEq P]
    {p : P} {visible : Local → U → Local → Prop} {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop} {access : Local → Acc → Local → Prop}
    {result : Acc → Resp} {initial : Local}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    {plan : Nat → Option (Continuation Acc Local)}
    (valid : RecordedCalls entries w) (coherent : PlansSelected p entries plan)
    (run : WordReplay (PreparedStep p visible invokes returns access result) (.running initial)
      (annotatedWord w plan)) :
    WordReplay (OriginalClientStep (S := S) p visible access) (.active initial)
      ((contractWord (recordedSchedule entries (fun a => a.invocation + 1)) w).filter
        fun a => decide (a.port = p)) :=
  clientEmit_word_eq_immediate valid p plan coherent ▸ preparedOriginalReplay run

end RecordedClientClock

section AttachContinuations

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Local : Type}

def lastInvocation [DecidableEq P] (p : P) (w : Word (ImplEvent P U S Inv Resp H)) :
    Nat → Option Nat
  | 0 => none
  | n+1 =>
    match w.get? n with
    | some (.inv q _) => if q = p then some n else lastInvocation p w n
    | _ => lastInvocation p w n

def preparePhase (last : Option Nat) (plan : Nat → Option (Continuation Acc Local)) :
    ClientPhase Local Inv → PreparedPhase Local Inv Acc
  | .running s => .running s
  | .blocked saved req => .blocked saved req (last.bind plan)
  | .stopped => .stopped

@[simp] theorem preparePhase_erase
    (last : Option Nat) (plan : Nat → Option (Continuation Acc Local)) (s : ClientPhase Local Inv) :
    (preparePhase last plan s).erase = s := by
  cases s <;> rfl

private theorem lastInvocation_other [DecidableEq P]
    {p : P} {w : Word (ImplEvent P U S Inv Resp H)} {n e}
    (hit : w.get? n = some e) (other : e.portOf ≠ some p) :
    lastInvocation p w (n+1) = lastInvocation p w n := by
  cases e <;> simp_all [lastInvocation, ImplEvent.portOf]

/-- If a port is blocked, its last invocation is precisely the one whose
saved state and request are still held. All intervening steps are remote. -/
theorem lastInvocation_of_blocked [DecidableEq P]
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    (n : Nat) {saved : Local} {req : Inv} (blocked : run.state n = .blocked saved req) :
    ∃ i < n, lastInvocation p w n = some i ∧ w.get? i = some (.inv p req) ∧
      run.state i = .running saved ∧
      ∀ j e, i < j → j < n → w.get? j = some e → e.portOf ≠ some p := by
  induction n with
  | zero => rw [run.start] at blocked; contradiction
  | succ n ih =>
    cases atN : w.get? n with
    | none =>
      obtain ⟨i, earlier, index, invoked, pre, quiet⟩ :=
        ih ((run.idle n atN).symm.trans blocked)
      refine ⟨i, by omega, by simpa [lastInvocation, atN] using index, invoked, pre, ?_⟩
      intro j e lower upper hit
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ upper) with eq | lt
      · subst j; rw [atN] at hit; contradiction
      · exact quiet j e lower lt hit
    | some e =>
      have step := run.occurs n e atN
      rw [blocked] at step
      rcases blockingStep_to_blocked step with incoming | ⟨previous, remote⟩
      · subst e
        obtain ⟨prior, running, post, legality⟩ := blockingStep_after_invoke step
        have eq : prior = saved := (ClientPhase.blocked.inj post).1.symm
        subst prior
        exact ⟨n, Nat.lt_succ_self _, by simp [lastInvocation, atN], atN, running,
          fun j _ lo hi hit => (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi) lo).elim⟩
      · obtain ⟨i, earlier, index, invoked, pre, quiet⟩ := ih previous
        refine ⟨i, by omega, (lastInvocation_other atN remote).trans index, invoked, pre, ?_⟩
        intro j other lower upper hit
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ upper) with eq | lt
        · subst j
          exact Option.some.inj (atN.symm.trans hit) ▸ remote
        · exact quiet j other lower lt hit

/-- The continuation annotations have local, checkable obligations. An
annotation names a legal original access at its invocation. Whenever an
actual reply arrives it names the same reply and the actual next local
state at the port. -/
structure CertifiedPlan [DecidableEq P]
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    (plan : Nat → Option (Continuation Acc Local))
    (access : Local → Acc → Local → Prop) (result : Acc → Resp) : Prop where
  onlyInvocation : ∀ n c, plan n = some c → ∃ req, w.get? n = some (.inv p req)
  legalAccess : ∀ n s req c, run.state n = .running s → w.get? n = some (.inv p req) →
    plan n = some c → access s c.op c.next
  sameResponse : ∀ n saved req reply after, run.state n = .blocked saved req →
    w.get? n = some (.resp p reply) → run.state (n+1) = .running after →
      ∃ c, (lastInvocation p w n).bind plan = some c ∧ result c.op = reply ∧ c.next = after

/-- Attach selected continuations to an actual blocking run, without
altering any of its implementation states when the annotations are erased. -/
def prepareRun [DecidableEq P]
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    (plan : Nat → Option (Continuation Acc Local))
    (access : Local → Acc → Local → Prop) (result : Acc → Resp)
    (cert : CertifiedPlan run plan access result) :
    WordReplay (PreparedStep p visible invokes returns access result) (.running initial)
      (annotatedWord w plan) := by
  refine ⟨fun n => preparePhase (lastInvocation p w n) plan (run.state n), ?_, ?_, ?_⟩
  · rw [run.start]; rfl
  · intro n ⟨e,pick⟩ occurrence
    have atN : w.get? n = some e := by
      obtain ⟨a, hit, eq⟩ := Option.map_eq_some_iff.mp occurrence
      exact (Prod.mk.inj eq).1 ▸ hit
    have chosen : plan n = pick := by simpa [annotatedWord, atN] using occurrence
    subst pick
    have raw := run.occurs n e atN
    revert atN
    generalize pre : run.state n = before at raw ⊢
    generalize post : run.state (n+1) = after at raw ⊢
    intro atN
    have noChoice (notInvocation : ∀ req, e ≠ .inv p req) : plan n = none := by
      cases h : plan n with
      | none => rfl
      | some c =>
        obtain ⟨req, incoming⟩ := cert.onlyInvocation n c h
        exact (notInvocation req (Option.some.inj (atN.symm.trans incoming))).elim
    cases raw with
    | remote remote =>
      have absent := noChoice (fun req eq => remote (eq ▸ rfl))
      rw [lastInvocation_other atN remote, absent]
      exact PreparedStep.remote remote
    | visible legal =>
      rw [noChoice (fun _ eq => by cases eq)]
      exact PreparedStep.visible legal
    | invoke legal =>
      have next : lastInvocation p w (n+1) = some n := by simp [lastInvocation, atN]
      simp only [preparePhase, next, Option.bind_some]
      exact PreparedStep.invoke legal (fun c hc => cert.legalAccess n _ _ c pre atN hc)
    | respond legal =>
      obtain ⟨c, pick, reply, next⟩ := cert.sameResponse n _ _ _ _ pre atN post
      rw [noChoice (fun _ eq => by cases eq)]
      simp only [preparePhase, pick]
      rw [← reply, ← next]
      exact PreparedStep.respond (by simpa only [reply, next] using legal)
    | stopRunning =>
      rw [noChoice (fun _ eq => by cases eq)]
      exact PreparedStep.stopRunning
    | stopBlocked =>
      rw [noChoice (fun _ eq => by cases eq)]
      exact PreparedStep.stopBlocked
  · intro n missing
    have atN : w.get? n = none := by
      cases hw : w.get? n <;> simp_all [annotatedWord]
    rw [run.idle n atN]
    simp [lastInvocation, atN]

end AttachContinuations

section ReplyContinuations

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Local : Type}

def FirstReply (w : Word (ImplEvent P U S Inv Resp H)) (p : P)
    (i j : Nat) (reply : Resp) : Prop :=
  i < j ∧ w.get? j = some (.resp p reply) ∧
  ∀ k, i < k → k < j → ∀ other, w.get? k ≠ some (.resp p other)

private theorem firstReply_unique {w : Word (ImplEvent P U S Inv Resp H)} {p : P}
    {i j k : Nat} {r s : Resp} (first : FirstReply w p i j r) (second : FirstReply w p i k s) :
    j = k ∧ r = s := by
  have index : j = k := by
    rcases Nat.lt_trichotomy j k with earlier | equal | later
    · exact (second.2.2 j first.1 earlier r first.2.1).elim
    · exact equal
    · exact (first.2.2 k second.1 later s second.2.1).elim
  subst k
  exact ⟨rfl, (ImplEvent.resp.inj (Option.some.inj (first.2.1.symm.trans second.2.1))).2⟩

private theorem firstReply_exists {w : Word (ImplEvent P U S Inv Resp H)} {p : P} {i : Nat}
    (replies : ∃ j > i, ∃ reply, w.get? j = some (.resp p reply)) :
    ∃ j reply, FirstReply w p i j reply := by
  classical
  obtain ⟨after, reply, hit⟩ := Nat.find_spec replies
  refine ⟨Nat.find replies, reply, after, hit, ?_⟩
  intro k lo hi other event
  exact Nat.not_lt_of_ge (Nat.find_min' replies ⟨lo, other, event⟩) hi

private theorem returnedAt
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    {i j : Nat} {req : Inv} {reply : Resp} (call : w.get? i = some (.inv p req))
    (first : FirstReply w p i j reply) :
    ∃ saved after, run.state i = .running saved ∧ run.state j = .blocked saved req ∧
      run.state (j+1) = .running after ∧ returns saved req reply after := by
  have noExit : ∀ k e, i < k → k < j → w.get? k = some e → ¬ LeavesBlocked p e := by
    intro k e lo hi hit exits
    cases e with
    | resp q r =>
      have owner : q = p := exits
      exact first.2.2 k lo hi r (owner ▸ hit)
    | stop q s =>
      have owner : q = p := exits
      exact quiet_after_stop run (owner ▸ hit) j hi _ first.2.1 rfl
    | inv => exact exits
    | user => exact exits
    | house => exact exits
  obtain ⟨saved, before, _, pending⟩ := waiting_until_exit run call first.1 noExit
  have atJ := pending j first.1 le_rfl
  have response := run.occurs j _ first.2.1
  rw [atJ] at response
  have extract {post : ClientPhase Local Inv}
      (s : BlockingStep (S := S) (H := H) p visible invokes returns (.blocked saved req) (.resp p reply) post) :
      ∃ after, post = .running after ∧ returns saved req reply after := by
    cases s with
    | remote other => exact (other rfl).elim
    | respond legal => exact ⟨_, rfl, legal⟩
  obtain ⟨after, hafter, legal⟩ := extract response
  exact ⟨saved, after, before, atJ, hafter, legal⟩

/-- The object/client interface gives the request and result of every selected
access. A completed call's selection must agree with its first actual reply.
For a selected pending access, the original client must accept the selected
result even though the implemented client's response is never observed. -/
structure ClientObjectContract
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    (entries : CallEntries P Acc) (request : Acc → Inv) (result : Acc → Resp) : Prop where
  requestMatches : ∀ i a k req, entries i = some (a,k) → a.access.port = p →
    w.get? i = some (.inv p req) → request a.access.op = req
  replyMatches : ∀ i j req reply, w.get? i = some (.inv p req) → FirstReply w p i j reply →
    ∃ a k, entries i = some (a,k) ∧ a.access.port = p ∧ result a.access.op = reply
  acceptsPending : ∀ i a k saved, entries i = some (a,k) → a.access.port = p →
    run.state i = .running saved →
    (¬ ∃ j > i, ∃ reply, w.get? j = some (.resp p reply)) →
    ∃ next, returns saved (request a.access.op) (result a.access.op) next

/-- Choose the original continuation using the implemented continuation for a
completed call, and a legal local transition for a selected pending call. -/
theorem exists_certified_plan [DecidableEq P]
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    {entries : CallEntries P Acc} (valid : RecordedCalls entries w)
    (request : Acc → Inv) (result : Acc → Resp)
    (contract : ClientObjectContract run entries request result) :
    ∃ plan : Nat → Option (Continuation Acc Local), PlansSelected p entries plan ∧
      CertifiedPlan run plan (fun s op t => returns s (request op) (result op) t) result := by
  classical
  let expected := fun i => (entries i).bind fun (a,_) =>
    if a.access.port = p then some a.access.op else none
  have choices (i : Nat) : ∃ pick : Option (Continuation Acc Local),
      pick.map Continuation.op = expected i ∧
      (∀ saved req c, run.state i = .running saved → w.get? i = some (.inv p req) →
        pick = some c → returns saved (request c.op) (result c.op) c.next) ∧
      (∀ j req reply after, w.get? i = some (.inv p req) → FirstReply w p i j reply →
        run.state (j+1) = .running after →
        ∃ c, pick = some c ∧ result c.op = reply ∧ c.next = after) := by
    by_cases present : ∃ a k, entries i = some (a,k) ∧ a.access.port = p
    · obtain ⟨a,k,entry,owner⟩ := present
      obtain ⟨req, hit⟩ := valid.invocation i a k entry
      have call : w.get? i = some (.inv p req) := owner ▸ hit
      have actualRequest := contract.requestMatches i a k req entry owner call
      by_cases replies : ∃ j > i, ∃ r, w.get? j = some (.resp p r)
      · obtain ⟨j, r, first⟩ := firstReply_exists replies
        obtain ⟨b,m,matched,_,actualReply⟩ := contract.replyMatches i j req r call first
        have eq : a = b := (Prod.mk.inj (Option.some.inj (entry.symm.trans matched))).1
        subst b
        obtain ⟨s,t,atI,atJ,after,returned⟩ := returnedAt run call first
        let c : Continuation Acc Local := ⟨a.access.op,t⟩
        refine ⟨some c, by simp [expected, entry, owner, c], ?_, ?_⟩
        · intro saved _ d before _ choice
          have same : saved = s := ClientPhase.running.inj (before.symm.trans atI)
          subst saved
          have samePick : c = d := Option.some.inj choice
          subst d
          simpa only [c, actualRequest, actualReply] using returned
        · intro j' _ r' after' _ first' target
          obtain ⟨eqJ,eqReply⟩ := firstReply_unique first first'
          subst j'; subst r'
          exact ⟨c,rfl,actualReply,(ClientPhase.running.inj (after.symm.trans target))⟩
      · obtain ⟨s,before,_,_⟩ := blockingStep_after_invoke (run.occurs i _ call)
        obtain ⟨next, legal⟩ := contract.acceptsPending i a k s entry owner before replies
        let c : Continuation Acc Local := ⟨a.access.op,next⟩
        refine ⟨some c, by simp [expected, entry, owner, c], ?_, ?_⟩
        · intro saved _ d earlier _ choice
          have same : saved = s := ClientPhase.running.inj (earlier.symm.trans before)
          subst saved
          have samePick : c = d := Option.some.inj choice
          subst d
          exact legal
        · intro j _ r _ _ first _
          exact (replies ⟨j,first.1,r,first.2.1⟩).elim
    · have absent : expected i = none := by
        cases h : entries i with
        | none => simp [expected,h]
        | some item =>
          obtain ⟨a,k⟩ := item
          have other : a.access.port ≠ p := fun eq => present ⟨a,k,h,eq⟩
          simp [expected,h,other]
      refine ⟨none, absent.symm, ?_, ?_⟩
      · intro _ _ c _ _ contra
        contradiction
      · intro j req reply _ invoked first _
        obtain ⟨a,k,entry,owner,_⟩ := contract.replyMatches i j req reply invoked first
        exact (present ⟨a,k,entry,owner⟩).elim
  choose plan agrees legal responds using choices
  refine ⟨plan, agrees, ?_, legal, ?_⟩
  · intro n c pick
    have selected := agrees n
    rw [pick] at selected
    cases atN : entries n with
    | none => simp [expected, atN] at selected
    | some item =>
      obtain ⟨a,k⟩ := item
      by_cases owner : a.access.port = p
      · obtain ⟨req, call⟩ := valid.invocation n a k atN
        exact ⟨req,owner ▸ call⟩
      · simp [expected, atN, owner] at selected
  · intro n saved req reply after blocked hit post
    obtain ⟨i, prior, last, call, _, remote⟩ := lastInvocation_of_blocked run n blocked
    have first : FirstReply w p i n reply := by
      refine ⟨prior,hit,?_⟩
      intro k lo hi other event
      exact remote k (.resp p other) lo hi event rfl
    obtain ⟨c, pick, response, next⟩ := responds i n req reply after call first post
    exact ⟨c, by simpa [last] using pick, response, next⟩

/-- Completion and agreement with the first reply force a live invocation
to appear in the selected operations. -/
theorem completed_invocation_selected
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    {run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w}
    {entries : CallEntries P Acc} {request : Acc → Inv} {result : Acc → Resp}
    (contract : ClientObjectContract run entries request result)
    (complete : DistributedAlgorithms.SharedMemory.AtomicComposition.Completes
      (InvokesAt p) (RepliesAt p) w) {i : Nat} {req : Inv}
    (call : w.get? i = some (.inv p req)) :
    ∃ a k, entries i = some (a,k) := by
  obtain ⟨j,event,later,seen,reply⟩ := complete i (.inv p req) call rfl
  have replyAt : ∃ response, w.get? j = some (.resp p response) := by
    cases event with
    | resp q response =>
      have same : q = p := reply
      exact ⟨response, same ▸ seen⟩
    | user => exact False.elim reply
    | inv => exact False.elim reply
    | stop => exact False.elim reply
    | house => exact False.elim reply
  obtain ⟨first,response,isFirst⟩ := firstReply_exists ⟨j,later,replyAt⟩
  obtain ⟨a,k,selected,_,_⟩ := contract.replyMatches i first req response call isFirst
  exact ⟨a,k,selected⟩

end ReplyContinuations

section RecoveredClient

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Local : Type} [DecidableEq P]

theorem preparedOriginalReplay_boundary
    {p : P} {visible : Local → U → Local → Prop} {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop} {access : Local → Acc → Local → Prop}
    {result : Acc → Resp} {initial : Local}
    {w : Word (ImplEvent P U S Inv Resp H)} {plan : Nat → Option (Continuation Acc Local)}
    (run : WordReplay (PreparedStep p visible invokes returns access result) (.running initial)
      (annotatedWord w plan)) (n : Nat) :
    (preparedOriginalReplay run).state
      (Word.rank (fun j => (clientEmit w p plan j).isSome) n) = (run.state n).original := by
  have quiet (k : Nat) (empty : clientEmit w p plan k = none) :
      (run.state (k+1)).original = (run.state k).original := by
    cases atK : w.get? k with
    | none =>
      have absent : (annotatedWord w plan).get? k = none := by simp [annotatedWord, atK]
      exact congrArg PreparedPhase.original (run.idle k absent)
    | some a =>
      have chosen : clientOriginalAction p (a,plan k) = none := by
        simpa [clientEmit, atK] using empty
      have annotated : (annotatedWord w plan).get? k = some (a,plan k) := by simp [annotatedWord, atK]
      have trans := (run.occurs k (a,plan k) annotated).original_transition
      simpa only [chosen] using trans
  exact sparseTransitionPath_stateAt (fun k => (run.state k).original)
    (clientEmit w p plan) quiet n

/-- Recover the original client's legal replay from the actual blocking run
and the selected object operations. At a running boundary, the reconstructed
client has the actual local state, including the exact resume state of a
completed access. -/
theorem client_replay_of_blocking_run
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    {entries : CallEntries P Acc} (valid : RecordedCalls entries w)
    (request : Acc → Inv) (result : Acc → Resp)
    (contract : ClientObjectContract run entries request result) :
    ∃ plan : Nat → Option (Continuation Acc Local), PlansSelected p entries plan ∧
      ∃ original : WordReplay
        (OriginalClientStep p visible (fun s op t => returns s (request op) (result op) t))
        (.active initial)
        (flattenBlocks fun n => (clientEmit w p plan n).toList),
      ∀ n s, run.state n = .running s →
        original.state (Word.rank (fun j => (clientEmit w p plan j).isSome) n) = .active s := by
  obtain ⟨plan, selected, cert⟩ := exists_certified_plan run valid request result contract
  let prepared := prepareRun run plan _ result cert
  refine ⟨plan, selected, preparedOriginalReplay prepared, ?_⟩
  intro n s running
  rw [preparedOriginalReplay_boundary]
  change (preparePhase (lastInvocation p w n) plan (run.state n)).original = .active s
  rw [running]
  rfl

/-- The reconstructed replay is on the port projection of the full
immediate-access schedule, ready for the port relocation theorem. -/
theorem client_replay_at_immediate_cuts
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visible invokes returns) (.running initial) w)
    {entries : CallEntries P Acc} (valid : RecordedCalls entries w)
    (request : Acc → Inv) (result : Acc → Resp)
    (contract : ClientObjectContract run entries request result) :
    ∃ plan : Nat → Option (Continuation Acc Local), PlansSelected p entries plan ∧
      ∃ original : WordReplay
        (OriginalClientStep p visible (fun s op t => returns s (request op) (result op) t))
        (.active initial)
        ((contractWord (recordedSchedule entries (fun a => a.invocation+1)) w).filter
          fun a => decide (a.port = p)),
      ∀ n s, run.state n = .running s →
        original.state (Word.rank (fun j => (clientEmit w p plan j).isSome) n) = .active s := by
  obtain ⟨plan, selected, original, atClock⟩ :=
    client_replay_of_blocking_run run valid request result contract
  have same := clientEmit_word_eq_immediate valid p plan selected
  let shifted : WordReplay
      (OriginalClientStep p visible (fun s op t => returns s (request op) (result op) t))
      (.active initial)
      ((contractWord (recordedSchedule entries (fun a => a.invocation+1)) w).filter
        fun a => decide (a.port = p)) :=
    ⟨original.state, original.start,
      fun n a hit => original.occurs n a (same.symm ▸ hit),
      fun n hit => original.idle n (same.symm ▸ hit)⟩
  exact ⟨plan,selected,shifted,atClock⟩

end RecoveredClient

section TiedCutOrder

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc : Type} [DecidableEq P]

theorem recorded_cut_port_eq {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (valid : RecordedCalls entries w)
    (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (p : P) (k : Nat) :
    accessProj p (chosen k) = accessProj p (recordedSchedule entries (recordedCut entries) k) := by
  have canonical : (accessProj p (recordedSchedule entries (recordedCut entries) k)).Pairwise
      (fun _ _ => False) := by
    apply accessProj_schedule_pairwise_false p k _ _ (recordedCalls_separate valid k)
    intro a member
    obtain ⟨i, _, cut, hit⟩ := mem_recordedCalls.mp member
    rw [recordedCut_ok valid hit, valid.origin i a cut hit]
    exact valid.window i a cut hit
  have perm : (accessProj p (chosen k)).Perm
      (accessProj p (recordedSchedule entries (recordedCut entries) k)) :=
    (sameCalls k).filter (fun (a : Access P Acc) => decide (a.port = p))
  have left := perm.symm.pairwise canonical (fun h => h)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ absurd _ => absurd.elim) left canonical perm

/-- The atomic object's ordering within a tied cut can differ from invocation
index order. At each port there is at most one access at a cut, so changing
the order at that cut cannot change the original client projection. -/
theorem recorded_cut_permutation_preserves_port {entries : CallEntries P Acc}
    {w : Word (ImplEvent P U S Inv Resp H)} (valid : RecordedCalls entries w)
    (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (p : P) :
    (contractWord chosen w).filter (fun a => decide (a.port = p)) =
      (contractWord (recordedSchedule entries (recordedCut entries)) w).filter
        (fun a => decide (a.port = p)) := by
  have sameAtCut := recorded_cut_port_eq valid chosen sameCalls p
  unfold Word.filter
  rw [contractWord_eq_flatten, contractWord_eq_flatten,
    flattenBlocks_filterMap, flattenBlocks_filterMap]
  congr 1
  funext n
  simp only [List.filterMap_eq_filter]
  change portProj p (abstractBlock w chosen n) =
    portProj p (abstractBlock w (recordedSchedule entries (recordedCut entries)) n)
  simp only [abstractBlock, portProj_append, portProj_mapAccess, sameAtCut n]

def rebuiltInitial {P X : Type} {Local : P → Type} {Cell : X → Type}
    (initial : (p : P) → Local p) (cells : (x : X) → Cell x) :
    (i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i
  | .inl p => .active (initial p)
  | .inr x => cells x

/-- Assemble an original shared-memory replay from actual wrapped clients and
the variables' sequential witnesses. The clients' original replays are
derived using their actual responses; the variables retain the supplied
tie order at each serialization cut. -/
theorem substitution_replays_actual_clients {X : Type} [DecidableEq X]
    {Local : P → Type} {Cell : X → Type} {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (request : Acc → Inv) (result : Acc → Resp)
    (contracts : ∀ p, ClientObjectContract (runs p) entries request result)
    (portCases : ∀ p, DistributedAlgorithms.SharedMemory.AtomicComposition.Completes
        (InvokesAt p) (RepliesAt p) w ∨ ∃ n label, w.get? n = some (.stop p label))
    (address : Acc → X) (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (initCell : (x : X) → Cell x)
    (cells : ∀ x, WordReplay (cellStep x) (initCell x)
      ((contractWord chosen w).filter fun e => participates address e (.inr x))) :
    Nonempty (WordReplay
      (jointStep (participates address) (coordinateStep
        (fun p => OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
        cellStep))
      (rebuiltInitial initial initCell)
      (contractWord chosen w)) ∧
    (contractWord chosen w).filterMap SpecEvent.toExtern = w.filterMap ImplEvent.toExtern := by
  apply stream_substitution_of_local_runs address chosen w _ cellStep _ _ cells
  intro p
  have valid := records_of_wrapper selected runs
  have ports := match portCases p with
    | Or.inl complete => by
      rcases word_extent w with infinite | ⟨n,finite,terminal⟩
      · exact wrapper_live_port_relocation selected runs p infinite complete
      · exact finished_live_port_relocation (records_of_wrapper selected runs)
          selected p n finite terminal complete
    | Or.inr ⟨n, _, stop⟩ => wrapper_stopped_port_relocation selected runs p n stop
  have existsReplay := client_replay_at_immediate_cuts (runs p) valid request result (contracts p)
  let replay := existsReplay.choose_spec.2.choose
  rw [recorded_cut_permutation_preserves_port valid chosen sameCalls p, ← ports]
  exact replay

omit [DecidableEq P] in
/-- For a full padded word, selected windows close cofinally at each port.
Infinitely many invocations give arbitrarily late ready cuts. When a port
issues finitely many invocations, take a bound on those selected windows,
including the last one if it has no reply. -/
theorem selected_windows_cofinally_close
    {Local : P → Type} {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w) (p : P) : UnboundedlyOften (PortClosedBelow entries p) := by
  classical
  by_cases recurring : UnboundedlyOften (fun i => ∃ req, w.get? i = some (.inv p req))
  · intro boundary
    obtain ⟨n, hn, next, invokeNext⟩ := recurring boundary
    refine ⟨n, hn, ?_⟩
    intro i before a k chosen owner
    obtain ⟨req, beginCall⟩ := selected.invocation i a k chosen
    obtain ⟨j, lo, hi, reply, response⟩ :=
      earlier_invocation_returned (runs p) (owner ▸ beginCall) invokeNext before
    have closed : a.boundary ≤ j := by
      by_contra! still
      exact selected.noEarlyExit i a k j (.resp p reply) chosen lo still response owner.symm
    exact closed.trans_lt hi
  · unfold UnboundedlyOften at recurring
    push Not at recurring
    obtain ⟨m, noCalls⟩ := recurring
    let endpoint (i : Nat) : Nat := ((entries i).map (fun row => row.1.boundary)).getD 0
    let bound := (Finset.range m).sup endpoint
    intro boundary
    refine ⟨max boundary (bound + 1), Nat.le_max_left .., ?_⟩
    intro i before a k chosen owner
    have early : i < m := by
      by_contra! late
      obtain ⟨req, beginCall⟩ := selected.invocation i a k chosen
      exact noCalls i late req (owner ▸ beginCall)
    have hBound := Finset.le_sup (f := endpoint) (Finset.mem_range.mpr early)
    have same : endpoint i = a.boundary := by simp [endpoint, chosen]
    rw [same] at hBound
    exact (Nat.lt_succ_of_le hBound).trans_le (Nat.le_max_right ..)

end TiedCutOrder

end DistributedAlgorithms.SharedMemory.AtomicSubstitution

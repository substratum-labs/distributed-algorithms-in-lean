import DistributedAlgorithms.IOA.AsyncTurnClientCuts
import DistributedAlgorithms.SharedMemory.AtomicSubstitution.RetimedStops

/-! Replay the register bank and the clients at common atomic cuts. -/
namespace DistributedAlgorithms.IOA.AsyncTurnClient

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicSubstitution
open DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

variable {n : Nat} {Addr Val Local User Decision : Type} [DecidableEq Addr]
variable {P : Client n Addr Val Local User Decision} {value : Addr → Val}

private noncomputable def Run.callCut (r : Run P value) (i : Fin n) (j : Nat) : Nat :=
  match r.accessCuts.lookup j with
  | some (op, cut) => if op.port = i then cut else 0
  | none => 0

/-- Delay the abstract stop past all accesses issued by the stopped port.
The finite bound ranges over invocations before its physical stop. -/
noncomputable def Run.stopCut (r : Run P value) (i : Fin n) : Nat := by
  classical
  exact if h : ∃ j, r.word.get? j = some (.stop i ()) then
    max (Nat.find h) ((Finset.range (Nat.find h)).sup (r.callCut i))
  else 0

theorem Run.stopCut_ge (r : Run P value) {i j} (stop : r.word.get? j = some (.stop i ())) :
    j ≤ r.stopCut i := by
  classical
  unfold Run.stopCut
  rw [dite_eq_left (show ∃ j, r.word.get? j = some (.stop i ()) from ⟨j, stop⟩)]
  have same := (blocking_stop_unique (r.blockingReplay i) stop
    (Nat.find_spec (show ∃ j, r.word.get? j = some (.stop i ()) from ⟨j, stop⟩))).1
  simpa only [same] using Nat.le_max_left ..

theorem Run.access_before_stopCut (r : Run P value) {j cut access}
    (selected : (j, access) ∈ r.accessCuts cut)
    (stopped : ∃ t, r.word.get? t = some (.stop access.port ())) :
    cut ≤ r.stopCut access.port := by
  classical
  let t := Nat.find stopped
  have hit : r.word.get? t = some (.stop access.port ()) := Nat.find_spec stopped
  obtain ⟨row, inRows, rfl, rfl⟩ := r.accessCuts_iff.mp selected
  have call := (r.cutRows_origin _ inRows).2.2.2.1
  have before : row.occurrence < t := by
    rcases lt_trichotomy row.occurrence t with before | equal | after
    · exact before
    · rw [equal, r.word_stop hit] at call
      cases call
    · have stop := r.onlyStopAfterStop (r.word_stop hit) after
        ((r.portEmit_eq_some _ _ _).mpr call)
      cases stop
  have lookup := (IndexedCuts.lookup_iff r.accessCuts_valid).mpr selected
  have asCut : r.callCut row.access.port row.occurrence = cut := by simp [Run.callCut, lookup]
  have bound : r.callCut row.access.port row.occurrence ≤
      (Finset.range t).sup (r.callCut row.access.port) :=
    Finset.le_sup (f := r.callCut row.access.port) (Finset.mem_range.mpr before)
  rw [Run.stopCut, dite_eq_left stopped]
  exact asCut ▸ bound.trans (Nat.le_max_right _ _)

noncomputable def Run.retimedWord (r : Run P value) : Word (Label n Addr Val User Decision) :=
  retimeWord id () r.stopCut r.word

noncomputable def Run.retimedClients (r : Run P value) (i : Fin n) :
    WordReplay (BlockingStep i (visible P i) (invokes P i) (returns P i))
      (.running (P.initial i)) r.retimedWord :=
  retimeReplay (portOf := id) (slotOf := id) (fun _ => rfl) (fun _ => rfl)
    () r.stopCut (r.blockingReplay i) (fun _ _ hit => r.stopCut_ge hit)

noncomputable def Run.retimedCuts (r : Run P value) :
    IndexedCuts (Fin n) (RegisterAccess Addr Val) :=
  fun k =>
    if k % (n + 1) = 0 then
      (r.accessCuts (k / (n + 1))).map fun (i, op) => (origTick n i, op)
    else []

theorem Run.retimedCuts_at (r : Run P value) (cut : Nat) :
    r.retimedCuts (origTick n cut) =
      (r.accessCuts cut).map fun (i, op) => (origTick n i, op) := by
  simp [Run.retimedCuts, origTick_div, origTick_mod]

theorem Run.retimedCuts_stop (r : Run P value) (cut : Nat) (i : Fin n) :
    r.retimedCuts (stopTick n cut i) = [] := by
  simp [Run.retimedCuts, stopTick_mod]

theorem Run.retimedCuts_iff (r : Run P value) {j cut a} :
    (j,a) ∈ r.retimedCuts cut ↔
      ∃ physical selected, j = origTick n physical ∧ cut = origTick n selected ∧
        (physical, a) ∈ r.accessCuts selected := by
  constructor
  · intro hit
    rcases tick_cases n cut with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · rw [r.retimedCuts_at] at hit
      obtain ⟨⟨k,a'⟩, ha, same⟩ := List.mem_map.mp hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨k, t, rfl, rfl, ha⟩
    · rw [r.retimedCuts_stop] at hit
      cases hit
  · rintro ⟨physical, selected, rfl, rfl, member⟩
    rw [r.retimedCuts_at]
    exact List.mem_map.mpr ⟨_, member, rfl⟩

theorem Run.retimedCuts_valid (r : Run P value) : r.retimedCuts.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i a h
    obtain ⟨source, cut, rfl, rfl, access⟩ := r.retimedCuts_iff.mp h
    exact origTick_lt_origTick.mpr (r.accessCuts_valid.after cut source a access)
  · intro cut
    rcases tick_cases n cut with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · rw [r.retimedCuts_at]
      apply (r.accessCuts_valid.noDuplicate t).map
      rintro ⟨i,a⟩ ⟨j,b⟩ same
      obtain ⟨tick, access⟩ := Prod.mk.inj same
      exact Prod.ext (origTick_eq_origTick.mp tick) access
    · simp [r.retimedCuts_stop]
  · intro i k l a b first second
    obtain ⟨source, c, rfl, rfl, selected⟩ := r.retimedCuts_iff.mp first
    obtain ⟨other, d, same, rfl, chosen⟩ := r.retimedCuts_iff.mp second
    obtain rfl := origTick_eq_origTick.mp same
    obtain ⟨rfl, rfl⟩ := r.accessCuts_valid.uniqueCall source c d a b selected chosen
    exact ⟨rfl, rfl⟩

theorem Run.accessCuts_origin (r : Run P value) {j cut a}
    (member : (j,a) ∈ r.accessCuts cut) :
    r.emit j = some (.client a.port (.invoke a.op.address a.op.input)) := by
  obtain ⟨row, hit, rfl, rfl⟩ := r.accessCuts_iff.mp member
  exact (r.cutRows_origin _ hit).2.2.2.1

theorem Run.retimedInvoke (r : Run P value) {k i x inp}
    (call : r.emit k = some (.client i (.invoke x inp))) :
    r.retimedWord.get? (origTick n k) = some (.inv i (x, inp)) :=
  retimeWord_get?_origTick_nonStop (r.word_inv.mpr call) rfl

theorem Run.retimedReply (r : Run P value) {k i x out}
    (reply : r.emit k = some (.client i (.reply x out))) :
    r.retimedWord.get? (origTick n k) = some (.resp i (x, out)) :=
  retimeWord_get?_origTick_nonStop (r.word_resp.mpr reply) rfl

theorem Run.firstRetimedReply (r : Run P value) {i k j x y inp out}
    (call : r.emit k = some (.client i (.invoke x inp)))
    (first : FirstReply r.retimedWord i (origTick n k) j (y, out)) :
    ∃ physical, j = origTick n physical ∧ x = y ∧
      ∃ cut ≤ physical, ∃ row ∈ r.cutRows x cut,
        row.occurrence = k ∧ row.access.port = i ∧ row.access.op.input = inp ∧
          row.access.op.output = out := by
  obtain ⟨physical, rfl, response⟩ := retimeWord_get?_eq_resp.mp first.2.1
  have reply := r.word_resp.mp response
  have before := origTick_lt_origTick.mp first.1
  have quiet t addr result (lo : k < t) (hi : t < physical)
      (h : r.emit t = some (.client i (.reply addr result))) : False :=
    first.2.2 (origTick n t) (origTick_lt_origTick.mpr lo) (origTick_lt_origTick.mpr hi)
      (addr, result) (r.retimedReply h)
  obtain ⟨equal, noStep⟩ := r.firstReplyOrigin call before reply quiet
  subst y
  exact ⟨physical, rfl, rfl, r.cutRows_forReply before call noStep reply⟩

private theorem Run.noReplyBeforeCut (r : Run P value) {k cut a}
    (member : (k,a) ∈ r.accessCuts cut) :
    ∀ j reply, k < j → j < cut → r.word.get? j ≠ some (.resp a.port reply) := by
  classical
  intro j reply after earlier hit
  let found := fun t => k < t ∧ ∃ address result,
    r.emit t = some (.client a.port (.reply address result))
  have existsReply : ∃ t, found t := ⟨j, after, reply.1, reply.2, r.word_resp.mp hit⟩
  let t := Nat.find existsReply
  obtain ⟨ht, address, result, response⟩ := Nat.find_spec existsReply
  have quiet l addr out (lo : k < l) (hi : l < t)
      (h : r.emit l = some (.client a.port (.reply addr out))) : False :=
    Nat.find_min existsReply hi ⟨lo, addr, out, h⟩
  have call := r.accessCuts_origin member
  obtain ⟨rfl, noStep⟩ := r.firstReplyOrigin call ht response quiet
  obtain ⟨c, le, row, scheduled, eq, owner, input, returned⟩ :=
    r.cutRows_forReply ht call noStep response
  have selected : (k,row.access) ∈ r.accessCuts c := by
    apply r.accessCuts_iff.mpr
    exact ⟨row, (r.cutRows_origin a.op.address scheduled).2.2.1.symm ▸ scheduled, eq, rfl⟩
  obtain ⟨rfl, _⟩ := r.accessCuts_valid.uniqueCall k cut c a row.access member selected
  exact Nat.not_lt_of_ge (le.trans (Nat.find_min' existsReply
    ⟨after, reply.1, reply.2, r.word_resp.mp hit⟩)) earlier

theorem Run.retimedPlacement (r : Run P value) :
    PlacementWindows r.retimedCuts.lookup r.retimedWord := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a k lookup
    obtain ⟨source, cut, rfl, rfl, member⟩ :=
      r.retimedCuts_iff.mp ((IndexedCuts.lookup_iff r.retimedCuts_valid).mp lookup)
    exact ⟨a.op.request, r.retimedInvoke (r.accessCuts_origin member)⟩
  · intro i a k lookup
    exact r.retimedCuts_valid.after k i a ((IndexedCuts.lookup_iff r.retimedCuts_valid).mp lookup)
  · intro i a k lookup j earlier
    obtain ⟨source, cut, rfl, rfl, member⟩ :=
      r.retimedCuts_iff.mp ((IndexedCuts.lookup_iff r.retimedCuts_valid).mp lookup)
    rintro ⟨later, event, hit, exit⟩
    exact retimeWord_no_leavesBlocked_before_origTick (r.noReplyBeforeCut member)
      (fun stopped => r.access_before_stopCut member (by
        obtain ⟨t, ⟨⟩, hit⟩ := stopped
        exact ⟨t, hit⟩))
      j event later earlier hit exit

noncomputable def Run.entries (r : Run P value) :
    CallEntries (Fin n) (RegisterAccess Addr Val) :=
  windowsFromPlacement r.retimedCuts.lookup r.retimedWord

theorem Run.entries_valid (r : Run P value) : WindowSelection r.entries r.retimedWord :=
  windowsFromPlacement_valid r.retimedPlacement

private theorem Run.entriesFromCut (r : Run P value) {i cut access}
    (h : (i, access) ∈ r.retimedCuts cut) :
    ∃ a, r.entries i = some (a, cut) ∧ a.access = access := by
  have lookup := (IndexedCuts.lookup_iff r.retimedCuts_valid).mpr h
  unfold Run.entries windowsFromPlacement
  rw [lookup]
  exact ⟨_, rfl, rfl⟩

private theorem Run.entryOrigin (r : Run P value) {i a cut}
    (h : r.entries i = some (a, cut)) : (i, a.access) ∈ r.retimedCuts cut := by
  obtain ⟨⟨access, time⟩, lookup, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact (IndexedCuts.lookup_iff r.retimedCuts_valid).mp lookup

private theorem invokes_returns (P : Client n Addr Val Local User Decision)
    {i : Fin n} {saved : Local} {start finish : Val}
    {x : Addr} {inp : RegInput Val} {out : RegOutput Val}
    (invoked : invokes P i saved (x, inp))
    (access : transition start inp = (out, finish)) :
    ∃ next, returns P i saved (x, inp) (x, out) next := by
  obtain ⟨k, call⟩ := invoked
  have actual := call
  cases command : P.command i saved <;> simp [nextAction, command] at call
  rename_i cmd
  cases cmd <;> simp at call
  all_goals
    obtain ⟨⟨rfl,rfl⟩,_,rfl⟩ := call
    have result := (Prod.mk.inj access).1
    rw [← result]
    exact ⟨_, _, actual, by simp only [takeReply]; rfl⟩

theorem Run.clientObjectContract (r : Run P value) (p : Fin n) :
    ClientObjectContract (r.retimedClients p) r.entries RegisterAccess.request RegisterAccess.reply := by
  constructor
  · intro i a cut req entry owner hit
    obtain ⟨source, _, rfl, _, member⟩ := r.retimedCuts_iff.mp (r.entryOrigin entry)
    have actual := r.retimedInvoke (r.accessCuts_origin member)
    rw [← owner, actual] at hit
    exact (ImplEvent.inv.inj (Option.some.inj hit)).2
  · rintro i j ⟨address, input⟩ ⟨other, output⟩ invoke first
    obtain ⟨source, rfl, hit⟩ := retimeWord_get?_eq_inv.mp invoke
    obtain ⟨physical, _, addr, cut, _, row, fromRows, index, port, inputEq, resultEq⟩ :=
      r.firstRetimedReply (r.word_inv.mp hit) first
    subst other
    have chosen : (source, row.access) ∈ r.accessCuts cut := r.accessCuts_iff.mpr
      ⟨row, (r.cutRows_origin address fromRows).2.2.1.symm ▸ fromRows, index, rfl⟩
    obtain ⟨a, actual, same⟩ := r.entriesFromCut
      (r.retimedCuts_iff.mpr ⟨source, cut, rfl, rfl, chosen⟩)
    exact ⟨a, _, actual, same ▸ port, by
      simp [same, RegisterAccess.reply, (r.cutRows_origin address fromRows).2.2.1, resultEq]⟩
  · intro i a cut saved entry owner running _
    obtain ⟨source, selected, rfl, _, member⟩ := r.retimedCuts_iff.mp (r.entryOrigin entry)
    have actual : r.retimedWord.get? (origTick n source) = some (.inv p a.access.op.request) :=
      owner ▸ r.retimedInvoke (r.accessCuts_origin member)
    have uses := (r.retimedClients p).occurs _ _ actual
    rw [running] at uses
    have legal : invokes P p saved a.access.op.request := by
      generalize (r.retimedClients p).state (origTick n source + 1) = post at uses
      cases uses with
      | remote other => exact (other rfl).elim
      | invoke ok => exact ok
    obtain ⟨row, hr, _, same⟩ := r.accessCuts_iff.mp member
    obtain ⟨before, transitionOk⟩ := (r.cutRows_origin a.access.op.address hr).2.2.2.2
    rw [← same] at legal ⊢
    exact invokes_returns P legal transitionOk

abbrev AtomicLabel (n : Nat) (Addr Val User Decision : Type) :=
  SpecEvent (Fin n) (Observation User Decision) Unit (RegisterAccess Addr Val)

abbrev AtomicState (n : Nat) (Addr Local Val : Type) :=
  (c : Fin n ⊕ Addr) → Coordinate (fun _ : Fin n => OriginalPhase Local) (fun _ => Val) c

def originalStep (P : Client n Addr Val Local User Decision) :
    AtomicState n Addr Local Val → AtomicLabel n Addr Val User Decision →
      AtomicState n Addr Local Val → Prop :=
  jointStep (participates RegisterAccess.address) (coordinateStep
    (fun i => OriginalClientStep i (visible P i)
      (fun s access t => returns P i s access.request access.reply t))
    cellStep)

noncomputable def Run.chosen (r : Run P value) :
    CutSchedule (Fin n) (RegisterAccess Addr Val) :=
  fun k => (r.retimedCuts k).map Prod.snd

noncomputable def Run.atomicWord (r : Run P value) : Word (AtomicLabel n Addr Val User Decision) :=
  contractWord r.chosen r.retimedWord

private theorem Run.cellGroups (r : Run P value) (x : Addr) (t : Nat) :
    (((r.accessCuts t).map Prod.snd).filter (fun a => decide (a.op.address = x))) =
      (r.cutRows x t).map AccessRow.access := by
  have groups := filter_cell_groups RegisterAccess.address
    (fun y => (r.cutRows y t).map AccessRow.access)
    (fun y a inGroup => by
      obtain ⟨row, hit, rfl⟩ := List.mem_map.mp inGroup
      exact (r.cutRows_origin y hit).2.2.1)
    (r.addresses t).toList (Finset.nodup_toList _) x
  have form : (r.accessCuts t).map Prod.snd =
      (r.addresses t).toList.flatMap (fun y => (r.cutRows y t).map AccessRow.access) := by
    simp [Run.accessCuts, List.map_flatMap, List.map_map, Function.comp_def]
  rw [form, groups]
  split
  · rfl
  · rename_i absent
    have empty : r.cutRows x t = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun _ hit =>
        absent (Finset.mem_toList.mpr (r.cutRows_address_mem x hit))
    simp [empty]

theorem Run.cellReplay (r : Run P value) (x : Addr) :
    Nonempty (WordReplay (cellStep (User := User) (Decision := Decision) x) (value x)
      (r.atomicWord.filter fun e => participates RegisterAccess.address e (.inr x))) := by
  let ambient k := (abstractBlock r.retimedWord r.chosen k).filter
    (fun e => participates RegisterAccess.address e (.inr x))
  have ambientOnly k : ambient k =
      ((r.chosen k).filter (fun a => decide (a.op.address = x))).map SpecEvent.ofAccess := by
    unfold ambient abstractBlock
    rw [List.filter_append, List.filter_map]
    have quiet : (((r.retimedWord.get? k).toList.flatMap
        (ImplEvent.toSpecList (Acc := RegisterAccess Addr Val))).filter
          (fun e => participates RegisterAccess.address e (.inr x))) = [] := by
      cases r.retimedWord.get? k with
      | none => rfl
      | some e => cases e <;> rfl
    rw [quiet, List.append_nil]
    rfl
  have onlyCell : flattenBlocks ambient = flattenBlocks (fun t =>
      (r.cutRows x t).map (AccessRow.event (User := User) (Decision := Decision))) := by
    apply flattenBlocks_of_clock ambient _ (origTick n)
      (fun _ _ h => origTick_lt_origTick.mpr h)
    · intro t
      rw [ambientOnly]
      simp only [Run.chosen, r.retimedCuts_at, List.map_map]
      change List.map SpecEvent.ofAccess (((r.accessCuts t).map Prod.snd).filter
        (fun a => decide (a.op.address = x))) = _
      rw [r.cellGroups, List.map_map]
      rfl
    · intro k notCut
      rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
      · exact (notCut t rfl).elim
      · simp [ambientOnly, Run.chosen, r.retimedCuts_stop]
  unfold Run.atomicWord Word.filter
  rw [contractWord_eq_flatten, flattenBlocks_filterMap]
  change Nonempty (WordReplay _ _ (flattenBlocks (fun k => List.filterMap _ _)))
  simp only [List.filterMap_eq_filter]
  rw [show flattenBlocks (fun k => _) = flattenBlocks ambient from rfl, onlyCell]
  exact r.cutRows_replay x

theorem Run.originalReplay (r : Run P value) :
    ∃ replay : WordReplay (originalStep P) (rebuiltInitial P.initial value) r.atomicWord,
      (r.atomicWord.filterMap SpecEvent.toExtern =
        r.retimedWord.filterMap ImplEvent.toExtern) ∧
      ∀ i k s, ¬ Awaiting r.retimedWord (InvokesAt i) (RepliesAt i) k →
        (r.retimedClients i).state k = .running s →
          replay.state (Word.blockOffset (abstractBlock r.retimedWord r.chosen) k) (.inl i) =
            .active s := by
  have records := records_of_wrapper r.entries_valid r.retimedClients
  exact substitution_with_full_ready_states r.entries_valid r.retimedClients
    RegisterAccess.request RegisterAccess.reply r.clientObjectContract
    (retimeWord_full id () r.stopCut r.word (fun _ => rfl))
    RegisterAccess.address r.chosen (fun k => IndexedCuts.sameCalls r.retimedCuts_valid records k)
    cellStep value (fun x => Classical.choice (r.cellReplay x))

end DistributedAlgorithms.IOA.AsyncTurnClient

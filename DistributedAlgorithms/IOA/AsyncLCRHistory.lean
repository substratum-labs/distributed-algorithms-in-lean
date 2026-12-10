import DistributedAlgorithms.IOA.AsyncLCRLiveness
import DistributedAlgorithms.IOA.AsyncLCRMessages

/-! Prefix accounting for the two queues on each hop of asynchronous LCR. -/
namespace DistributedAlgorithms.AsyncLCR

open IOA
open DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

/-- Retain the selected payloads of actual events before a path boundary. -/
def payloadHistory (r : Path (Config n) (Act n)) (select : Act n → Option Nat) : Nat → List Nat
  | 0 => []
  | k+1 => payloadHistory r select k ++ ((r.events.get? k).bind fun event => select event.1).toList

def sentOn (e : Fin n) : Act n → Option Nat
  | .send d v => if d = e then some v else none
  | _ => none

def receivedOn (e : Fin n) : Act n → Option Nat
  | .receive d v => if d = e then some v else none
  | _ => none

def forwardedTo (uid : Fin n → Nat) (i : Fin n) : Act n → Option Nat
  | .receive e v => if advance e 1 = i ∧ uid i < v then some v else none
  | _ => none

theorem predecessor_eq {e i : Fin n} : advance e 1 = i ↔ e = prev i := by
  constructor
  · intro h
    have back : prev (advance e 1) = e := by
      simp
    rwa [h, eq_comm] at back
  · rintro rfl
    rw [prev, advance_add, show n - 1 + 1 = n by have := Nat.pos_of_ne_zero (NeZero.ne n); omega,
      advance_lap]

omit [NeZero n] in
theorem payloadHistory_prefix (r : Path (Config n) (Act n)) (select : Act n → Option Nat)
    {a b : Nat} (before : a ≤ b) :
    payloadHistory r select a <+: payloadHistory r select b := by
  induction before with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => exact ih.trans ⟨_, rfl⟩

omit [NeZero n] in
theorem appended_at_rank {r : Path (Config n) (Act n)} {select : Act n → Option Nat}
    {a : Act n} {t : Config n} {k v : Nat} (hit : r.events.get? k = some (a,t))
    (selected : select a = some v) :
    (payloadHistory r select (k+1))[(payloadHistory r select k).length]? = some v := by
  simp [payloadHistory, hit, selected]

omit [NeZero n] in
/-- Every entry of a prefix history has an earlier actual event at that rank. -/
theorem payload_origin {r : Path (Config n) (Act n)} {select : Act n → Option Nat}
    {j v : Nat} (k : Nat) (entry : (payloadHistory r select k)[j]? = some v) :
    ∃ b < k, ∃ a t, r.events.get? b = some (a,t) ∧ select a = some v ∧
      (payloadHistory r select b).length = j := by
  induction k with
  | zero => simp [payloadHistory] at entry
  | succ k ih =>
    have older (h : (payloadHistory r select k)[j]? = some v) :
        ∃ b < k+1, ∃ a t, r.events.get? b = some (a,t) ∧ select a = some v ∧
          (payloadHistory r select b).length = j := by
      obtain ⟨b, lt, a, t, hit, selected, rank⟩ := ih h
      exact ⟨b, Nat.lt_succ_of_lt lt, a, t, hit, selected, rank⟩
    cases event : r.events.get? k with
    | none => exact older (by simpa [payloadHistory,event] using entry)
    | some pair =>
      rcases pair with ⟨a,t⟩
      cases h : select a with
      | none => exact older (by simpa [payloadHistory,event,h] using entry)
      | some w =>
        simp only [payloadHistory, event, Option.bind_some, h, Option.toList_some] at entry
        by_cases rank : j < (payloadHistory r select k).length
        · rw [List.getElem?_append_left rank] at entry
          exact older entry
        · rw [List.getElem?_append_right (by omega)] at entry
          have bound := (List.getElem?_eq_some_iff.mp entry).1
          have index : (payloadHistory r select k).length = j := by simp at bound; omega
          have same : w = v := by simpa [index] using entry
          exact ⟨k, Nat.lt_succ_self k, a, t, event, same ▸ h, index⟩

theorem forward_history (r : Path (Config n) (Act n)) (i : Fin n) (k : Nat) :
    payloadHistory r (forwardedTo uid i) k =
      (payloadHistory r (receivedOn (prev i)) k).filter (fun v => decide (uid i < v)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [payloadHistory, List.filter_append, ih]
    congr 1
    cases event : r.events.get? k with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,t⟩
      cases a <;> simp [receivedOn, forwardedTo, predecessor_eq]
      next e v =>
        by_cases dest : e = prev i <;> by_cases larger : uid i < v <;> simp [dest, larger]

/-- The link delivers a prefix of its actual send history at each global cut. -/
theorem link_history_balance {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (e : Fin n) (k : Nat) :
    payloadHistory r (receivedOn e) k ++ queue (r.stateAt k) e =
      payloadHistory r (sentOn e) k := by
  induction k with
  | zero =>
    have empty : queue r.start e = [] := run.1 (.inr e)
    simp [payloadHistory, Path.stateAt, empty]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa [payloadHistory, Path.stateAt, event] using ih
    | some pair =>
      rcases pair with ⟨a,t⟩
      rw [Path.poststate event]
      have move := run.2 k a t event
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | respond | stop =>
        rw [other_queue move rfl]
        simpa [payloadHistory,receivedOn,sentOn,event] using ih
      | send d v =>
        by_cases same : d = e
        · subst d
          rw [send_queue move]
          simpa [payloadHistory,receivedOn,sentOn,event,List.append_assoc] using
            congrArg (fun xs : List Nat => xs ++ [v]) ih
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [payloadHistory,receivedOn,sentOn,event,same] using ih
      | receive d v =>
        by_cases same : d = e
        · subst d
          rw [receive_queue move] at ih
          simpa [payloadHistory,receivedOn,sentOn,event,List.append_assoc] using ih
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [payloadHistory,receivedOn,sentOn,event,same] using ih

/-- Each endpoint sends a prefix of its own ID followed by the actual
deliveries it forwarded. Stops are excluded in this accounting identity. -/
theorem outgoing_history_balance {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) (i : Fin n) (k : Nat) :
    payloadHistory r (sentOn i) k ++ (node (r.stateAt k) i).pending =
      uid i :: payloadHistory r (forwardedTo uid i) k := by
  induction k with
  | zero =>
    have init : node r.start i = ⟨[uid i], .searching⟩ := run.1 (.inl i)
    simp [payloadHistory,Path.stateAt,init]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa [payloadHistory,Path.stateAt,event] using ih
    | some pair =>
      rcases pair with ⟨a,t⟩
      rw [Path.poststate event]
      have move := run.2 k a t event
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | stop d => exact (live k d t event).elim
      | respond d u =>
        cases u
        have same : (node t i).pending = (node (r.stateAt k) i).pending := by
          by_cases eq : i = d
          · subst d
            rw [(respond_node move).2]
          · rw [other_node move eq]
        simpa [payloadHistory,sentOn,forwardedTo,event,same] using ih
      | send e v =>
        by_cases same : e = i
        · subst e
          rw [(send_node move).2.1] at ih
          simpa [payloadHistory,sentOn,forwardedTo,event,List.append_assoc] using ih
        · rw [other_node move (Ne.symm same)]
          simpa [payloadHistory,sentOn,forwardedTo,event,same] using ih
      | receive e v =>
        by_cases there : advance e 1 = i
        · subst i
          rw [receive_node move]
          have active := never_stopped run live (advance e 1) k
          by_cases bigger : uid (advance e 1) < v
          · simpa [payloadHistory,sentOn,forwardedTo,event,incoming,active,bigger,List.append_assoc]
              using congrArg (fun xs : List Nat => xs ++ [v]) ih
          · by_cases chosen : uid (advance e 1) = v ∧
                (node (r.stateAt k) (advance e 1)).status = .searching <;>
              simpa [payloadHistory,sentOn,forwardedTo,event,incoming,active,bigger,chosen] using ih
        · rw [other_node move (Ne.symm there)]
          simpa [payloadHistory,sentOn,forwardedTo,event,there] using ih

theorem receive_tag (distinct : Function.Injective uid) {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {k : Nat} {e : Fin n} {v : Nat} {t : Config n}
    (event : r.events.get? k = some (.receive e v,t)) : TagPath uid v e := by
  have safe := (ring_safe distinct).stateAt run k
  exact safe.2 e v (by rw [receive_queue (run.2 _ _ _ event)]; exact List.mem_cons_self)

theorem receive_history_tag (distinct : Function.Injective uid) {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {e : Fin n} {k v : Nat}
    (member : v ∈ payloadHistory r (receivedOn e) k) : TagPath uid v e := by
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.1 member
  obtain ⟨b,_,label,t,event,chosen,_⟩ := payload_origin k pos
  have label_eq : label = .receive e v := by
    cases label <;> simp_all [receivedOn]
  subst label
  exact receive_tag distinct run event

theorem offset_after_forward (distinct : Function.Injective uid) {e : Fin n} {v : Nat}
    (tag : TagPath uid v e) (greater : uid (advance e 1) < v) :
    tagOffset uid v (advance e 1) = tagOffset uid v e + 1 := by
  obtain ⟨o,d,inside,who,location,passed⟩ := tag
  have next : advance o (d+1) = advance e 1 := by rw [← advance_add, location]
  have depth : d+1 < n := by
    by_contra! full
    rw [show d+1=n by omega, advance_lap] at next
    rw [← next, who] at greater
    omega
  have passes (j : Nat) (positive : 0 < j) (atMost : j ≤ d+1) :
      uid (advance o j) < v := by
    by_cases earlier : j ≤ d
    · exact passed j positive earlier
    · rwa [show j=d+1 by omega, next]
  rw [tagOffset_eq distinct depth who next passes, tagOffset_eq distinct inside who location passed]

private theorem own_offset (distinct : Function.Injective uid) (i : Fin n) :
    tagOffset uid (uid i) i = 0 :=
  tagOffset_eq distinct (Nat.pos_of_ne_zero (NeZero.ne n)) rfl (advance_zero i) (by omega)

private theorem no_forwards_from_max (distinct : Function.Injective uid) {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {top : Fin n} (maximal : LCR.IsMaximum uid top) (k : Nat) :
    payloadHistory r (forwardedTo uid top) k = [] := by
  rw [forward_history]
  apply List.filter_eq_nil_iff.mpr
  intro v mem
  have tag := receive_history_tag distinct run mem
  obtain ⟨origin,_,_,value,_,_⟩ := tag
  have less := maximal origin
  rw [value] at less
  simp [show ¬ uid top < v by omega]

def OrderedOffsets (uid : Fin n → Nat) (i : Fin n) (xs : List Nat) : Prop :=
  xs.Pairwise (fun a b => tagOffset uid a i < tagOffset uid b i)

/-- In a failure-free run, sends on each edge are ordered by increasing
clockwise distance from their respective origins. -/
theorem sends_ordered (distinct : Function.Injective uid) {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) (k : Nat) (edge : Fin n) :
    OrderedOffsets uid edge (payloadHistory r (sentOn edge) k) := by
  have atOffset (d : Nat) : OrderedOffsets uid (advance top d)
      (payloadHistory r (sentOn (advance top d)) k) := by
    induction d with
    | zero =>
      rw [advance_zero]
      have bal := outgoing_history_balance run live top k
      rw [no_forwards_from_max distinct run maximal] at bal
      exact List.Pairwise.sublist (List.IsPrefix.sublist ⟨_, bal⟩) (by simp)
    | succ d ih =>
      let e := advance top d
      let i := advance top (d+1)
      have prevEq : prev i = e := prev_forward top d
      have next : advance e 1 = i := advance_add top d 1
      have received : OrderedOffsets uid e (payloadHistory r (receivedOn e) k) :=
        List.Pairwise.sublist (List.IsPrefix.sublist ⟨_, link_history_balance run e k⟩) ih
      have forwarded : payloadHistory r (forwardedTo uid i) k =
          (payloadHistory r (receivedOn e) k).filter (fun v => decide (uid i < v)) := by
        rw [forward_history, prevEq]
      have moved {v : Nat} (h : v ∈ payloadHistory r (forwardedTo uid i) k) :
          tagOffset uid v i = tagOffset uid v e + 1 := by
        rw [forwarded, List.mem_filter] at h
        have larger : uid i < v := of_decide_eq_true h.2
        have tag := receive_history_tag distinct run h.1
        rw [← next]
        exact offset_after_forward distinct tag (next ▸ larger)
      have pair : OrderedOffsets uid e (payloadHistory r (forwardedTo uid i) k) := by
        rw [forwarded]
        exact List.Pairwise.filter _ received
      have all : OrderedOffsets uid i (uid i :: payloadHistory r (forwardedTo uid i) k) := by
        refine List.pairwise_cons.mpr ⟨?_, List.Pairwise.imp_of_mem ?_ pair⟩
        · intro v h
          rw [own_offset distinct i, moved h]
          omega
        · intro v w hm hn order
          rw [moved hm, moved hn]
          exact Nat.succ_lt_succ order
      exact List.Pairwise.sublist
        (List.IsPrefix.sublist ⟨_, outgoing_history_balance run live i k⟩) all
  by_cases same : edge = top
  · simpa [same] using atOffset 0
  · obtain ⟨d,_,_,eq⟩ := reaches_before_lap top edge same
    simpa [eq] using atOffset d

theorem receives_ordered (distinct : Function.Injective uid) {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) (k : Nat) (e : Fin n) :
    OrderedOffsets uid e (payloadHistory r (receivedOn e) k) :=
  List.Pairwise.sublist (List.IsPrefix.sublist ⟨_, link_history_balance run e k⟩)
    (sends_ordered distinct run live maximal k e)

omit [NeZero n] in
theorem entry_of_prefix {xs ys : List Nat} (pref : xs <+: ys) {k v : Nat}
    (entry : xs[k]? = some v) : ys[k]? = some v := by
  obtain ⟨extra, same⟩ := pref
  rw [← same, List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1]
  exact entry

/-- Use the event index, not a payload match, to compare two occurrences. -/
theorem strict_event_offsets {r : Path (Config n) (Act n)} {select : Act n → Option Nat}
    {a b : Nat} {label₁ label₂ : Act n} {s t : Config n} {v w : Nat} {e : Fin n}
    (before : a < b) (one : r.events.get? a = some (label₁,s)) (select₁ : select label₁ = some v)
    (two : r.events.get? b = some (label₂,t)) (select₂ : select label₂ = some w)
    (ordered : OrderedOffsets uid e (payloadHistory r select (b+1))) :
    tagOffset uid v e < tagOffset uid w e := by
  have e₁ := appended_at_rank one select₁
  have e₂ := appended_at_rank two select₂
  have inside := entry_of_prefix (payloadHistory_prefix r select (show a+1 ≤ b+1 by omega)) e₁
  have le := (payloadHistory_prefix r select (show a+1 ≤ b from before)).length_le
  have count : (payloadHistory r select (a+1)).length = (payloadHistory r select a).length+1 := by
    simp [payloadHistory,one,select₁]
  have h := List.Pairwise.rel_getElem_of_lt (List.getElem?_eq_some_iff.mp inside).1
    (List.getElem?_eq_some_iff.mp e₂).1 ordered (by omega)
  rw [(List.getElem?_eq_some_iff.mp inside).2, (List.getElem?_eq_some_iff.mp e₂).2] at h
  exact h

abbrev SelectedEvent (r : Path (Config n) (Act n)) (select : Act n → Option Nat) (j : Nat) :=
  ∃ a t v, r.events.get? j = some (a,t) ∧ select a = some v

omit [NeZero n] in
theorem after_last_selected (r : Path (Config n) (Act n)) (select : Act n → Option Nat) (k : Nat) :
    ∃ a ≤ k, (a = 0 ∨ ∃ j, a = j+1 ∧ SelectedEvent r select j) ∧
      ∀ j ≥ a, j < k → ¬ SelectedEvent r select j := by
  classical
  let point (a : Nat) := a = 0 ∨ ∃ j, a = j+1 ∧ SelectedEvent r select j
  let a := Nat.findGreatest point k
  have hit : point a := Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  refine ⟨a, Nat.findGreatest_le _, hit, ?_⟩
  intro j age before selected
  have le : j+1 ≤ a := Nat.le_findGreatest (P := point) (show j+1 ≤ k from before)
    (Or.inr ⟨j,rfl,selected⟩)
  omega

omit [NeZero n] in
theorem unchanged_history {r : Path (Config n) (Act n)} {select : Act n → Option Nat}
    {a b : Nat} (le : a ≤ b) (quiet : ∀ j ≥ a, j < b → ¬ SelectedEvent r select j) :
    payloadHistory r select a = payloadHistory r select b := by
  induction le with
  | refl => rfl
  | @step k age ih =>
    have earlier := ih (fun j lo hi => quiet j lo (by omega))
    cases event : r.events.get? k with
    | none => simpa [payloadHistory,event] using earlier
    | some pair =>
      rcases pair with ⟨label,t⟩
      cases chosen : select label with
      | none => simpa [payloadHistory,event,chosen] using earlier
      | some v => exact (quiet k age (Nat.lt_succ_self _) ⟨label,t,v,event,chosen⟩).elim

omit [NeZero n] in
/-- The head removed at boundary k must have entered at its exact queue ordinal. -/
theorem head_ordinal {out ins q : List Nat} {v : Nat}
    (balance : out ++ (v :: q) = ins) : ins[out.length]? = some v := by
  rw [← balance, List.getElem?_append_right le_rfl]
  simp

omit [NeZero n] in
/-- Once all earlier removals have occurred and the target has entered, the
queue is enabled continuously until its observed removal. -/
theorem ready_after_entry {r : Path (Config n) (Act n)} {select : Act n → Option Nat}
    {ins buffer : Nat → List Nat} (balance : ∀ k, payloadHistory r select k ++ buffer k = ins k)
    (monotone : ∀ a b, a ≤ b → ins a <+: ins b) {a b k v : Nat}
    (le : a ≤ k) (entered : b ≤ k)
    (quiet : ∀ j ≥ a, j < k → ¬ SelectedEvent r select j)
    (entry : (ins b)[(payloadHistory r select k).length]? = some v) :
    buffer (max a b) ≠ [] := by
  have last : max a b ≤ k := max_le le entered
  have constant := unchanged_history last (fun j lo hi => quiet j (le_trans (Nat.le_max_left ..) lo) hi)
  have retained := entry_of_prefix (monotone b (max a b) (Nat.le_max_right ..)) entry
  intro empty
  rw [← balance (max a b), empty, List.append_nil, constant,
    List.getElem?_eq_none le_rfl] at retained
  contradiction

end DistributedAlgorithms.AsyncLCR

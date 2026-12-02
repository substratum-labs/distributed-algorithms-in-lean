import DistributedAlgorithms.IOA.DecisionNetwork
import DistributedAlgorithms.IOA.SerialFIFO
import DistributedAlgorithms.IOA.Invariants
import DistributedAlgorithms.IOA.TracePropertyComposition
import DistributedAlgorithms.IOA.TracePropertyDecomposition

/-! Lynch, Examples 8.1.1–2, 8.2.1 and 8.5.4. Ordinary trace safety for
a family of processes and directed FIFOs. Process values embed in the message
alphabet by `Sum.inl`; an extra message participates only at its channel. -/
namespace DistributedAlgorithms.IOA.ProcessChannelSafety

open DecisionNetwork (Channel)

inductive Action (I V E Y : Type) where
  | init (i : I) (v : V)
  | decide (i : I) (y : Y)
  | send (e : Channel I) (m : V ⊕ E)
  | receive (e : Channel I) (m : V ⊕ E)
  deriving DecidableEq

variable {I V E Y : Type} [DecidableEq I]
local notation "Act" => Action I V E Y
abbrev Component (I : Type) := I ⊕ Channel I

/-- The producing component and the listening component, when present. -/
def producer : Act → Option (Component I)
  | .init .. => none
  | .decide i _ => some (.inl i)
  | .send e (.inl _) => some (.inl e.val.1)
  | .send _ (.inr _) => none
  | .receive e _ => some (.inr e)

def listener : Act → Option (Component I)
  | .init i _ => some (.inl i)
  | .decide .. => none
  | .send e _ => some (.inr e)
  | .receive e (.inl _) => some (.inl e.val.2)
  | .receive _ (.inr _) => none

def interface (c : Component I) : ExternalSignature Act where
  role a := if producer a = some c then .output else if listener a = some c then .input else .absent
  noInternal _ := by split <;> first | decide | split <;> decide

/-- A process stores the last value from each source. Only an initialization
writes its own slot, since incoming edges have distinct endpoints. -/
inductive ProcessStep (f : (I → V) → Y) (i : I) (s : I → Option V) :
    Act → (I → Option V) → Prop where
  | init (v) : ProcessStep f i s (.init i v) (Function.update s i (some v))
  | receive (e : Channel I) (dst : e.val.2 = i) (v) :
      ProcessStep f i s (.receive e (.inl v)) (Function.update s e.val.1 (some v))
  | send (e : Channel I) (src : e.val.1 = i) (v) (own : s i = some v) :
      ProcessStep f i s (.send e (.inl v)) s
  | decide (x : I → V) (full : ∀ j, s j = some (x j)) :
      ProcessStep f i s (.decide i (f x)) s

def process (f : (I → V) → Y) (i : I) : Automaton (I → Option V) Act where
  role := (interface (.inl i)).role
  initial s := s = fun _ => none
  step := ProcessStep f i
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t h
    cases h <;> simp_all [interface, producer, listener]
  input_enabled := by
    intro s a h
    cases a with
    | init j v =>
      simp [interface, producer, listener] at h
      subst j
      exact ⟨_, .init v⟩
    | receive e m =>
      cases m with
      | inl v =>
        exact ⟨_, .receive e (by simpa [interface, producer, listener] using h) v⟩
      | inr => simp [interface, producer, listener] at h
    | send e m => cases m <;> simp [interface, producer, listener] at h; split at h <;> contradiction
    | decide => simp [interface, producer, listener] at h; split at h <;> contradiction

/-- Translate the two actions of a directed link to the single FIFO of Example 8.1.1. -/
def port (e : Channel I) : Act → Option (SerialFIFO.Port × (V ⊕ E))
  | .send d m => if d = e then some (.send, m) else none
  | .receive d m => if d = e then some (.receive, m) else none
  | _ => none

def fifo (e : Channel I) : Automaton (List (V ⊕ E)) Act where
  role := (interface (.inr e)).role
  initial := (SerialFIFO.single _).initial
  step s a t := ∃ p, port e a = some p ∧ (SerialFIFO.single _).step s p t
  initialized := ⟨[], rfl⟩
  step_labeled := by
    rintro s a t ⟨p, hit, _⟩
    cases a with
    | init | decide => simp [port] at hit
    | send d m | receive d m =>
      by_cases eq : d = e
      · cases m <;> simp [eq, interface, producer, listener]
      · simp [port, eq] at hit
  input_enabled := by
    intro s a h
    cases a with
    | init | decide => simp [interface, producer, listener] at h
    | receive d m =>
      cases m <;> simp [interface, producer, listener] at h <;> split at h <;> contradiction
    | send d m =>
      have eq : d = e := by cases m <;> simpa [interface, producer, listener] using h
      exact ⟨_, (.send, m), by simp [port, eq], rfl⟩

def LocalState (V E : Type) : Component I → Type
  | .inl _ => I → Option V
  | .inr _ => List (V ⊕ E)

def family (f : (I → V) → Y) (c : Component I) : Automaton (LocalState V E c) Act :=
  match c with
  | .inl i => process f i
  | .inr e => fifo e

theorem family_role (f : (I → V) → Y) (c : Component I) :
    (family (E := E) f c).role = (interface c).role := by cases c <;> rfl

theorem compatible [Fintype I] (f : (I → V) → Y) : FamilyCompatible (family (E := E) f) where
  pairwise i j ne a := by
    rw [family_role, family_role]
    refine ⟨?_, fun h => ((interface i).noInternal a h).elim,
      fun h => ((interface j).noInternal a h).elim⟩
    simp [interface]
    grind
  finite_participation a := by
    classical
    exact ⟨(Finset.univ.filter (fun c => (family f c).role a ≠ .absent)).toList, by simp⟩

/-- Strip the port and keep exactly the messages sent or received on this edge. -/
def sent (e : Channel I) : Act → Option (V ⊕ E)
  | .send d m => if d = e then some m else none
  | _ => none

def received (e : Channel I) : Act → Option (V ⊕ E)
  | .receive d m => if d = e then some m else none
  | _ => none

/-- A test at a finite boundary. For a process only a final decision needs a
new witness. At a channel the ordered receive list must prefix the send list. -/
def boundary : Component I → List Act → Prop
  | .inl i, xs => ∀ h y, xs = h ++ [.decide i y] → ∃ v, Action.init i v ∈ h
  | .inr e, xs => xs.filterMap (received e) <+: xs.filterMap (sent e)

def property (c : Component I) : TraceProperty Act where
  sig := interface c
  accepts w := w.Over (interface c).external ∧ ∀ xs, Word.ofList xs ≤ w → boundary c xs
  accepts_over := And.left

/-- Every finite prefix checked at a limit already lies in one chain member.
This includes the case where the observable chain eventually stops growing. -/
theorem property_isSafety (c : Component I) : (property (V := V) (E := E) (Y := Y) c).IsSafety where
  nonempty := by
    refine ⟨Word.ofList [], (Word.over_ofList_iff ..).2 (by simp), fun xs pre => ?_⟩
    have hx := (Word.ofList_le_ofList_iff ..).1 pre
    obtain rfl : xs = [] := by simpa using hx
    cases c <;> simp [boundary]
  prefixClosed := fun ⟨over, cuts⟩ pre =>
    ⟨Word.over_of_prefix pre over, fun xs h => cuts xs (h.trans pre)⟩
  limitClosed xs inc accepted w limit := by
    constructor
    · intro i a hit
      obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit i a).1 hit
      exact (accepted n).1 i a hn
    · intro h pre
      obtain ⟨n, hn⟩ := Word.exists_stage_of_ofList_le_isLUB inc limit pre
      exact (accepted n).2 h hn

private theorem split_execution {A : Automaton S α} {s t xs ys}
    (run : Execution A s (xs ++ ys) t) :
    ∃ u, Execution A s xs u ∧ Execution A u ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil _, run⟩
  | cons a xs ih =>
    cases run with
    | cons step rest =>
      obtain ⟨u, left, right⟩ := ih rest
      exact ⟨u, .cons step left, right⟩

/-- Read a finite execution backwards from a filled own slot. A receive can
overwrite a different slot, while sends and decisions leave the vector alone. -/
theorem own_slot_origin {f : (I → V) → Y} {i s t xs}
    (run : Execution (process (E := E) f i) s xs t) (filled : t i ≠ none) :
    s i ≠ none ∨ ∃ v, Action.init i v ∈ xs := by
  induction run with
  | nil => exact Or.inl filled
  | @cons s t u a xs step _ ih =>
    rcases ih filled with prev | ⟨v, mem⟩
    · cases step with
      | init v => exact Or.inr ⟨v, List.mem_cons_self⟩
      | receive e dst v =>
        have ne : i ≠ e.val.1 := dst ▸ Ne.symm e.property
        exact Or.inl (by simpa [Function.update_of_ne ne] using prev)
      | send | decide => exact Or.inl prev
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ mem⟩

theorem process_boundary {f : (I → V) → Y} {i s t xs}
    (start : (process (E := E) f i).initial s) (run : Execution (process (E := E) f i) s xs t) :
    boundary (.inl i) xs := by
  intro h y eq
  subst xs
  obtain ⟨u, before, after⟩ := split_execution run
  cases after with
  | cons step _ =>
    cases step with
    | decide x full =>
      exact (own_slot_origin before (by simp [full])).resolve_left (by simp [show s = _ from start])

/-- Conservation for an arbitrary fragment, including the queue at each end.
This equation records the exact sequence of labels with duplicates. -/
theorem queue_balance {e : Channel I} {s t xs}
    (run : Execution (fifo (V := V) (E := E) (Y := Y) e) s xs t) :
    s ++ xs.filterMap (sent e) = xs.filterMap (received e) ++ t := by
  induction run with
  | nil => simp
  | @cons s u t a xs step _ ih =>
    obtain ⟨p, hit, st⟩ := step
    cases a with
    | init | decide => simp [port] at hit
    | send d m =>
      by_cases eq : d = e
      · obtain rfl : p = _ := (by simpa [port, eq] using hit.symm : p = (.send, m))
        change u = s ++ [m] at st
        simpa [List.filterMap_cons, sent, received, eq, st, List.append_assoc] using ih
      · simp [port, eq] at hit
    | receive d m =>
      by_cases eq : d = e
      · obtain rfl : p = _ := (by simpa [port, eq] using hit.symm : p = (.receive, m))
        have head : s = m :: u := st.2
        simp [List.filterMap_cons, sent, received, eq, head, ih]
      · simp [port, eq] at hit

theorem interface_matches (f : (I → V) → Y) (c : Component I) :
    (property c).sig.Matches (family (E := E) f c) := by
  rw [ExternalSignature.Matches, family_role]
  exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Local ordinary satisfaction from finite transition induction and safety. -/
theorem local_satisfies (f : (I → V) → Y) (c : Component I) :
    (property c).Satisfies (family (E := E) f c) := by
  refine ⟨interface_matches f c, (TraceProperty.finiteTrace_iff_all_traces (property_isSafety c) _).1 ?_⟩
  rintro _ ⟨s, t, xs, start, run, rfl⟩
  have visible : ∀ a ∈ xs, external (family f c) a = true := by
    clear start
    induction run with
    | nil => simp
    | cons step _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · have ha := (family f c).step_labeled step
        rw [family_role] at ha
        have ni := (interface c).noInternal b
        unfold external
        rw [family_role]
        cases hr : (interface c).role b <;> simp_all
      · exact ih b mem
  rw [trace, List.filter_eq_self.mpr visible]
  refine ⟨(Word.over_ofList_iff ..).2 ?_, fun h pre => ?_⟩
  · change ∀ a ∈ xs, (property c).sig.external a = true
    rw [(interface_matches f c).external_eq]
    exact visible
  · obtain ⟨rest, eq⟩ := (Word.ofList_le_ofList_iff ..).1 pre
    obtain ⟨u, left, _⟩ := split_execution (eq ▸ run)
    cases c with
    | inl i => exact process_boundary start left
    | inr e =>
      change s = [] at start
      exact ⟨u, by simpa [start] using (queue_balance left).symm⟩

variable [Fintype I]

noncomputable abbrev network (f : (I → V) → Y) :=
  familyProduct (family (E := E) f) (compatible f)

/-- Extra sends are environment inputs to the channel. Extra receives still
have an output owner. Every ambient action is observable in this product. -/
theorem network_role (f : (I → V) → Y) (a : Act) :
    (network f).role a = if (producer a).isSome then .output else .input := by
  change familyRole _ _ = _
  cases hp : producer a with
  | some c =>
    have out : ∃ d, (family f d).role a = .output :=
      ⟨c, by simp [family_role, interface, hp]⟩
    simp [familyRole, out]
  | none =>
    have ls : ∃ c, listener a = some c := by
      cases a with
      | init => exact ⟨_, rfl⟩
      | send e m => exact ⟨_, rfl⟩
      | decide | receive => contradiction
    obtain ⟨c, hc⟩ := ls
    have inp : ∃ d, (family f d).role a = .input :=
      ⟨c, by simp [family_role, interface, hp, hc]⟩
    have noOut : ¬ ∃ d, (family f d).role a = .output := by
      rintro ⟨d, hd⟩
      simp [family_role, interface, hp] at hd
      split at hd <;> contradiction
    have noInt : ¬ ∃ d, (family f d).role a = .internal := by
      rintro ⟨d, hd⟩
      exact (interface d).noInternal a (family_role f d ▸ hd)
    simp [familyRole, noOut, noInt, inp]

/-- Read the merged timing state one component at a time. Its queues carry
only process values, embedded in the common message alphabet. -/
def coordinates (s : DecisionNetwork.State I V) : (c : Component I) → LocalState V E c
  | .inl i => fun j => s.entry (i,j)
  | .inr e => (s.queue e).map Sum.inl

def embed : DecisionNetwork.Action I V Y → Act
  | .init i v => .init i v
  | .send e v => .send e (.inl v)
  | .deliver e v => .receive e (.inl v)
  | .decide i y => .decide i y

theorem empty_initial (f : (I → V) → Y) :
    (network (E := E) f).initial (coordinates (DecisionNetwork.empty I V)) := by
  intro c
  cases c <;> rfl

omit [Fintype I] in
private theorem write_row (s : DecisionNetwork.State I V) (d j : I) (v : V) (k : I) :
    (fun l => (s.write (d,j) v).entry (k,l)) =
      if k = d then Function.update (fun l => s.entry (k,l)) j (some v)
      else fun l => s.entry (k,l) := by
  funext l
  by_cases h : k = d <;> by_cases h' : l = j <;>
    simp [DecisionNetwork.State.write, Function.update, h, h']

/-- Each merged step of the timing example is a synchronized family step
on the embedded values. Coordinates outside its interface stay fixed. -/
theorem merged_step {f : (I → V) → Y} {s t a} (st : DecisionNetwork.Step f s a t) :
    (network (E := E) f).step (coordinates s) (embed a) (coordinates t) := by
  refine ⟨?_, fun c => ?_⟩
  · change (network f).role (embed a) ≠ .absent
    rw [network_role]
    split <;> decide
  · cases st with
    | init i v =>
      cases c with
      | inl k =>
        by_cases h : k = i
        · subst k
          simpa [Participates, family, process, embed, interface, producer, listener,
            coordinates, write_row] using (ProcessStep.init (E := E) (f := f) (i := i) (s := fun j => s.entry (i,j)) v)
        · simp [Participates, family, process, embed, interface, producer, listener,
            coordinates, write_row, h, Ne.symm h]
          rfl
      | inr e => rfl
    | send e v own =>
      cases c with
      | inl k =>
        by_cases h : e.val.1 = k
        · subst k
          simpa [Participates, family, process, embed, interface, producer, coordinates,
            DecisionNetwork.State.enqueue] using
            (ProcessStep.send (E := E) (f := f) (s := fun j => s.entry (e.val.1,j)) e rfl v own)
        · simp [Participates, family, process, embed, interface, producer, listener,
            coordinates, DecisionNetwork.State.enqueue, h]
          rfl
      | inr d =>
        by_cases h : d = e
        · subst d
          rw [Participates, ite_eq_right (by simp [family_role, embed, interface, producer, listener])]
          exact ⟨(.send, .inl v), by simp [embed, port], by simp [SerialFIFO.single,
            SerialFIFO.channel, coordinates, DecisionNetwork.State.enqueue]⟩
        · simp [Participates, family, fifo, embed, interface, producer, listener,
            coordinates, DecisionNetwork.State.enqueue, h, Ne.symm h]
          rfl
    | deliver e v tail head =>
      cases c with
      | inl k =>
        by_cases h : k = e.val.2
        · subst k
          simpa [Participates, family, process, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, write_row] using
            (ProcessStep.receive (E := E) (f := f) (s := fun j => s.entry (e.val.2,j)) e rfl v)
        · simp [Participates, family, process, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, write_row, h, Ne.symm h]
          rfl
      | inr d =>
        by_cases h : d = e
        · subst d
          rw [Participates, ite_eq_right (by simp [family_role, embed, interface, producer, listener])]
          exact ⟨(.receive, .inl v), by simp [embed, port],
            rfl, by simp [coordinates, DecisionNetwork.State.receive, head]⟩
        · simp [Participates, family, fifo, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, h, Ne.symm h]
          rfl
    | decide i x full =>
      cases c with
      | inl k =>
        by_cases h : i = k
        · subst k
          simpa [Participates, family, process, embed, interface, producer, coordinates] using
            (ProcessStep.decide (E := E) (f := f) (i := i) (s := fun j => s.entry (i,j)) x full)
        · simp [Participates, family, process, embed, interface, producer, listener, h]
      | inr e => rfl

/-- Example 8.5.4 uses the ordinary clause of Theorem 8.10. -/
theorem product_satisfies (f : (I → V) → Y) :
    (TraceProperty.product property (ExternalSignature.familyCompatible_of_matches
      (compatible (E := E) f) (interface_matches f))).Satisfies (network f) :=
  TraceProperty.satisfies_product (compatible f) (local_satisfies f)

/-- Filtering a finite global prefix gives a prefix of that component's word,
even when an infinite global word has a finite projection. -/
theorem projected_boundary {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (c : Component I) {xs : List Act} (pre : Word.ofList xs ≤ w) :
    boundary c (xs.filter (interface c).external) := by
  have accepted := ((product_satisfies f).2 w tr).2 c
  apply accepted.2
  change Word.ofList (xs.filter (interface c).external) ≤ w.filter (interface c).external
  simpa only [Word.filter_ofList] using
    (show (Word.ofList xs).filter (interface c).external ≤ w.filter (interface c).external from
      Word.filterMap_mono _ pre)

/-- Index the decision and its witness in the *unfiltered* observation. -/
theorem decision_precedence {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (i : I) (k : Nat) (y : Y) (hit : w.get? k = some (.decide i y)) :
    ∃ j < k, ∃ v, w.get? j = some (.init i v) := by
  let xs := w.finiteCut (k+1)
  have cut := w.isLUB_finiteCuts.1 (Set.mem_range_self (k+1))
  have hk : xs[k]? = some (.decide i y) := by simpa [xs, Word.get?_finiteCut] using hit
  obtain ⟨lt, atK⟩ := List.getElem?_eq_some_iff.mp hk
  have pre := (Word.ofList_le_ofList_iff (xs.take (k+1)) xs).2 (List.take_prefix ..)
  have test := projected_boundary tr (.inl i) (pre.trans cut)
  have last : (xs.take (k+1)).filter (interface (.inl i)).external =
      (xs.take k).filter (interface (.inl i)).external ++ [.decide i y] := by
    simp [List.take_succ_eq_append_getElem lt, atK, interface, ExternalSignature.external, producer]
  obtain ⟨v, hv⟩ := test _ y last
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_filter.1 hv).1
  have bound := (List.getElem?_eq_some_iff.mp hj).1
  have before : j < k := lt_of_lt_of_le bound (List.length_take_le ..)
  exact ⟨j, before, v, cut (show xs[j]? = _ from (List.getElem?_take_of_lt before).symm.trans hj)⟩

/-- The same witness is present within any finite prefix containing the decision. -/
theorem decision_at_prefix {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    {xs : List Act} (pre : Word.ofList xs ≤ w) (i : I) (k : Nat) (y : Y)
    (hit : xs[k]? = some (.decide i y)) : ∃ j < k, ∃ v, xs[j]? = some (.init i v) := by
  obtain ⟨j, before, v, init⟩ := decision_precedence tr i k y (pre hit)
  have bound : j < xs.length := before.trans (List.getElem?_eq_some_iff.mp hit).1
  have present := List.getElem?_eq_getElem bound
  exact ⟨j, before, v, present.trans ((pre present).symm.trans init)⟩

omit [Fintype I] in
/-- Filtering through an interface leaves a message extractor unchanged if it sees every selected label. -/
private theorem message_filter (e : Channel I) (xs : List Act)
    (g : Act → Option (V ⊕ E)) (keep : ∀ a, g a ≠ none → (interface (.inr e)).external a) :
    (xs.filter (interface (.inr e)).external).filterMap g = xs.filterMap g := by
  rw [List.filterMap_filter]
  congr 1
  funext a
  by_cases h : g a = none <;> simp [*]

/-- At every finite global boundary the two lists are taken from that very
prefix. Later sends cannot account for messages already received. -/
theorem fifo_at_prefix {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (e : Channel I) {xs : List Act} (pre : Word.ofList xs ≤ w) :
    xs.filterMap (received e) <+: xs.filterMap (sent e) := by
  have test := projected_boundary tr (.inr e) pre
  simp only [boundary] at test
  rw [message_filter, message_filter] at test
  · exact test
  · intro a h
    cases a with
    | send d m =>
      obtain rfl : d = e := by simpa [sent] using h
      cases m <;> simp [interface, ExternalSignature.external, producer, listener]
    | _ => simp [sent] at h
  · intro a h
    cases a with
    | receive d m =>
      obtain rfl : d = e := by simpa [received] using h
      cases m <;> simp [interface, ExternalSignature.external, producer, listener]
    | _ => simp [received] at h

/-- The projected receive word is the least upper bound of the projected
finite cuts. Every one is bounded by the same complete send word. -/
theorem fifo_complete {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (e : Channel I) : w.filterMap (received e) ≤ w.filterMap (sent e) := by
  apply (Word.isLUB_filterMap (received e) w.finiteCut_mono w.isLUB_finiteCuts).2
  rintro _ ⟨n, rfl⟩
  have pre := w.isLUB_finiteCuts.1 (Set.mem_range_self n)
  have lists := (Word.ofList_le_ofList_iff ..).2 (fifo_at_prefix tr e pre)
  exact (by simpa only [Word.filterMap_ofList] using lists :
    (Word.ofList (w.finiteCut n)).filterMap (received e) ≤
      (Word.ofList (w.finiteCut n)).filterMap (sent e)).trans (Word.filterMap_mono _ pre)

/-- Example 8.5.4, stated on the actual positions and message subsequences of
an ordinary product trace. An infinite left prefix agrees everywhere. -/
theorem trace_safety {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w) :
    (∀ i k y, w.get? k = some (.decide i y) → ∃ j < k, ∃ v, w.get? j = some (.init i v)) ∧
    (∀ e xs, Word.ofList xs ≤ w → xs.filterMap (received e) <+: xs.filterMap (sent e)) ∧
    (∀ e, Word.IsPrefix (w.filterMap (received e)) (w.filterMap (sent e))) :=
  ⟨decision_precedence tr, fun e _ => fifo_at_prefix tr e, fifo_complete tr⟩

end DistributedAlgorithms.IOA.ProcessChannelSafety

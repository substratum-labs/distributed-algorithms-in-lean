import Mathlib.Tactic
import Mathlib.Data.Nat.Pairing

/-!
# Receiver reset over reliable FIFO links

Lynch, *Distributed Algorithms*, §22.5.1, Theorem 22.13. One receiver crash
and immediate recovery suffice. The application observes delivery as a separate
action and does not send feedback. A reset can choose any receiver start state.
-/

namespace DistributedAlgorithms.IOA.CrashResetLink

inductive Action (M F B : Type)
  | submit (m : M)
  | emit (m : M)
  | sendForward (p : F)
  | receiveForward (p : F)
  | sendBack (p : B)
  | receiveBack (p : B)
  | senderLocal (event : Nat)
  | receiverLocal (event : Nat)
  | resetReceiver
  | idle

variable {S R M F B : Type}

/-- Local relations can be nondeterministic and have unbounded state and packets.
The receive relations are input-enabled because the physical link can deliver. -/
structure Protocol (S R M F B : Type) where
  senderStart : S
  receiverStart : R → Prop
  recoveryAvailable : ∃ r, receiverStart r
  submit : S → M → S → Prop
  submitEnabled : ∀ s m, ∃ s', submit s m s'
  emit : R → M → R → Prop
  sendForward : S → F → S → Prop
  receiveForward : R → F → R → Prop
  forwardEnabled : ∀ r p, ∃ r', receiveForward r p r'
  sendBack : R → B → R → Prop
  receiveBack : S → B → S → Prop
  backEnabled : ∀ s p, ∃ s', receiveBack s p s'
  senderLocal : S → Nat → S → Prop
  receiverLocal : R → Nat → R → Prop
  endpointTask : Action M F B → Nat

structure Config (S R F B : Type) where
  sender : S
  receiver : R
  forward : List F
  back : List B

def initial (P : Protocol S R M F B) (r : R) : Config S R F B :=
  ⟨P.senderStart, r, [], []⟩

variable (P : Protocol S R M F B)

/-- Application delivery changes only receiver memory. Each wire appends at
its tail and consumes at its head. No transition loses or duplicates a packet. -/
inductive Step : Config S R F B → Action M F B → Config S R F B → Prop
  | submit (c m s) : P.submit c.sender m s →
      Step c (.submit m) { c with sender := s }
  | emit (c m r) : P.emit c.receiver m r →
      Step c (.emit m) { c with receiver := r }
  | sendForward (c p s) : P.sendForward c.sender p s →
      Step c (.sendForward p) { c with sender := s, forward := c.forward ++ [p] }
  | receiveForward (c p r tail) : c.forward = p :: tail → P.receiveForward c.receiver p r →
      Step c (.receiveForward p) { c with receiver := r, forward := tail }
  | sendBack (c p r) : P.sendBack c.receiver p r →
      Step c (.sendBack p) { c with receiver := r, back := c.back ++ [p] }
  | receiveBack (c p s tail) : c.back = p :: tail → P.receiveBack c.sender p s →
      Step c (.receiveBack p) { c with sender := s, back := tail }
  | senderLocal (c event s) : P.senderLocal c.sender event s →
      Step c (.senderLocal event) { c with sender := s }
  | receiverLocal (c event r) : P.receiverLocal c.receiver event r →
      Step c (.receiverLocal event) { c with receiver := r }
  | resetReceiver (c r) : P.receiverStart r →
      Step c .resetReceiver { c with receiver := r }
  | idle (c) : Step c .idle c

/-- 0 and 1 are the exclusive wire-service tasks. Endpoint tasks can have
any countable grouping, including a distinction between send and output. -/
def task (a : Action M F B) : Option Nat :=
  match a with
  | .submit _ | .resetReceiver | .idle => none
  | .receiveForward _ => some 0
  | .receiveBack _ => some 1
  | _ => some (P.endpointTask a + 2)

def Enabled (t : Nat) (c : Config S R F B) : Prop :=
  ∃ a d, task P a = some t ∧ Step P c a d

structure Run where
  state : Nat → Config S R F B
  action : Nat → Action M F B
  legal : ∀ n, Step P (state n) (action n) (state (n + 1))

/-- Continuous enablement cannot leave a task unserved forever. -/
def Run.Fair (e : Run P) : Prop :=
  ∀ t k, (∀ n ≥ k, Enabled P t (e.state n)) →
    ∃ n ≥ k, task P (e.action n) = some t

def Action.IsSubmission : Action M F B → Prop
  | .submit _ => True
  | _ => False

def Action.IsDelivery : Action M F B → Prop
  | .emit _ => True
  | _ => False

def Run.NoInput (e : Run P) : Prop :=
  ∀ n, ¬(e.action n).IsSubmission ∧ e.action n ≠ .resetReceiver

theorem fair_suffix (c : Config S R F B) :
    ∃ e : Run P, e.state 0 = c ∧ e.Fair P ∧ e.NoInput P := by
  classical
  let next : Nat → Config S R F B → Action M F B × Config S R F B := fun n d =>
    if h : Enabled P n.unpair.1 d then
      (h.choose, h.choose_spec.choose)
    else (.idle, d)
  have valid (n d) : Step P d (next n d).1 (next n d).2 := by
    unfold next
    split
    next h => exact h.choose_spec.choose_spec.2
    next => exact .idle _
  let states : Nat → Config S R F B := Nat.rec c (fun n d => (next n d).2)
  refine ⟨⟨states, fun n => (next n (states n)).1, fun n => valid n (states n)⟩, rfl, ?_, ?_⟩
  · intro t k enabled
    let n := Nat.pair t k
    have bound : k ≤ n := Nat.right_le_pair _ _
    have selected : n.unpair.1 = t := by simp [n]
    have ready : Enabled P n.unpair.1 (states n) := selected.symm ▸ enabled n bound
    refine ⟨n, bound, ?_⟩
    simpa only [next, dite_eq_left ready, selected] using ready.choose_spec.choose_spec.1
  · intro n
    change ¬(next n (states n)).1.IsSubmission ∧ (next n (states n)).1 ≠ .resetReceiver
    unfold next
    split
    next h =>
      have selected := h.choose_spec.choose_spec.1
      change ¬h.choose.IsSubmission ∧ h.choose ≠ .resetReceiver
      generalize h.choose = event at selected ⊢
      cases event <;> simp_all [task, Action.IsSubmission]
    next => simp [Action.IsSubmission]

/-- The same recovery choice erases the only state changed by the delivery.
In particular, neither physical FIFO loses any of its contents. -/
theorem reset_after_emit {c d : Config S R F B} {m : M} {r : R}
    (delivery : Step P c (.emit m) d) (start : P.receiverStart r) :
    Step P c .resetReceiver { c with receiver := r } ∧
      Step P d .resetReceiver { c with receiver := r } := by
  cases delivery
  exact ⟨.resetReceiver _ _ start, .resetReceiver _ _ start⟩

/-- Replace the action at cut k with a boundary step, then run a suffix
starting at the poststate of that boundary step. -/
def splice (prior suffix : Run P) (k : Nat) (boundary : Action M F B)
    (link : Step P (prior.state k) boundary (suffix.state 0)) : Run P where
  state n := if n ≤ k then prior.state n else suffix.state (n - (k + 1))
  action n := if n < k then prior.action n else if n = k then boundary
    else suffix.action (n - (k + 1))
  legal n := by
    by_cases h : n < k
    · simpa [ite_eq_left h, ite_eq_left (by omega : n ≤ k), ite_eq_left (by omega : n + 1 ≤ k)] using
        prior.legal n
    by_cases eq : n = k
    · subst n
      simpa using link
    have late : k + 1 ≤ n := by omega
    simp only [ite_eq_right h, ite_eq_right eq, ite_eq_right (by omega : ¬n ≤ k), ite_eq_right (by omega : ¬n + 1 ≤ k)]
    rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega]
    exact suffix.legal _

@[simp] theorem splice_past (p q : Run P) (k) (a) (h) (n) :
    (splice P p q k a h).action (k + 1 + n) = q.action n := by
  simp [splice, show ¬k + 1 + n < k by omega, show k + 1 + n ≠ k by omega]

theorem splice_fair (p q : Run P) (k) (a) (h) (fair : q.Fair P) :
    (splice P p q k a h).Fair P := by
  intro taskId bound continuous
  have enabled (n : Nat) (hn : bound ≤ n) : Enabled P taskId (q.state n) := by
    have hit := continuous (k + 1 + n) (by omega)
    simpa [splice, show ¬k + 1 + n ≤ k by omega] using hit
  obtain ⟨n, hn, occurs⟩ := fair taskId bound enabled
  exact ⟨k + 1 + n, by omega, by simpa only [splice_past] using occurs⟩

def Run.AtMostOneReset (e : Run P) : Prop :=
  ∀ i j, e.action i = .resetReceiver → e.action j = .resetReceiver → i = j

theorem splice_only_reset (p q : Run P) (k)
    (link : Step P (p.state k) .resetReceiver (q.state 0))
    (before : ∀ n < k, p.action n ≠ .resetReceiver) (closed : q.NoInput P) :
    (splice P p q k .resetReceiver link).AtMostOneReset P := by
  have only (n : Nat) (hit : (splice P p q k .resetReceiver link).action n = .resetReceiver) :
      n = k := by
    by_contra ne
    by_cases lt : n < k
    · exact before n lt (by simpa [splice, lt] using hit)
    · exact (closed (n - (k + 1))).2 (by simpa [splice, lt, ne] using hit)
  exact fun i j hi hj => (only i hi).trans (only j hj).symm

/-- A reliable FIFO service must at least deliver the sole submitted payload
once on every fair run that begins with that submission. Reset does not
cancel the obligation. The only other input allowed is a single receiver reset. -/
def OneSubmissionService : Prop :=
  ∀ (e : Run P) (m : M) (r : R),
    P.receiverStart r → e.state 0 = initial P r →
    e.action 0 = .submit m → (∀ n > 0, ¬(e.action n).IsSubmission) →
    e.AtMostOneReset P → e.Fair P → ∃ i, e.action i = .emit m ∧
      ∀ j, (e.action j).IsDelivery → j = i

theorem no_reliable_fifo (m : M) : ¬ OneSubmissionService P := by
  classical
  intro service
  obtain ⟨r, hr⟩ := P.recoveryAvailable
  let c : Config S R F B := initial P r
  obtain ⟨s, hs⟩ := P.submitEnabled c.sender m
  obtain ⟨q, hq, qfair, qclosed⟩ := fair_suffix P { c with sender := s }
  let p : Run P :=
    { state := fun n => match n with | 0 => c | n+1 => q.state n
      action := fun n => match n with | 0 => .submit m | n+1 => q.action n
      legal := by
        intro n
        cases n with
        | zero =>
          change Step P c (.submit m) (q.state 0)
          rw [hq]
          exact .submit c m s hs
        | succ n => exact q.legal n }
  have pclosed (n : Nat) (hn : 0 < n) : ¬(p.action n).IsSubmission := by
    cases n with
    | zero => omega
    | succ n => exact (qclosed n).1
  have pfair : p.Fair P := by
    intro t k continuous
    obtain ⟨n, hn, occurs⟩ := qfair t k fun n hn => continuous (n + 1) (by omega)
    exact ⟨n + 1, by omega, occurs⟩
  have pNoReset (n : Nat) : p.action n ≠ .resetReceiver := by
    cases n with
    | zero => simp [p]
    | succ n => exact (qclosed n).2
  obtain ⟨i, hi, unique⟩ := service p m r hr rfl rfl pclosed
    (fun n _ hn _ => (pNoReset n hn).elim) pfair
  have ipos : 0 < i := by
    cases i with
    | zero => simp [p] at hi
    | succ => omega
  have delivery : Step P (p.state i) (.emit m) (p.state (i + 1)) := hi ▸ p.legal i
  let reset := { p.state i with receiver := r }
  obtain ⟨left, right⟩ := reset_after_emit P delivery hr
  obtain ⟨suffix, start, fair, closed⟩ := fair_suffix P reset
  let before := splice P p suffix i .resetReceiver (start.symm ▸ left)
  let after := splice P p suffix (i + 1) .resetReceiver (start.symm ▸ right)
  have zero (k : Nat) (hk : 0 < k) (link : Step P (p.state k) .resetReceiver (suffix.state 0)) :
      (splice P p suffix k .resetReceiver link).state 0 = initial P r ∧
      (splice P p suffix k .resetReceiver link).action 0 = .submit m := by
    simp [splice, hk, p, c]
  have one (k : Nat) (link : Step P (p.state k) .resetReceiver (suffix.state 0))
      (n : Nat) (hn : 0 < n) :
      ¬((splice P p suffix k .resetReceiver link).action n).IsSubmission := by
    by_cases lt : n < k
    · simpa [splice, lt] using pclosed n hn
    by_cases eq : n = k
    · simp [splice, eq, Action.IsSubmission]
    simpa [splice, lt, eq] using (closed (n - (k + 1))).1
  obtain ⟨j, hj, _⟩ :=
    service before m r hr (zero i ipos _).1 (zero i ipos _).2 (one i _)
      (splice_only_reset P p suffix i _ (fun n _ => pNoReset n) closed)
      (splice_fair P p suffix i _ _ fair)
  have late : i < j := by
    by_contra! h
    rcases lt_or_eq_of_le h with lt | eq
    · have old : p.action j = .emit m := by simpa [before, splice, lt] using hj
      have same := unique j (by simp [old, Action.IsDelivery])
      omega
    · subst j
      simp [before, splice] at hj
  let j' := i + 2 + (j - (i + 1))
  have fromSuffix : suffix.action (j - (i + 1)) = .emit m := by
    simpa [before, splice, show ¬j < i by omega, show j ≠ i by omega] using hj
  have later : after.action j' = .emit m := by
    simpa only [after, j', splice_past] using fromSuffix
  have earlier : after.action i = .emit m := by simpa [after, splice] using hi
  obtain ⟨first, _, only⟩ := service after m r hr
    (zero (i + 1) (by omega) _).1 (zero (i + 1) (by omega) _).2 (one (i + 1) _)
    (splice_only_reset P p suffix (i + 1) _ (fun n _ => pNoReset n) closed)
    (splice_fair P p suffix (i + 1) _ _ fair)
  have firstEq := only i (by simp [earlier, Action.IsDelivery])
  have laterEq := only j' (by simp [later, Action.IsDelivery])
  dsimp [j'] at laterEq
  omega

/-- Generic specification of a reliable FIFO wire served by a dedicated fair task. -/
private structure WireSpec (P : Protocol S R M F B) (W : Type) where
  queue : Config S R F B → List W
  wireTask : Nat
  recv : W → Action M F B
  enabled_of_cons : ∀ c p tail, queue c = p :: tail → Enabled P wireTask c
  step_nonService : ∀ {c a d}, Step P c a d → task P a ≠ some wireTask →
    ∃ extra, queue d = queue c ++ extra
  step_service : ∀ {c a d}, Step P c a d → task P a = some wireTask →
    ∃ p, a = recv p ∧ queue c = p :: queue d

/-- Forward physical wire (sender to receiver, task 0). -/
private def forwardWire (P : Protocol S R M F B) : WireSpec P F where
  queue := Config.forward
  wireTask := 0
  recv := Action.receiveForward
  enabled_of_cons := fun c p tail hq => by
    obtain ⟨r', hr'⟩ := P.forwardEnabled c.receiver p
    exact ⟨.receiveForward p, { c with receiver := r', forward := tail }, rfl,
      Step.receiveForward c p r' tail hq hr'⟩
  step_nonService := by
    intro c a d legal notServed
    cases legal with
    | sendForward p _ _ => exact ⟨[p], rfl⟩
    | receiveForward => exact (notServed rfl).elim
    | _ => exact ⟨[], by simp⟩
  step_service := by
    intro c a d legal served
    cases legal with
    | receiveForward p _ _ queueEq _ => exact ⟨p, rfl, queueEq⟩
    | _ => simp [task] at served


/-- Back physical wire (receiver to sender, task 1). -/
private def backWire (P : Protocol S R M F B) : WireSpec P B where
  queue := Config.back
  wireTask := 1
  recv := Action.receiveBack
  enabled_of_cons := fun c p tail hq => by
    obtain ⟨s', hs'⟩ := P.backEnabled c.sender p
    exact ⟨.receiveBack p, { c with sender := s', back := tail }, rfl,
      Step.receiveBack c p s' tail hq hs'⟩
  step_nonService := by
    intro c a d legal notServed
    cases legal with
    | sendBack p _ _ => exact ⟨[p], rfl⟩
    | receiveBack => exact (notServed rfl).elim
    | _ => exact ⟨[], by simp⟩
  step_service := by
    intro c a d legal served
    cases legal with
    | receiveBack p _ _ queueEq _ => exact ⟨p, rfl, queueEq⟩
    | _ => simp [task] at served



/-- Number of services of a given task in the first `offset` steps from cut `k`. -/
def Run.serviceCount (e : Run P) (t k : Nat) : Nat → Nat
  | 0 => 0
  | offset + 1 =>
    if task P (e.action (k + offset)) = some t then e.serviceCount t k offset + 1
    else e.serviceCount t k offset

private theorem WireSpec.pending_prefix {P : Protocol S R M F B} {W : Type} (w : WireSpec P W) (e : Run P) (k offset : Nat) :
    ∃ extra, w.queue (e.state (k + offset)) =
      (w.queue (e.state k)).drop (e.serviceCount P w.wireTask k offset) ++ extra := by
  induction offset with
  | zero => exact ⟨[], by simp [Run.serviceCount]⟩
  | succ offset ih =>
    obtain ⟨extra, earlier⟩ := ih
    by_cases served : task P (e.action (k + offset)) = some w.wireTask
    · obtain ⟨p, _, after⟩ := w.step_service (e.legal (k + offset)) served
      simp only [Run.serviceCount, ite_eq_left served]
      rw [List.drop_add_one_eq_tail_drop]
      cases h : (w.queue (e.state k)).drop (e.serviceCount P w.wireTask k offset) with
      | nil => exact ⟨w.queue (e.state (k + offset + 1)), rfl⟩
      | cons head pending =>
        rw [h, List.cons_append] at earlier
        rw [earlier] at after
        exact ⟨extra, (List.cons.inj after).2.symm⟩
    · obtain ⟨new, after⟩ := w.step_nonService (e.legal (k + offset)) served
      simp only [Run.serviceCount, ite_eq_right served]
      exact ⟨extra ++ new, by rw [← Nat.add_assoc, after, earlier, List.append_assoc]⟩

private theorem WireSpec.next_service {P : Protocol S R M F B} {W : Type} (w : WireSpec P W)
    (e : Run P) (fair : e.Fair P) (k offset : Nat) {p : W} {tail : List W}
    (pending : (w.queue (e.state k)).drop (e.serviceCount P w.wireTask k offset) =
      p :: tail) :
    ∃ later ≥ offset, task P (e.action (k + later)) = some w.wireTask ∧
      e.action (k + later) = w.recv p ∧
      e.serviceCount P w.wireTask k later = e.serviceCount P w.wireTask k offset := by
  classical
  have still (later : Nat) (bound : offset ≤ later)
      (noneBefore : ∀ j, offset ≤ j → j < later →
        task P (e.action (k + j)) ≠ some w.wireTask) :
      e.serviceCount P w.wireTask k later = e.serviceCount P w.wireTask k offset := by
    obtain ⟨d, rfl⟩ : ∃ d, later = offset + d := ⟨later - offset, by omega⟩
    clear bound
    induction d with
    | zero => rfl
    | succ d ih =>
      have no := noneBefore (offset + d) (by omega) (by omega)
      change (if task P (e.action (k + (offset + d))) = some w.wireTask then
        e.serviceCount P w.wireTask k (offset + d) + 1
        else e.serviceCount P w.wireTask k (offset + d)) = e.serviceCount P w.wireTask k offset
      rw [ite_eq_right no]
      exact ih (fun j hj hlt => noneBefore j hj (by omega))
  have existsService : ∃ later, offset ≤ later ∧
      task P (e.action (k + later)) = some w.wireTask := by
    by_contra absent
    have enabled (n : Nat) (hn : k + offset ≤ n) : Enabled P w.wireTask (e.state n) := by
      let j := n - k
      have eq : k + j = n := by dsimp [j]; omega
      obtain ⟨extra, queueEq⟩ := w.pending_prefix e k j
      rw [still j (by dsimp [j]; omega) (fun l hl _ hit => absent ⟨l, hl, hit⟩),
        pending, List.cons_append, eq] at queueEq
      exact w.enabled_of_cons _ p _ queueEq
    obtain ⟨n, hn, hit⟩ := fair w.wireTask (k + offset) enabled
    exact absent ⟨n - k, by omega, by rwa [show k + (n - k) = n by omega]⟩
  let later := Nat.find existsService
  obtain ⟨bound, hit⟩ := Nat.find_spec existsService
  have same := still later bound (fun j hj hlt hit' => Nat.find_min existsService hlt ⟨hj, hit'⟩)
  obtain ⟨extra, queueEq⟩ := w.pending_prefix e k later
  rw [same, pending, List.cons_append] at queueEq
  obtain ⟨heard, actionEq, headEq⟩ := w.step_service (e.legal (k + later)) hit
  rw [queueEq] at headEq
  exact ⟨later, bound, hit, (List.cons.inj headEq).1 ▸ actionEq, same⟩

private theorem WireSpec.eventually_receive {P : Protocol S R M F B} {W : Type} (w : WireSpec P W)
    (e : Run P) (fair : e.Fair P) (k : Nat) {pos : Nat} {p : W}
    (queued : (w.queue (e.state k))[pos]? = some p) :
    ∃ offset, e.action (k + offset) = w.recv p ∧ e.serviceCount P w.wireTask k offset = pos := by
  have atCount (i : Nat) (hi : i ≤ pos) :
      ∃ offset, e.serviceCount P w.wireTask k offset = i := by
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨offset, count⟩ := ih (by omega)
      have valid : i < (w.queue (e.state k)).length := by
        have validPos := (List.getElem?_eq_some_iff.mp queued).1
        omega
      have nonempty : ((w.queue (e.state k)).drop i)[0]? ≠ none := by
        simp [valid]
      cases eq : (w.queue (e.state k)).drop i with
      | nil => simp [eq] at nonempty
      | cons head tail =>
        obtain ⟨later, _, served, _, same⟩ := w.next_service e fair k offset (by rwa [count])
        exact ⟨later + 1, by simp [Run.serviceCount, served, same, count]⟩
  obtain ⟨offset, count⟩ := atCount pos (Nat.le_refl _)
  have head : ((w.queue (e.state k)).drop pos)[0]? = some p := by
    simpa [List.getElem?_drop] using queued
  cases eq : (w.queue (e.state k)).drop pos with
  | nil => simp [eq] at head
  | cons q tail =>
    have eqPayload : q = p := by simpa [eq] using head
    subst q
    obtain ⟨later, _, _, received, same⟩ := w.next_service e fair k offset (by rwa [count])
    exact ⟨later, received, same.trans count⟩

/-- The forward occurrence at position `pos` is served after exactly `pos`
forward receptions from the cut, including when earlier payloads are equal. -/
theorem Run.eventually_receive_forward (e : Run P) (fair : e.Fair P) (k : Nat)
    {pos : Nat} {p : F} (queued : (e.state k).forward[pos]? = some p) :
    ∃ offset, e.action (k + offset) = .receiveForward p ∧ e.serviceCount P 0 k offset = pos :=
  (forwardWire P).eventually_receive e fair k queued

/-- The independent return wire has the same per-occurrence delivery guarantee. -/
theorem Run.eventually_receive_back (e : Run P) (fair : e.Fair P) (k : Nat)
    {pos : Nat} {p : B} (queued : (e.state k).back[pos]? = some p) :
    ∃ offset, e.action (k + offset) = .receiveBack p ∧ e.serviceCount P 1 k offset = pos :=
  (backWire P).eventually_receive e fair k queued

end DistributedAlgorithms.IOA.CrashResetLink

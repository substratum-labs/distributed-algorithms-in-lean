import Mathlib.Tactic
import Mathlib.Data.Nat.Pairing

/-!
# Volatile endpoint replay for the weak data-link contract

Lynch, *Distributed Algorithms*, §22.5.2, Theorem 22.14 and its
packet replay argument (Claim 22.15). Endpoint crashes erase local memory. An immediate wake repeats an allowed
initial wake choice; an incoming wire can retain its pending packets.
-/

namespace DistributedAlgorithms.IOA.VolatileCrashReplay

inductive Action (M P : Type)
  | submit (message : M)
  | emit (message : M)
  | send (packet : P)
  | receive (packet : P)
  | internal (event : Nat)

def Action.Allowed {M P : Type} (side : Bool) : Action M P → Prop
  | .submit _ => side = false
  | .emit _ => side = true
  | _ => True

variable {S : Bool → Type} {M P : Type}

/-- The endpoint relations may be nondeterministic. Recovery admits the same
initial state used at startup. Each side has countably many local tasks. -/
structure Protocol (S : Bool → Type) (M P : Type) where
  awakeStart : (side : Bool) → S side
  step : (side : Bool) → S side → Action M P → S side → Prop
  allowed : ∀ {side s a t}, step side s a t → a.Allowed side
  submitEnabled : ∀ s m, ∃ t, step false s (.submit m) t
  receiveEnabled : ∀ side s p, ∃ t, step side s (.receive p) t
  endpointTask : Bool → Action M P → Nat

structure Config (S : Bool → Type) (P : Type) where
  localState : (side : Bool) → S side
  wire : Bool → List P

inductive Event (M P : Type)
  | local (side : Bool) (action : Action M P)
  | reset (side : Bool)
  | lose (side : Bool) (retained : List P)
  | idle

def initial (A : Protocol S M P) : Config S P := ⟨A.awakeStart, fun _ => []⟩

def updateWire {P : Type} (wire : Bool → List P) (side : Bool) (packets : List P) :
    Bool → List P := Function.update wire side packets

/-- Each queue position represents one send occurrence. Loss selects a
subsequence, and reception consumes the oldest surviving occurrence. A reset
may empty the outgoing wire and keeps the incoming wire. -/
inductive Step (A : Protocol S M P) : Config S P → Event M P → Config S P → Prop
  | submit (c m t) : A.step false (c.localState false) (.submit m) t →
      Step A c (.local false (.submit m))
        { c with localState := Function.update c.localState false t }
  | emit (c m t) : A.step true (c.localState true) (.emit m) t →
      Step A c (.local true (.emit m))
        { c with localState := Function.update c.localState true t }
  | send (c side p t) : A.step side (c.localState side) (.send p) t →
      Step A c (.local side (.send p))
        ⟨Function.update c.localState side t,
          updateWire c.wire side (c.wire side ++ [p])⟩
  | receive (c side p t tail) : c.wire (!side) = p :: tail →
      A.step side (c.localState side) (.receive p) t →
      Step A c (.local side (.receive p))
        ⟨Function.update c.localState side t, updateWire c.wire (!side) tail⟩
  | internal (c side i t) : A.step side (c.localState side) (.internal i) t →
      Step A c (.local side (.internal i))
        { c with localState := Function.update c.localState side t }
  | reset (c side) : Step A c (.reset side)
        ⟨Function.update c.localState side (A.awakeStart side),
          updateWire c.wire side []⟩
  | lose (c side retained) : List.Sublist retained (c.wire side) →
      Step A c (.lose side retained) { c with wire := updateWire c.wire side retained }
  | idle (c) : Step A c .idle c

inductive Path (A : Protocol S M P) : Config S P → List (Event M P) → Config S P → Prop
  | nil (c) : Path A c [] c
  | cons : Step A c a d → Path A d as e → Path A c (a :: as) e


/-- Closed execution steps leave the environment quiet. Wire reception is
locally controlled by the channel, rather than by its destination endpoint. -/
def Event.Closed {M P : Type} : Event M P → Prop
  | .local _ (.submit _) | .reset _ | .lose _ _ => False
  | _ => True

def task (A : Protocol S M P) : Event M P → Option Nat
  | .local _ (.submit _) | .reset _ | .lose _ _ | .idle => none
  | .local false (.receive _) => some 0
  | .local true (.receive _) => some 1
  | .local side a => some (2 + Nat.pair side.toNat (A.endpointTask side a))

def Enabled (A : Protocol S M P) (t : Nat) (c : Config S P) : Prop :=
  ∃ a d, task A a = some t ∧ Step A c a d

structure Run (A : Protocol S M P) where
  state : Nat → Config S P
  action : Nat → Event M P
  legal : ∀ n, Step A (state n) (action n) (state (n + 1))

def Run.Fair {A : Protocol S M P} (e : Run A) : Prop :=
  ∀ taskId k, (∀ n ≥ k, Enabled A taskId (e.state n)) →
    ∃ n ≥ k, task A (e.action n) = some taskId

def Run.Closed {A : Protocol S M P} (e : Run A) : Prop :=
  ∀ n, (e.action n).Closed

theorem fair_suffix (A : Protocol S M P) (c : Config S P) :
    ∃ e : Run A, e.state 0 = c ∧ e.Fair ∧ e.Closed := by
  classical
  let next : Nat → Config S P → Event M P × Config S P := fun n d =>
    if h : Enabled A n.unpair.1 d then
      (h.choose, h.choose_spec.choose)
    else (.idle, d)
  have valid (n d) : Step A d (next n d).1 (next n d).2 := by
    unfold next
    split
    next h => exact h.choose_spec.choose_spec.2
    next => exact .idle _
  let states : Nat → Config S P := Nat.rec c (fun n d => (next n d).2)
  refine ⟨⟨states, fun n => (next n (states n)).1, fun n => valid n (states n)⟩,
    rfl, ?_, ?_⟩
  · intro t k enabled
    let n := Nat.pair t k
    have bound : k ≤ n := Nat.right_le_pair _ _
    have selected : n.unpair.1 = t := by simp [n]
    have ready : Enabled A n.unpair.1 (states n) := selected.symm ▸ enabled n bound
    refine ⟨n, bound, ?_⟩
    simpa only [next, dite_eq_left ready, selected] using ready.choose_spec.choose_spec.1
  · intro n
    change (next n (states n)).1.Closed
    unfold next
    split
    next h =>
      have selected := h.choose_spec.choose_spec.1
      change h.choose.Closed
      generalize h.choose = event at selected ⊢
      cases event with
      | «local» side a => cases a <;> simp_all [task, Event.Closed]
      | reset | lose | idle => simp_all [task]
    next => trivial

def Event.ReceivesFrom {M P : Type} (side : Bool) (event : Event M P) : Prop :=
  ∃ p, event = .local (!side) (.receive p)

theorem Step.wire_ne_nil_of_no_receive {A : Protocol S M P} {c d a side}
    (step : Step A c a d) (closed : a.Closed)
    (noReceive : ¬ a.ReceivesFrom side) (nonempty : c.wire side ≠ []) :
    d.wire side ≠ [] := by
  cases side <;> cases step <;>
    simp_all [Event.Closed, Event.ReceivesFrom, updateWire, Function.update]
  all_goals split <;> simp_all

/-- The nonlossy fair suffix services each nonempty wire: without reception
the wire stays nonempty, making its exclusive reception task continuously enabled. -/
theorem Run.eventually_receive {A : Protocol S M P} (e : Run A)
    (fair : e.Fair) (closed : e.Closed) (side : Bool) (k : Nat)
    (nonempty : (e.state k).wire side ≠ []) :
    ∃ n ≥ k, (e.action n).ReceivesFrom side := by
  classical
  by_contra h
  push Not at h
  have persists : ∀ n ≥ k, (e.state n).wire side ≠ [] := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact nonempty
    | succ n hn ih => exact (e.legal n).wire_ne_nil_of_no_receive (closed n) (h n hn) ih
  have ready : ∀ n ≥ k, Enabled A (!side).toNat (e.state n) := by
    intro n hn
    cases hw : (e.state n).wire side with
    | nil => exact (persists n hn hw).elim
    | cons p tail =>
      obtain ⟨t, ht⟩ := A.receiveEnabled (!side) ((e.state n).localState (!side)) p
      refine ⟨.local (!side) (.receive p), _, ?_, .receive _ _ _ _ tail ?_ ht⟩
      · cases side <;> rfl
      · simpa using hw
  obtain ⟨n, hn, served⟩ := fair _ k ready
  apply h n hn
  generalize e.action n = event at served ⊢
  cases side <;> cases event with
  | «local» actor action =>
      cases actor <;> cases action <;>
        simp_all [task, Event.ReceivesFrom, Bool.toNat] <;> omega
  | reset | lose | idle => simp_all [task]


variable {A : Protocol S M P}

theorem Path.trans {c d e : Config S P} {as bs : List (Event M P)}
    (first : Path A c as d) (second : Path A d bs e) :
    Path A c (as ++ bs) e := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

theorem Path.snoc {c d e : Config S P} {as : List (Event M P)} {a : Event M P}
    (prefixPath : Path A c as d) (step : Step A d a e) :
    Path A c (as ++ [a]) e := prefixPath.trans (.cons step (.nil _))

def Event.Ordinary {M P : Type} : Event M P → Prop
  | .reset _ | .lose _ _ => False
  | _ => True

theorem Event.Closed.ordinary {a : Event M P} (h : a.Closed) : a.Ordinary := by
  cases a <;> simp_all [Event.Closed, Event.Ordinary]

/-- A forward induction interface for the reference execution. The reference
chooses no losses and no resets, and the constructed witnesses may use both. -/
inductive Reference (A : Protocol S M P) : List (Event M P) → Config S P → Prop
  | nil : Reference A [] (initial A)
  | snoc : Reference A as c → Step A c a d → a.Ordinary → Reference A (as ++ [a]) d

theorem Reference.path {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) : Path A (initial A) as d := by
  induction r with
  | nil => exact .nil _
  | snoc _ step _ ih => exact ih.snoc step

def Event.atEndpoint {M P : Type} (side : Bool) : Event M P → Option (Action M P)
  | .local actor act => if actor = side then some act else none
  | _ => none

def Action.incoming {M P : Type} : Action M P → Option P
  | .receive p => some p
  | _ => none

def Action.outgoing {M P : Type} : Action M P → Option P
  | .send p => some p
  | _ => none

def localActions (side : Bool) (as : List (Event M P)) : List (Action M P) :=
  as.filterMap (Event.atEndpoint side)

def incoming (acts : List (Action M P)) : List P := acts.filterMap Action.incoming
def outgoing (acts : List (Action M P)) : List P := acts.filterMap Action.outgoing

inductive LocalPath (A : Protocol S M P) (side : Bool) :
    S side → List (Action M P) → S side → Prop
  | nil (s) : LocalPath A side s [] s
  | cons : A.step side s a t → LocalPath A side t as u → LocalPath A side s (a :: as) u

theorem LocalPath.snoc {side : Bool} {s t u : S side} {a : Action M P}
    {as : List (Action M P)} (prefixPath : LocalPath A side s as t)
    (act : A.step side t a u) : LocalPath A side s (as ++ [a]) u := by
  induction prefixPath with
  | nil => exact .cons act (.nil _)
  | cons step _ ih => exact .cons step (ih act)

private theorem Step.endpoint_update {c d : Config S P} {a : Event M P}
    (step : Step A c a d) (ordinary : a.Ordinary) (side : Bool) :
    LocalPath A side (c.localState side) ((Event.atEndpoint side a).toList)
      (d.localState side) := by
  cases step <;> simp_all [Event.Ordinary, Event.atEndpoint]
  case submit h =>
    cases side <;> simp [Function.update] <;> first | exact .cons h (.nil _) | exact .nil _
  case emit h =>
    cases side <;> simp [Function.update] <;> first | exact .cons h (.nil _) | exact .nil _
  case send actor _ _ h =>
    by_cases eq : actor = side
    · subst actor
      simpa using (LocalPath.cons h (.nil _))
    · simpa [eq, Function.update_of_ne (Ne.symm eq)] using
        (LocalPath.nil (A := A) (side := side) (c.localState side))
  case receive actor _ _ _ _ h =>
    by_cases eq : actor = side
    · subst actor
      simpa using (LocalPath.cons h (.nil _))
    · simpa [eq, Function.update_of_ne (Ne.symm eq)] using
        (LocalPath.nil (A := A) (side := side) (c.localState side))
  case internal actor _ _ h =>
    by_cases eq : actor = side
    · subst actor
      simpa using (LocalPath.cons h (.nil _))
    · simpa [eq, Function.update_of_ne (Ne.symm eq)] using
        (LocalPath.nil (A := A) (side := side) (c.localState side))
  case idle => exact .nil _

theorem LocalPath.trans {side : Bool} {s t u : S side} {as bs : List (Action M P)}
    (first : LocalPath A side s as t) (second : LocalPath A side t bs u) :
    LocalPath A side s (as ++ bs) u := by
  induction first with
  | nil => exact second
  | cons h _ ih => exact .cons h (ih second)

private theorem filterMap_singleton {X Y : Type} (f : X → Option Y) (a : X) :
    [a].filterMap f = (f a).toList := by cases h : f a <;> simp [h]

theorem Reference.projection {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) (side : Bool) :
    LocalPath A side (A.awakeStart side) (localActions side as) (d.localState side) := by
  induction r with
  | nil => exact .nil _
  | snoc _ step ordinary ih =>
    simpa [localActions, List.filterMap_append, filterMap_singleton] using
      ih.trans (step.endpoint_update ordinary side)

theorem Reference.wire_accounting {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) (side : Bool) :
    incoming (localActions (!side) as) ++ d.wire side =
      outgoing (localActions side as) := by
  induction r with
  | nil => rfl
  | snoc _ step ordinary ih =>
    cases side <;> cases step <;> (try cases ‹Bool›) <;>
      simp_all [Event.Ordinary, localActions, Event.atEndpoint, incoming, outgoing,
        List.filterMap_append, List.filterMap_cons, Action.incoming, Action.outgoing,
        updateWire, ← List.append_assoc]
    all_goals simpa only [List.append_assoc, List.singleton_append] using ih


private theorem endpoint_wire_step {c : Config S P} {side : Bool} {a : Action M P}
    {t : S side} (localStep : A.step side (c.localState side) a t) {rest : List P}
    (input : c.wire (!side) = a.incoming.toList ++ rest) :
    ∃ d, Step A c (.local side a) d ∧ d.localState side = t ∧
      d.localState (!side) = c.localState (!side) ∧
      d.wire side = c.wire side ++ a.outgoing.toList ∧ d.wire (!side) = rest := by
  have distinct : (!side) ≠ side := by cases side <;> decide
  have distinct' : side ≠ !side := Ne.symm distinct
  cases a with
  | submit m =>
    have h := A.allowed localStep
    unfold Action.Allowed at h
    subst side
    exact ⟨_, .submit _ _ _ localStep, by simp, by simp, by simp [Action.outgoing], input⟩
  | emit m =>
    have h := A.allowed localStep
    unfold Action.Allowed at h
    subst side
    exact ⟨_, .emit _ _ _ localStep, by simp, by simp, by simp [Action.outgoing], input⟩
  | send p =>
    exact ⟨_, .send _ _ _ _ localStep, by simp, by simp [distinct],
      by simp [updateWire, Action.outgoing], by simpa [updateWire, distinct, Action.incoming] using input⟩
  | receive p =>
    exact ⟨_, .receive _ _ _ _ rest input localStep, by simp, by simp [distinct],
      by simp [updateWire, distinct', Action.outgoing], by simp [updateWire]⟩
  | internal j =>
    exact ⟨_, .internal _ _ _ _ localStep, by simp, by simp [distinct], by simp [Action.outgoing], input⟩

/-- Replay a single endpoint's local history without changing the peer.
Each receive consumes exactly its next input packet, and each send is retained. -/
theorem LocalPath.replay {side : Bool} {s t : S side} {acts : List (Action M P)}
    (localPath : LocalPath A side s acts t) {c : Config S P}
    (state : c.localState side = s) (input : c.wire (!side) = incoming acts) :
    ∃ d, Path A c (acts.map (Event.local side)) d ∧ d.localState side = t ∧
      d.localState (!side) = c.localState (!side) ∧
      d.wire side = c.wire side ++ outgoing acts := by
  induction localPath generalizing c with
  | nil => exact ⟨c, .nil _, state, rfl, by simp [outgoing]⟩
  | @cons s a t as u step _ ih =>
    have input' : c.wire (!side) = a.incoming.toList ++ incoming as := by
      change c.wire (!side) = _ at input
      simpa only [incoming, show a :: as = [a] ++ as from rfl,
        List.filterMap_append, filterMap_singleton] using input
    obtain ⟨mid, hmid, hstate, hpeer, hwire, hrest⟩ :=
      endpoint_wire_step (state.symm ▸ step) input'
    obtain ⟨d, hd, hfinal, hpeer', hout⟩ := ih hstate hrest
    refine ⟨d, .cons hmid hd, hfinal, hpeer'.trans hpeer, ?_⟩
    simpa only [outgoing, show a :: as = [a] ++ as from rfl,
      List.filterMap_append, filterMap_singleton, List.append_assoc] using hout.trans
      (congrArg (· ++ outgoing as) hwire)

/-- Reset and replay after selecting a subsequence of the peer's queued sends. -/
theorem LocalPath.recover_replay {side : Bool} {t : S side} {acts : List (Action M P)}
    (localPath : LocalPath A side (A.awakeStart side) acts t) {c : Config S P}
    (available : List.Sublist (incoming acts) (c.wire (!side))) :
    ∃ d, Path A c ([.lose (!side) (incoming acts), .reset side] ++
      acts.map (Event.local side)) d ∧ d.localState side = t ∧
      d.localState (!side) = c.localState (!side) ∧ d.wire side = outgoing acts := by
  let trimmed : Config S P := { c with wire := updateWire c.wire (!side) (incoming acts) }
  let reset : Config S P := ⟨Function.update c.localState side (A.awakeStart side),
    updateWire trimmed.wire side []⟩
  have distinct : (!side) ≠ side := by cases side <;> decide
  obtain ⟨d, hd, hlocal, hpeer, hwire⟩ := localPath.replay (c := reset)
    (by simp [reset]) (by simp [reset, trimmed, updateWire, distinct])
  refine ⟨d, .cons (.lose _ _ _ available) (.cons (.reset trimmed side) hd),
    hlocal, ?_, ?_⟩
  · simpa [reset, distinct] using hpeer
  · simpa [reset, updateWire] using hwire


private theorem LocalPath.end_eq_start {side : Bool} {s t : S side}
    (trace : LocalPath A side s [] t) : t = s := by cases trace; rfl

private theorem localActions_snoc (side : Bool) (as : List (Event M P)) (a : Event M P) :
    localActions side (as ++ [a]) = localActions side as ++ (a.atEndpoint side).toList := by
  simp [localActions, List.filterMap_append, filterMap_singleton]

private theorem Reference.incoming_sublist {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) (side : Bool) :
    List.Sublist (incoming (localActions side as)) (outgoing (localActions (!side) as)) := by
  rw [← r.wire_accounting (!side)]
  simp

/-- For each end of a crash-free reference execution, there is a reachable
configuration with that end's reference state and its complete outgoing tape.
The two witnesses are separate executions. When a new step changes one end,
rebuild it from the other witness by retaining just its reference inputs. -/
theorem Reference.reachable_tape {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) :
    ∀ side, ∃ trace c, Path A (initial A) trace c ∧
      c.localState side = d.localState side ∧ c.wire side = outgoing (localActions side as) := by
  induction r with
  | nil => exact fun side => ⟨[], initial A, .nil _, rfl, rfl⟩
  | @snoc as before event after r step ordinary ih =>
    intro side
    by_cases quiet : event.atEndpoint side = none
    · obtain ⟨trace, c, hc, hstate, hwire⟩ := ih side
      have projection := step.endpoint_update ordinary side
      rw [quiet] at projection
      have unchanged := projection.end_eq_start
      exact ⟨trace, c, hc, hstate.trans unchanged.symm, by simpa [localActions_snoc, quiet] using hwire⟩
    · have whole : Reference A (as ++ [event]) after := .snoc r step ordinary
      have otherQuiet : event.atEndpoint (!side) = none := by
        cases side <;> cases event <;> (try cases ‹Bool›) <;>
          simp_all [Event.atEndpoint]
      have sameTape : localActions (!side) (as ++ [event]) = localActions (!side) as := by
        simp [localActions_snoc, otherQuiet]
      obtain ⟨trace, c, hc, _, hwire⟩ := ih (!side)
      have available : List.Sublist (incoming (localActions side (as ++ [event])))
          (c.wire (!side)) := by
        rw [hwire, ← sameTape]
        exact whole.incoming_sublist side
      obtain ⟨target, ht, hstate, _, hout⟩ :=
        (whole.projection side).recover_replay available
      exact ⟨_, target, hc.trans ht, hstate, hout⟩

/-- Replay just the sender from a recovered receiver tape to reconstruct
both local states. The appended sender history contains no receiver deliveries. -/
theorem Reference.replay_sender {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) :
    ∃ trace c, Path A (initial A)
      (trace ++ [.lose true (incoming (localActions false as)), .reset false] ++
        (localActions false as).map (Event.local false)) c ∧ c.localState = d.localState := by
  obtain ⟨trace, c, hc, receiver, wire⟩ := r.reachable_tape true
  have available : List.Sublist (incoming (localActions false as)) (c.wire true) := by
    rw [wire]
    exact r.incoming_sublist false
  obtain ⟨target, ht, sender, peer, _⟩ := (r.projection false).recover_replay available
  refine ⟨trace, target, by simpa [List.append_assoc] using hc.trans ht, ?_⟩
  funext side
  cases side
  · exact sender
  · exact peer.trans receiver

def Config.clean (c : Config S P) : Config S P := ⟨c.localState, fun _ => []⟩

theorem Path.clean (c : Config S P) : Path A c [.lose false [], .lose true []] c.clean := by
  have step₁ := Step.lose (A := A) c false [] (List.nil_sublist _)
  let mid : Config S P := { c with wire := updateWire c.wire false [] }
  have step₂ := Step.lose (A := A) mid true [] (List.nil_sublist _)
  have eq : updateWire mid.wire true [] = (c.clean).wire := by
    funext side
    cases side <;> simp [Config.clean, mid, updateWire]
  have step₂' : Step A mid (.lose true []) c.clean := by
    convert step₂ using 1
    cases c
    simp_all [mid, Config.clean]
  exact .cons step₁ (.cons step₂' (.nil _))


def Event.submission {M P : Type} : Event M P → Bool
  | .local false (.submit _) => true
  | _ => false

def Event.delivery {M P : Type} : Event M P → Bool
  | .local true (.emit _) => true
  | _ => false

def Run.front {A : Protocol S M P} (e : Run A) : Nat → List (Event M P)
  | 0 => []
  | n+1 => e.front n ++ [e.action n]

theorem Run.path_front (e : Run A) : ∀ n, Path A (e.state 0) (e.front n) (e.state n)
  | 0 => .nil _
  | n+1 => (e.path_front n).snoc (e.legal n)

private theorem Run.reference_front (e : Run A) (quiet : e.Closed)
    {pre : List (Event M P)} (start : Reference A pre (e.state 0)) :
    ∀ n, Reference A (pre ++ e.front n) (e.state n)
  | 0 => by simpa [Run.front] using start
  | n+1 => by
    rw [Run.front, ← List.append_assoc]
    exact .snoc (e.reference_front quiet start n) (e.legal n) (quiet n).ordinary

private theorem Event.Closed.no_submit {a : Event M P} (closed : a.Closed) :
    a.submission = false := by
  cases a with
  | «local» actor act => cases actor <;> cases act <;> simp_all [Event.submission, Event.Closed]
  | reset | lose | idle => rfl

private theorem Run.closed_count_submissions (e : Run A) (quiet : e.Closed) :
    ∀ n, (e.front n).countP Event.submission = 0
  | 0 => rfl
  | n+1 => by simp [Run.front, List.countP_append, e.closed_count_submissions quiet n,
      (quiet n).no_submit]

private theorem Run.closed_front_delivery (e : Run A) {n : Nat} {m : M}
    (hit : e.action n = .local true (.emit m)) :
    0 < (e.front (n+1)).countP Event.delivery := by
  simp [Run.front, List.countP_append, List.countP_cons, hit, Event.delivery]

/-- The weak service can lose submissions preceding either endpoint's last
recovery and can reorder. It never produces more deliveries than submissions,
and it must deliver a submission followed by no resets. Repeated payloads
are permitted; the split identifies the application submission occurrence.
Only legal prefixes followed by fair, input-free nonlossy tails are used. -/
def WeakService (A : Protocol S M P) : Prop :=
  ∀ (pre : List (Event M P)) (e : Run A),
    Path A (initial A) pre (e.state 0) → e.Fair → e.Closed →
    (∀ n, (pre ++ e.front n).countP Event.delivery ≤
      (pre ++ e.front n).countP Event.submission) ∧
    (∀ (before after : List (Event M P)) (m : M),
      pre = before ++ .local false (.submit m) :: after →
      (∀ side, .reset side ∉ after) →
      .local true (.emit m) ∈ after ∨ ∃ n, e.action n = .local true (.emit m))

private theorem localActions_sender_submit {as : List (Event M P)} {m : M}
    (hit : .local false (.submit m) ∈ as) :
    ∃ left right, (localActions false as).map (Event.local false) =
      left ++ .local false (.submit m) :: right ∧
      (∀ side, .reset side ∉ right) ∧ .local true (.emit m) ∉ right := by
  have localHit : Action.submit m ∈ localActions false as := by
    exact List.mem_filterMap.mpr ⟨_, hit, by simp [Event.atEndpoint]⟩
  obtain ⟨left, right, split⟩ := List.append_of_mem localHit
  refine ⟨left.map (Event.local false), right.map (Event.local false), ?_, ?_, ?_⟩
  · simp [split]
  · intro side member
    simp at member
  · intro member
    simp at member

theorem no_weak_service (A : Protocol S M P) (m : M) : ¬ WeakService A := by
  intro service
  obtain ⟨s, hs⟩ := A.submitEnabled (A.awakeStart false) m
  let start : Config S P := { initial A with
    localState := Function.update (A.awakeStart) false s }
  have startStep : Step A (initial A) (.local false (.submit m)) start :=
    .submit _ _ _ hs
  obtain ⟨ref, refStart, refFair, refClosed⟩ := fair_suffix A start
  have one : Reference A [.local false (.submit m)] (ref.state 0) := by
    rw [refStart]
    exact .snoc .nil startStep trivial
  obtain ⟨n, output⟩ := ((service _ ref one.path refFair refClosed).2 [] [] m rfl
    (by simp)).resolve_left (by simp)
  let reference := [.local false (.submit m)] ++ ref.front (n+1)
  let d := ref.state (n+1)
  have r : Reference A reference d := ref.reference_front refClosed one _
  have oneSubmit : reference.countP Event.submission = 1 := by
    simp [reference, List.countP_cons, Event.submission,
      ref.closed_count_submissions refClosed]
  have refDelivery : 0 < reference.countP Event.delivery := by
    simpa [reference, List.countP_append, List.countP_cons, Event.delivery] using
      ref.closed_front_delivery output
  obtain ⟨trace, c, replay, sameState⟩ := r.replay_sender
  let cleaning : List (Event M P) := [.lose false [], .lose true []]
  let alternative := trace ++ [.lose true (incoming (localActions false reference)), .reset false] ++
    (localActions false reference).map (Event.local false) ++ cleaning
  have beforeAlternative : Path A (initial A) alternative c.clean :=
    replay.trans (Path.clean c)
  obtain ⟨suffix, suffixStart, suffixFair, suffixClosed⟩ := fair_suffix A c.clean
  have afterAlternative : Path A (initial A) alternative (suffix.state 0) := by
    rwa [suffixStart]
  obtain ⟨left, right, split, noReset, noDelivery⟩ :=
    localActions_sender_submit (M := M) (P := P) (as := reference) (m := m) (by simp [reference])
  have splitAlt : alternative =
      (trace ++ [.lose true (incoming (localActions false reference)), .reset false] ++ left) ++
        .local false (.submit m) :: (right ++ cleaning) := by
    simp [alternative, split, List.append_assoc]
  obtain ⟨j, extraDelivery⟩ :=
    ((service _ suffix afterAlternative suffixFair suffixClosed).2 _ _ m splitAlt
      (by intro side; simp [cleaning, noReset side])).resolve_left
      (by simp [cleaning, noDelivery])
  have sameClean : suffix.state 0 = d.clean := by
    rw [suffixStart]
    simp [Config.clean, sameState]
  have shared : Path A d.clean (suffix.front (j+1)) (suffix.state (j+1)) := by
    rw [← sameClean]
    exact suffix.path_front _
  let bad := reference ++ cleaning ++ suffix.front (j+1)
  have badPath : Path A (initial A) bad (suffix.state (j+1)) :=
    (r.path.trans (Path.clean d)).trans shared
  obtain ⟨finish, finishStart, finishFair, finishClosed⟩ :=
    fair_suffix A (suffix.state (j+1))
  have badPath' : Path A (initial A) bad (finish.state 0) := by rwa [finishStart]
  have count := (service _ finish badPath' finishFair finishClosed).1 0
  have positive := suffix.closed_front_delivery extraDelivery
  change (bad ++ []).countP Event.delivery ≤ (bad ++ []).countP Event.submission at count
  simp [bad, cleaning, List.countP_append, Event.delivery,
    Event.submission, oneSubmit, suffix.closed_count_submissions suffixClosed] at count
  omega


private theorem Step.wire_append {c d : Config S P} {a : Event M P} {side : Bool}
    (step : Step A c a d) (quiet : a.Closed) (absent : ¬ a.ReceivesFrom side) :
    ∃ extra, d.wire side = c.wire side ++ extra := by
  cases side <;> cases step <;> (try cases ‹Bool›) <;>
    simp_all [Event.Closed, Event.ReceivesFrom, updateWire]

private theorem Step.wire_head {c d : Config S P} {a : Event M P} {side : Bool}
    (step : Step A c a d) (hit : a.ReceivesFrom side) :
    ∃ p, a = .local (!side) (.receive p) ∧ c.wire side = p :: d.wire side := by
  obtain ⟨p, rfl⟩ := hit
  cases side <;> cases step <;> exact ⟨p, rfl, by simpa [updateWire] using ‹_ = _›⟩

private theorem Run.first_receive (e : Run A) (fair : e.Fair) (quiet : e.Closed)
    (side : Bool) (k : Nat) {p : P} {tail : List P}
    (queued : (e.state k).wire side = p :: tail) :
    ∃ n ≥ k, e.action n = .local (!side) (.receive p) ∧
      (∃ extra, (e.state (n+1)).wire side = tail ++ extra) ∧
      ∀ i, k ≤ i → i < n → ¬ (e.action i).ReceivesFrom side := by
  classical
  have existsReceive := e.eventually_receive fair quiet side k (by simp [queued])
  let n := Nat.find existsReceive
  have bound : k ≤ n := (Nat.find_spec existsReceive).1
  have first (i : Nat) (lo : k ≤ i) (hi : i < n) :
      ¬ (e.action i).ReceivesFrom side :=
    fun hit => Nat.find_min existsReceive hi ⟨lo, hit⟩
  have pending (i : Nat) (lo : k ≤ i) (hi : i ≤ n) :
      ∃ extra, (e.state i).wire side = (e.state k).wire side ++ extra := by
    induction i, lo using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ i lo ih =>
      obtain ⟨old, hold⟩ := ih (by omega)
      obtain ⟨new, hnew⟩ := (e.legal i).wire_append (quiet i) (first i lo (by omega))
      exact ⟨old ++ new, by simp [hnew, hold, List.append_assoc]⟩
  obtain ⟨extra, eq⟩ := pending n bound (Nat.le_refl _)
  obtain ⟨head, hit, headEq⟩ := (e.legal n).wire_head (Nat.find_spec existsReceive).2
  rw [eq, queued, List.cons_append] at headEq
  obtain ⟨payload, remaining⟩ := List.cons.inj headEq
  exact ⟨n, bound, payload ▸ hit, ⟨extra, remaining.symm⟩, first⟩

/-- Consecutive wire receptions beginning at a cut. Other tasks can occur
between them, and equal packet values still occupy separate positions. -/
inductive Run.ReceivesInOrder (e : Run A) (side : Bool) : Nat → List P → Prop
  | nil (k) : e.ReceivesInOrder side k []
  | cons {k n p tail} : k ≤ n → e.action n = .local (!side) (.receive p) →
      (∀ i, k ≤ i → i < n → ¬ (e.action i).ReceivesFrom side) →
      e.ReceivesInOrder side (n+1) tail → e.ReceivesInOrder side k (p :: tail)

/-- Every queued position is serviced in a fair suffix without further loss. -/
theorem Run.eventually_receive_queue (e : Run A) (fair : e.Fair) (quiet : e.Closed)
    (side : Bool) (pending : List P) (k : Nat)
    (queued : ∃ extra, (e.state k).wire side = pending ++ extra) :
    e.ReceivesInOrder side k pending := by
  induction pending generalizing k with
  | nil => exact .nil _
  | cons p tail ih =>
    obtain ⟨extra, eq⟩ := queued
    obtain ⟨n, bound, hit, remain, first⟩ := e.first_receive fair quiet side k eq
    refine .cons bound hit first (ih _ ?_)
    obtain ⟨new, h⟩ := remain
    exact ⟨extra ++ new, by simpa [List.append_assoc] using h⟩

private theorem Run.ReceivesInOrder.receipt {e : Run A} {side : Bool} {k : Nat}
    {packets : List P} (receipts : e.ReceivesInOrder side k packets) {p : P}
    (member : p ∈ packets) : ∃ n ≥ k, e.action n = .local (!side) (.receive p) := by
  induction receipts with
  | nil => simp at member
  | @cons k n head tail bound hit _ _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨n, bound, hit⟩
    · obtain ⟨j, hj, receive⟩ := ih later
      exact ⟨j, by omega, receive⟩

private theorem Step.send_wire {c d : Config S P} {side : Bool} {p : P}
    (step : Step A c (.local side (.send p)) d) :
    d.wire side = c.wire side ++ [p] := by cases step; simp [updateWire]

/-- All sends in the no-loss fair suffix are eventually received. In
particular the suffix satisfies the physical strong loss-liveness condition. -/
theorem Run.eventually_receive_send (e : Run A) (fair : e.Fair) (quiet : e.Closed)
    {side : Bool} {p : P} {k : Nat} (sent : e.action k = .local side (.send p)) :
    ∃ n > k, e.action n = .local (!side) (.receive p) := by
  have wire := (sent ▸ e.legal k : Step A (e.state k) (.local side (.send p))
    (e.state (k+1))).send_wire
  let pending := (e.state k).wire side ++ [p]
  have receipts := e.eventually_receive_queue fair quiet side pending (k+1) ⟨[], by simp [pending, wire]⟩
  obtain ⟨n, hn, receive⟩ := receipts.receipt (p := p) (by simp [pending])
  exact ⟨n, hn, receive⟩

end DistributedAlgorithms.IOA.VolatileCrashReplay

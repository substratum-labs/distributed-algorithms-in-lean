import DistributedAlgorithms.IOA.ExecutionBlocks
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# Deterministic asynchronous agreement with process stops

A local transition accepts either a named message occurrence or an empty receive,
and produces a finite list of sends. The network can choose any pending occurrence
addressed to the process. Occurrences use the sender and an index into its
append-only send history. The index is for scheduling, and is not passed to the
protocol. Local decision histories record every emitted decision.

The executable parts of the model are independent of the FIFO simulation used
in the shared-memory and network comparison.
-/

namespace DistributedAlgorithms.IOA.CrashFLP

/-- A send is identified by its sender and its position in that sender's history. -/
structure Occurrence (n : Nat) where
  sender : Fin n
  index : Nat
  deriving DecidableEq

/-- A scheduled process either receives an occurrence or takes an empty receive. -/
structure Event (n : Nat) where
  actor : Fin n
  delivery : Option (Occurrence n)
  deriving DecidableEq

structure Result (n : Nat) (M S : Type) where
  localState : S
  sends : List (Fin n × M)
  decision : Option Bool

structure Protocol (n : Nat) (M S : Type) where
  init : Fin n → Bool → S
  transition : Fin n → S → Option (Fin n × M) → Result n M S

structure LocalHistory (n : Nat) (M S : Type) where
  localState : S
  sent : List (Fin n × M)
  taken : Occurrence n → Prop
  decided : Bool → Prop

abbrev Config (n : Nat) (M S : Type) := Fin n → LocalHistory n M S

variable {n : Nat} {M S : Type}

def Config.Pending (c : Config n M S) (p : Fin n) (m : Occurrence n) (payload : M) : Prop :=
  (c m.sender).sent[m.index]? = some (p, payload) ∧ ¬ (c p).taken m

def Event.Enabled (e : Event n) (c : Config n M S) : Prop :=
  match e.delivery with
  | none => True
  | some m => ∃ payload, c.Pending e.actor m payload

namespace Protocol

variable (P : Protocol n M S)

def initial (inputs : Fin n → Bool) : Config n M S :=
  fun p => ⟨P.init p (inputs p), [], (fun _ => False), (fun _ => False)⟩

/-- The input of a legal receive exposes the sender and payload only. -/
def received (c : Config n M S) (e : Event n) : Option (Fin n × M) :=
  e.delivery.bind fun m =>
    ((c m.sender).sent[m.index]?).map fun msg => (m.sender, msg.2)

def step (c : Config n M S) (e : Event n) : Config n M S :=
  let before := c e.actor
  let result := P.transition e.actor before.localState (received c e)
  Function.update c e.actor
    ⟨result.localState, before.sent ++ result.sends,
      fun m => before.taken m ∨ e.delivery = some m,
      fun b => before.decided b ∨ result.decision = some b⟩

@[simp] theorem step_other (c : Config n M S) (e : Event n) {p : Fin n}
    (h : p ≠ e.actor) : P.step c e p = c p := by
  simp [step, h]

@[simp] theorem step_actor (c : Config n M S) (e : Event n) :
    P.step c e e.actor =
      let result := P.transition e.actor (c e.actor).localState (received c e)
      ⟨result.localState, (c e.actor).sent ++ result.sends,
        fun m => (c e.actor).taken m ∨ e.delivery = some m,
        fun b => (c e.actor).decided b ∨ result.decision = some b⟩ := by
  simp [step]

theorem sent_persists {c : Config n M S} {p : Fin n} {i : Nat} {msg : Fin n × M}
    (h : (c p).sent[i]? = some msg) (e : Event n) :
    (P.step c e p).sent[i]? = some msg := by
  by_cases hp : p = e.actor
  · subst p
    rw [step_actor, List.getElem?_append_left]
    exact h
    exact List.getElem?_eq_some_iff.mp h |>.choose
  · rwa [step_other _ _ _ hp]

theorem delivery_persists {c : Config n M S} {p : Fin n} {m : Occurrence n} {payload : M}
    (h : c.Pending p m payload) (e : Event n)
    (hne : e ≠ ⟨p, some m⟩) : (P.step c e).Pending p m payload := by
  refine ⟨P.sent_persists h.1 e, ?_⟩
  rcases e with ⟨actor, delivery⟩
  by_cases ha : p = actor
  · subst actor
    rw [step_actor]
    exact fun ht => ht.elim h.2 (fun hd => hne (by cases hd; rfl))
  · rw [P.step_other c ⟨actor, delivery⟩ ha]
    exact h.2

theorem enabled_persists {c : Config n M S} {e : Event n}
    (h : e.Enabled c) (f : Event n) (hne : f ≠ e) : e.Enabled (P.step c f) := by
  rcases e with ⟨p, _ | m⟩
  · trivial
  · obtain ⟨payload, hp⟩ := h
    exact ⟨payload, P.delivery_persists hp f hne⟩

theorem received_persists {c : Config n M S} {e : Event n}
    (h : e.Enabled c) (f : Event n) : received (P.step c f) e = received c e := by
  rcases e with ⟨p, _ | m⟩
  · rfl
  · obtain ⟨payload, hp⟩ := h
    simp [received, P.sent_persists hp.1 f, hp.1]

theorem steps_commute {c : Config n M S} {e f : Event n}
    (he : e.Enabled c) (hf : f.Enabled c) (hne : e.actor ≠ f.actor) :
    P.step (P.step c e) f = P.step (P.step c f) e := by
  funext p
  by_cases hpe : p = e.actor
  · subst p
    rw [step_other _ _ _ hne, step_actor, step_actor, step_other _ _ _ hne,
      P.received_persists he f]
  by_cases hpf : p = f.actor
  · subst p
    rw [step_other _ _ _ hne.symm, step_actor, step_actor, step_other _ _ _ hne.symm,
      P.received_persists hf e]
  simp [step_other, hpe, hpf]

theorem decided_persists {c : Config n M S} {p : Fin n} {b : Bool}
    (h : (c p).decided b) (e : Event n) : (P.step c e p).decided b := by
  by_cases hp : p = e.actor
  · subst p
    rw [step_actor]
    exact Or.inl h
  · rwa [step_other _ _ _ hp]


/-- The omitted actor may append sends. All old occurrences and the histories of
all other actors are preserved. A replay may leave new messages buffered. -/
def ExtendsOutside (p : Fin n) (c d : Config n M S) : Prop :=
  (∀ q, q ≠ p → c q = d q) ∧
    (∀ m : Occurrence n, ∀ packet, (c m.sender).sent[m.index]? = some packet →
      (d m.sender).sent[m.index]? = some packet)

theorem extendsOutside_trans {p : Fin n} {c d f : Config n M S}
    (hcd : ExtendsOutside p c d) (hdf : ExtendsOutside p d f) :
    ExtendsOutside p c f :=
  ⟨fun q hq => (hcd.1 q hq).trans (hdf.1 q hq),
    fun m packet h => hdf.2 m packet (hcd.2 m packet h)⟩

theorem extendsOutside_step (c : Config n M S) (e : Event n) :
    ExtendsOutside e.actor c (P.step c e) :=
  ⟨fun _ h => (P.step_other c e h).symm, fun _ _ h => P.sent_persists h e⟩

theorem replay_step {p : Fin n} {c d : Config n M S} (hcd : ExtendsOutside p c d)
    {e : Event n} (hne : e.actor ≠ p) (he : e.Enabled c) :
    e.Enabled d ∧ ExtendsOutside p (P.step c e) (P.step d e) := by
  have hlocal := hcd.1 e.actor hne
  have hd : e.Enabled d := by
    rcases e with ⟨actor, _ | m⟩
    · trivial
    · obtain ⟨payload, hp⟩ := he
      exact ⟨payload, hcd.2 m _ hp.1, fun h => hp.2 (hlocal ▸ h)⟩
  have hrecv : received c e = received d e := by
    rcases e with ⟨actor, _ | m⟩
    · rfl
    · obtain ⟨payload, hp⟩ := he
      simp [received, hp.1, hcd.2 m _ hp.1]
  have hout : P.step c e e.actor = P.step d e e.actor := by
    simp only [step_actor, hlocal, hrecv]
  refine ⟨hd, ?_, ?_⟩
  · intro q hq
    by_cases h : q = e.actor
    · exact h ▸ hout
    · simpa only [step_other _ _ _ h] using hcd.1 q hq
  · intro m packet hm
    by_cases h : m.sender = e.actor
    · rw [h, ← hout, ← h]
      exact hm
    · rw [step_other _ _ _ h] at hm ⊢
      exact hcd.2 m packet hm

/-- A finite sequence of legal steps including its final configuration. -/
inductive Run : Config n M S → List (Event n) → Config n M S → Prop where
  | nil (c) : Run c [] c
  | cons {c d es} (e) (enabled : e.Enabled c) (tail : Run (P.step c e) es d) :
      Run c (e :: es) d

theorem Run.append {c d f : Config n M S} {xs ys : List (Event n)}
    (h : P.Run c xs d) (k : P.Run d ys f) : P.Run c (xs ++ ys) f := by
  induction h with
  | nil => exact k
  | cons e he _ ih => exact .cons e he (ih k)

theorem run_one {c : Config n M S} {e : Event n} (h : e.Enabled c) :
    P.Run c [e] (P.step c e) :=
  .cons e h (.nil _)

theorem Run.split {c f : Config n M S} {xs ys : List (Event n)}
    (h : P.Run c (xs ++ ys) f) :
    ∃ d, P.Run c xs d ∧ P.Run d ys f := by
  induction xs generalizing c with
  | nil => exact ⟨c, .nil _, h⟩
  | cons e es ih =>
    cases h with
    | cons _ he htail =>
      obtain ⟨d, hd, hf⟩ := ih htail
      exact ⟨d, .cons e he hd, hf⟩

theorem Run.decided {c d : Config n M S} {es : List (Event n)}
    (h : P.Run c es d) {p : Fin n} {b : Bool} (hb : (c p).decided b) : (d p).decided b := by
  induction h with
  | nil => exact hb
  | cons e _ _ ih => exact ih (P.decided_persists hb e)

theorem Run.delivery_persists {c d : Config n M S} {es : List (Event n)}
    (h : P.Run c es d) {p : Fin n} {m : Occurrence n} {payload : M}
    (hp : c.Pending p m payload) (havoid : Event.mk p (some m) ∉ es) :
    d.Pending p m payload := by
  induction h with
  | nil => exact hp
  | cons e _ _ ih =>
    rw [List.mem_cons, not_or] at havoid
    exact ih (P.delivery_persists hp e (Ne.symm havoid.1)) havoid.2

theorem Run.replay {p : Fin n} {c d f : Config n M S} {es : List (Event n)}
    (h : P.Run c es f) (hcd : ExtendsOutside p c d) (havoid : ∀ e ∈ es, e.actor ≠ p) :
    ∃ g, P.Run d es g ∧ ExtendsOutside p f g := by
  induction h generalizing d with
  | nil => exact ⟨d, .nil _, hcd⟩
  | cons e he _ ih =>
    obtain ⟨hen, hstep⟩ := P.replay_step hcd (havoid e (by simp)) he
    obtain ⟨g, hg, hfg⟩ := ih hstep (fun x hx => havoid x (by simp [hx]))
    exact ⟨g, .cons e hen hg, hfg⟩

def run (P : Protocol n M S) : Config n M S → List (Event n) → Config n M S
  | c, [] => c
  | c, e :: es => run P (P.step c e) es

theorem Run.target {c d : Config n M S} {es : List (Event n)} (h : P.Run c es d) :
    P.run c es = d := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ih

theorem run_append (c : Config n M S) (xs ys : List (Event n)) :
    P.run c (xs ++ ys) = P.run (P.run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- An infinite schedule takes one local step at each natural-number position. -/
abbrev Schedule (n : Nat) := Nat → Event n

def Schedule.prefix (σ : Schedule n) (t : Nat) : List (Event n) :=
  List.ofFn (fun i : Fin t => σ i)

theorem Schedule.prefix_succ (σ : Schedule n) (t : Nat) :
    σ.prefix (t + 1) = σ.prefix t ++ [σ t] := by
  rw [Schedule.prefix, List.ofFn_succ_last]
  rfl

def state (c : Config n M S) (σ : Schedule n) (t : Nat) : Config n M S :=
  P.run c (σ.prefix t)

@[simp] theorem state_zero (c : Config n M S) (σ : Schedule n) :
    P.state c σ 0 = c := rfl

theorem state_succ (c : Config n M S) (σ : Schedule n) (t : Nat) :
    P.state c σ (t + 1) = P.step (P.state c σ t) (σ t) := by
  simp [state, Schedule.prefix_succ, run_append, run]

def Legal (c : Config n M S) (σ : Schedule n) :=
  ∀ t, (σ t).Enabled (P.state c σ t)

/-- Correct (nonstopping) processes take infinitely many steps. -/
def Correct (σ : Schedule n) (p : Fin n) :=
  ∀ t, ∃ u ≥ t, (σ u).actor = p

/-- At most one process takes only finitely many steps. -/
def OneStop (σ : Schedule n) :=
  ∃ omitted : Option (Fin n), ∀ p, some p ≠ omitted → Correct σ p

/-- Pending occurrences addressed to any correct process are eventually received. -/
def DeliveryFair (c : Config n M S) (σ : Schedule n) :=
  ∀ t p m payload, Correct σ p → (P.state c σ t).Pending p m payload →
    ∃ u ≥ t, σ u = ⟨p, some m⟩

structure Admissible (c : Config n M S) (σ : Schedule n) : Prop where
  legal : P.Legal c σ
  oneStop : OneStop σ
  deliveryFair : P.DeliveryFair c σ

theorem Legal.finiteRun {c : Config n M S} {σ : Schedule n} (h : P.Legal c σ) (t : Nat) :
    P.Run c (σ.prefix t) (P.state c σ t) := by
  induction t with
  | zero => exact .nil _
  | succ t ih =>
    rw [Schedule.prefix_succ, state_succ]
    exact Run.append P ih (P.run_one (h t))

theorem taken_persists {c : Config n M S} {p : Fin n} {m : Occurrence n}
    (h : (c p).taken m) (e : Event n) : (P.step c e p).taken m := by
  by_cases hp : p = e.actor
  · subst p
    rw [step_actor]
    exact Or.inl h
  · rwa [step_other _ _ _ hp]

theorem taken_of_delivery (c : Config n M S) (p : Fin n) (m : Occurrence n) :
    (P.step c ⟨p, some m⟩ p).taken m := by
  change (P.step c ⟨p, some m⟩ (Event.mk p (some m)).actor).taken m
  rw [step_actor]
  exact Or.inr rfl

/-- Every recorded receipt in an initialized execution has a prior delivery
of precisely that occurrence to the receiving process. -/
theorem taken_iff_delivered (inputs : Fin n → Bool) (σ : Schedule n)
    (t : Nat) (p : Fin n) (m : Occurrence n) :
    (P.state (P.initial inputs) σ t p).taken m ↔ ∃ u < t, σ u = ⟨p, some m⟩ := by
  induction t with
  | zero => simp [initial]
  | succ t ih =>
    rw [state_succ]
    have right : (∃ u < t + 1, σ u = ⟨p, some m⟩) ↔
        (∃ u < t, σ u = ⟨p, some m⟩) ∨ σ t = ⟨p, some m⟩ := by
      constructor
      · rintro ⟨u, hu, he⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hlt | rfl
        · exact Or.inl ⟨u, hlt, he⟩
        · exact Or.inr he
      · rintro (⟨u, hu, he⟩ | he)
        · exact ⟨u, by omega, he⟩
        · exact ⟨t, by omega, he⟩
    rw [right, ← ih]
    cases h : σ t with
    | mk actor delivery =>
      by_cases ha : p = actor
      · subst p
        rw [step_actor]
        simp
      · rw [P.step_other _ _ ha]
        simp [Ne.symm ha]

theorem no_duplicate_delivery {inputs : Fin n → Bool} {σ : Schedule n}
    (hl : P.Legal (P.initial inputs) σ) {p : Fin n} {m : Occurrence n}
    {i j : Nat} (hi : σ i = ⟨p, some m⟩) (hj : σ j = ⟨p, some m⟩) :
    i = j := by
  have prior {u v} (hu : σ u = ⟨p, some m⟩) (hv : σ v = ⟨p, some m⟩) (hlt : u < v) :
      False := by
    have hen := hl v
    rw [hv] at hen
    obtain ⟨packet, hp⟩ := hen
    exact hp.2 ((P.taken_iff_delivered inputs σ v p m).mpr ⟨u, hlt, hu⟩)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (prior hi hj h).elim
  · exact h
  · exact (prior hj hi h).elim

/-- Reliability applies to every send to a correct process, including when the
sender later stops. Receipt is unique by no_duplicate_delivery. -/
theorem sent_to_correct_is_delivered {inputs : Fin n → Bool} {σ : Schedule n}
    (hf : P.DeliveryFair (P.initial inputs) σ) {p : Fin n}
    (hc : Correct σ p) {m : Occurrence n} {payload : M} {t : Nat}
    (hs : (P.state (P.initial inputs) σ t m.sender).sent[m.index]? = some (p, payload)) :
    ∃ u, σ u = ⟨p, some m⟩ := by
  classical
  by_cases h : (P.state (P.initial inputs) σ t p).taken m
  · obtain ⟨u, _, hu⟩ := (P.taken_iff_delivered inputs σ t p m).mp h
    exact ⟨u, hu⟩
  · obtain ⟨u, _, hu⟩ := hf t p m payload hc ⟨hs, h⟩
    exact ⟨u, hu⟩

theorem state_pending_or_delivered (c : Config n M S) (σ : Schedule n)
    {t u : Nat} (htu : t ≤ u) {p : Fin n} {m : Occurrence n} {payload : M}
    (hp : (P.state c σ t).Pending p m payload) :
    (P.state c σ u).Pending p m payload ∨
      ∃ v, t ≤ v ∧ v < u ∧ σ v = ⟨p, some m⟩ := by
  induction htu with
  | refl => exact Or.inl hp
  | @step u _ ih =>
    rcases ih with h | ⟨v, ht, hv, he⟩
    · by_cases he : σ u = ⟨p, some m⟩
      · exact Or.inr ⟨u, by omega, by omega, he⟩
      · rw [state_succ]
        exact Or.inl (P.delivery_persists h _ he)
    · exact Or.inr ⟨v, ht, by omega, he⟩

private def eventRequest (hn : 0 < n) (k : Nat) : Event n :=
  let pair := (Nat.unpair k).1.unpair
  let payload := pair.2.unpair
  ⟨⟨pair.1 % n, Nat.mod_lt _ hn⟩,
    if payload.2 = 0 then none
    else some ⟨⟨payload.1 % n, Nat.mod_lt _ hn⟩, payload.2 - 1⟩⟩

private theorem eventRequest_cofinal (hn : 0 < n) (e : Event n) (t : Nat) :
    ∃ u ≥ t, eventRequest hn u = e := by
  rcases e with ⟨p, _ | ⟨sender, i⟩⟩
  · exact ⟨Nat.pair (Nat.pair p.val (Nat.pair 0 0)) t, Nat.right_le_pair _ _,
      by simp [eventRequest, Nat.unpair_pair, Nat.mod_eq_of_lt p.isLt]⟩
  · exact ⟨Nat.pair (Nat.pair p.val (Nat.pair sender.val (i + 1))) t, Nat.right_le_pair _ _,
      by simp [eventRequest, Nat.unpair_pair, Nat.mod_eq_of_lt p.isLt,
        Nat.mod_eq_of_lt sender.isLt]⟩

private noncomputable def chooseRequest (hn : 0 < n) (allowed : Fin n → Prop)
    (fallback : Fin n) (c : Config n M S) (k : Nat) : Event n := by
  classical
  let e := eventRequest hn k
  exact if allowed e.actor ∧ e.Enabled c then e else ⟨fallback, none⟩

private theorem chooseRequest_allowed (hn : 0 < n) (allowed : Fin n → Prop)
    {fallback : Fin n} (h : allowed fallback) (c : Config n M S) (k : Nat) :
    allowed (chooseRequest hn allowed fallback c k).actor ∧
      (chooseRequest hn allowed fallback c k).Enabled c := by
  classical
  dsimp [chooseRequest]
  split
  · assumption
  · exact ⟨h, trivial⟩

private theorem chooseRequest_eq (hn : 0 < n) (allowed : Fin n → Prop)
    (fallback : Fin n) {c : Config n M S} {k : Nat} {e : Event n}
    (h : eventRequest hn k = e) (ha : allowed e.actor) (he : e.Enabled c) :
    chooseRequest hn allowed fallback c k = e := by
  classical
  simp [chooseRequest, h, ha, he]

private structure Stage (allowed : Fin n → Prop) (good : Config n M S → Prop)
    (c : Config n M S) (e : Event n) where
  before : List (Event n)
  target : Config n M S
  path : P.Run c (before ++ [e]) target
  allowed_path : ∀ f ∈ before ++ [e], allowed f.actor
  target_good : good target

private noncomputable def stageStates
    {allowed : Fin n → Prop} {good : Config n M S → Prop} {fallback : Fin n}
    (hn : 0 < n) (ha : allowed fallback)
    (serve : ∀ c, good c → ∀ e : Event n, allowed e.actor → e.Enabled c →
      Nonempty (P.Stage allowed good c e))
    (start : {c // good c}) : Nat → {c // good c}
  | 0 => start
  | k + 1 =>
    let prev := stageStates hn ha serve start k
    let he := chooseRequest_allowed hn allowed ha prev.val k
    let stage := (serve prev.val prev.property _ he.1 he.2).some
    ⟨stage.target, stage.target_good⟩

private noncomputable def streamOfBlocks (blocks : Nat → List (Event n))
    (hne : ∀ k, blocks k ≠ []) : Schedule n :=
  fun k => ((Word.concatBlocks blocks hne).get? k).getD ((blocks 0).head (hne 0))

private theorem streamOfBlocks_at (blocks : Nat → List (Event n))
    (hne : ∀ k, blocks k ≠ []) (k j : Nat) (hj : j < (blocks k).length) :
    streamOfBlocks blocks hne (Word.blockOffset blocks k + j) = (blocks k)[j] := by
  rw [streamOfBlocks, Word.concatBlocks_get?_block hne k hj, List.getElem?_eq_getElem hj]
  rfl

private theorem streamOfBlocks_prefix (blocks : Nat → List (Event n))
    (hne : ∀ k, blocks k ≠ []) {t k : Nat} (ht : t ≤ Word.blockOffset blocks k) :
    (streamOfBlocks blocks hne).prefix t = (Word.blockPrefix blocks k).take t := by
  have hlen : t ≤ (Word.blockPrefix blocks k).length := by
    rw [Word.blockPrefix_length]
    exact ht
  apply List.ext_getElem
  · simp [Schedule.prefix, hlen]
  intro i hi _
  have hi' : i < t := by simpa [Schedule.prefix] using hi
  have hib : i < (Word.blockPrefix blocks k).length := by omega
  have hio : i < Word.blockOffset blocks k := by omega
  simp only [Schedule.prefix, List.getElem_ofFn, List.getElem_take, streamOfBlocks]
  rw [Word.concatBlocks_get?_of_lt hne hio, List.getElem?_eq_getElem hib]
  rfl

private theorem enabled_at_prefix {c d : Config n M S} {xs : List (Event n)}
    {σ : Schedule n} {t : Nat}
    (h : P.Run c xs d) (hp : xs.take (t + 1) = σ.prefix (t + 1)) :
    (σ t).Enabled (P.state c σ t) := by
  have heq : xs = (σ.prefix t ++ [σ t]) ++ xs.drop (t + 1) := by
    rw [← Schedule.prefix_succ, ← hp, List.take_append_drop]
  rw [heq, List.append_assoc] at h
  obtain ⟨s, hs, ht⟩ := h.split
  cases ht with
  | cons _ hstep _ =>
    rw [state, hs.target]
    exact hstep

/-- A request can be postponed by a finite legal block, provided that the block
ends with that exact event and restores the boundary invariant. Enumerating
requests cofinally enforces both kinds of fairness. -/
private theorem fair_construction
    {allowed : Fin n → Prop} {good : Config n M S → Prop} {fallback : Fin n}
    (hn : 0 < n) (ha : allowed fallback)
    (serve : ∀ c, good c → ∀ e : Event n, allowed e.actor → e.Enabled c →
      Nonempty (P.Stage allowed good c e))
    {c : Config n M S} (hc : good c) :
    ∃ σ : Schedule n, P.Legal c σ ∧
      (∀ k, allowed (σ k).actor) ∧
      (∀ p, allowed p → Correct σ p) ∧ P.DeliveryFair c σ ∧
      ∀ t, ∃ u ≥ t, good (P.state c σ u) := by
  classical
  let states := P.stageStates hn ha serve ⟨c, hc⟩
  let req := fun k => chooseRequest hn allowed fallback (states k).val k
  let stages := fun k =>
    (serve (states k).val (states k).property (req k)
      (chooseRequest_allowed hn allowed ha _ k).1
      (chooseRequest_allowed hn allowed ha _ k).2).some
  let blocks := fun k => (stages k).before ++ [req k]
  have hne : ∀ k, blocks k ≠ [] := by intro k; simp [blocks]
  let σ := streamOfBlocks blocks hne
  have path : ∀ k, P.Run c (Word.blockPrefix blocks k) (states k).val := by
    intro k
    induction k with
    | zero => exact .nil _
    | succ k ih =>
      rw [Word.blockPrefix_succ]
      exact Run.append P ih (stages k).path
  have boundary (k : Nat) : P.state c σ (Word.blockOffset blocks k) = (states k).val := by
    have hp := streamOfBlocks_prefix blocks hne (Nat.le_refl (Word.blockOffset blocks k))
    rw [← Word.blockPrefix_length] at hp ⊢
    rw [List.take_length] at hp
    exact (congrArg (P.run c) hp).trans (Run.target P (path k))
  have atEnd (k : Nat) : σ (Word.blockOffset blocks k + (stages k).before.length) = req k := by
    have hlt : (stages k).before.length < (blocks k).length := by simp [blocks]
    dsimp only [σ]
    rw [streamOfBlocks_at blocks hne k _ hlt]
    simp [blocks, List.getElem_append_right]
  have allowedAt (t : Nat) : allowed (σ t).actor := by
    obtain ⟨k, j, hj, rfl⟩ := Word.blockOffset_exists_index hne t
    dsimp only [σ]
    rw [streamOfBlocks_at blocks hne k j hj]
    exact (stages k).allowed_path _ (List.getElem_mem hj)
  refine ⟨σ, ?_, allowedAt, ?_, ?_, ?_⟩
  · intro t
    have le := Word.le_blockOffset hne (t + 1)
    exact P.enabled_at_prefix (path (t + 1)) (streamOfBlocks_prefix blocks hne le).symm
  · intro p hp t
    obtain ⟨k, hkt, he⟩ := eventRequest_cofinal hn ⟨p, none⟩ t
    refine ⟨Word.blockOffset blocks k + (stages k).before.length,
      hkt.trans ((Word.le_blockOffset hne k).trans (Nat.le_add_right ..)), ?_⟩
    rw [atEnd k, show req k = ⟨p, none⟩ from chooseRequest_eq hn allowed fallback he hp trivial]
  · intro t p m payload hcorrect hp
    obtain ⟨v, _, hv⟩ := hcorrect 0
    have hallow : allowed p := hv ▸ allowedAt v
    obtain ⟨k, htk, hreq⟩ := eventRequest_cofinal hn ⟨p, some m⟩ t
    have ht : t ≤ Word.blockOffset blocks k := htk.trans (Word.le_blockOffset hne k)
    rcases P.state_pending_or_delivered c σ ht hp with h | ⟨v, htv, _, hv⟩
    · have hen : (Event.mk p (some m)).Enabled (states k).val :=
        ⟨payload, boundary k ▸ h⟩
      refine ⟨Word.blockOffset blocks k + (stages k).before.length,
        ht.trans (Nat.le_add_right ..), ?_⟩
      exact (atEnd k).trans (chooseRequest_eq hn allowed fallback hreq hallow hen)
    · exact ⟨v, htv, hv⟩
  · intro t
    exact ⟨_, Word.le_blockOffset hne t, by rw [boundary]; exact (states t).property⟩

private theorem other_actor (hn : 2 ≤ n) (p : Fin n) : ∃ q : Fin n, q ≠ p := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  by_cases h : a = p
  · refine ⟨b, ?_⟩
    rw [← h]
    intro eq
    have := congrArg Fin.val eq
    contradiction
  · exact ⟨a, h⟩

/-- From any configuration there is a legal suffix in which a designated actor
never steps, every other actor takes infinitely many steps, and every pending
message to those actors is delivered. The sender may be the omitted actor. -/
theorem admissible_omitting (hn : 2 ≤ n) (c : Config n M S) (p : Fin n) :
    ∃ σ : Schedule n, P.Admissible c σ ∧ (∀ t, (σ t).actor ≠ p) := by
  obtain ⟨q, hq⟩ := other_actor hn p
  have serve (s : Config n M S) (_ : True) (e : Event n) (ha : e.actor ≠ p)
      (he : e.Enabled s) : Nonempty (P.Stage (· ≠ p) (fun _ => True) s e) :=
    ⟨⟨[], P.step s e, P.run_one he, by simpa using ha, trivial⟩⟩
  obtain ⟨σ, hl, ha, hp, hf, _⟩ :=
    P.fair_construction (allowed := (· ≠ p)) (fallback := q)
      (good := fun _ => True) (by omega) hq serve (c := c) trivial
  exact ⟨σ, ⟨hl, ⟨some p, fun _ h => hp _ (by simpa using h)⟩, hf⟩, ha⟩

def Schedule.prepend (es : List (Event n)) (σ : Schedule n) : Schedule n :=
  fun t => es[t]?.getD (σ (t - es.length))

@[simp] theorem Schedule.prepend_at (es : List (Event n)) (σ : Schedule n) (t : Nat) :
    (Schedule.prepend es σ) (es.length + t) = σ t := by
  simp [Schedule.prepend]

private theorem Schedule.prepend_prefix_short (es : List (Event n)) (σ : Schedule n)
    {t : Nat} (ht : t ≤ es.length) :
    (Schedule.prepend es σ).prefix t = es.take t := by
  apply List.ext_getElem
  · simp [Schedule.prefix, ht]
  intro i hi _
  have hi' : i < es.length := by
    simpa [Schedule.prefix] using (show i < t from by simpa [Schedule.prefix] using hi).trans_le ht
  simp only [Schedule.prefix, List.getElem_ofFn, Schedule.prepend, List.getElem_take,
    List.getElem?_eq_getElem hi']
  rfl

private theorem Schedule.prepend_prefix (es : List (Event n)) (σ : Schedule n) (t : Nat) :
    (Schedule.prepend es σ).prefix (es.length + t) = es ++ σ.prefix t := by
  induction t with
  | zero =>
    rw [Nat.add_zero, Schedule.prepend_prefix_short es σ (Nat.le_refl _), List.take_length]
    simp [Schedule.prefix]
  | succ t ih =>
    rw [← Nat.add_assoc, Schedule.prefix_succ, Schedule.prefix_succ σ, ih,
      Schedule.prepend_at, List.append_assoc]

theorem prepend_state {c d : Config n M S} {es : List (Event n)}
    (h : P.Run c es d) (σ : Schedule n) (t : Nat) :
    P.state c (Schedule.prepend es σ) (es.length + t) = P.state d σ t := by
  simp only [state, Schedule.prepend_prefix, run_append, Run.target P h]

theorem correct_prepend_iff (es : List (Event n)) (σ : Schedule n) (p : Fin n) :
    Correct (Schedule.prepend es σ) p ↔ Correct σ p := by
  constructor
  · intro h t
    obtain ⟨u, hu, he⟩ := h (es.length + t)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show es.length ≤ u by omega)
    exact ⟨v, by omega, by simpa only [Schedule.prepend_at] using he⟩
  · intro h t
    obtain ⟨u, hu, he⟩ := h t
    exact ⟨es.length + u, by omega, by simpa only [Schedule.prepend_at] using he⟩

theorem prepend_admissible {c d : Config n M S} {es : List (Event n)}
    (h : P.Run c es d) {σ : Schedule n} (ha : P.Admissible d σ) :
    P.Admissible c (Schedule.prepend es σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_cases ht : t < es.length
    · exact P.enabled_at_prefix h (Schedule.prepend_prefix_short es σ (by omega)).symm
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      simpa only [Schedule.prepend_at, P.prepend_state h] using ha.legal v
  · obtain ⟨omitted, hm⟩ := ha.oneStop
    exact ⟨omitted, fun p hp => (correct_prepend_iff es σ p).mpr (hm p hp)⟩
  · intro t p m payload hc hp
    have hs := (correct_prepend_iff es σ p).mp hc
    by_cases ht : t < es.length
    · rcases P.state_pending_or_delivered c _ (Nat.le_of_lt ht) hp with hpending | hdelivered
      · have hb := P.prepend_state h σ 0
        rw [Nat.add_zero, state_zero] at hb
        rw [hb] at hpending
        obtain ⟨u, _, hu⟩ := ha.deliveryFair 0 p m payload hs (by simpa using hpending)
        exact ⟨es.length + u, by omega, by rwa [Schedule.prepend_at]⟩
      · obtain ⟨v, hv, _, he⟩ := hdelivered
        exact ⟨v, hv, he⟩
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      rw [P.prepend_state h σ v] at hp
      obtain ⟨u, hu, he⟩ := ha.deliveryFair v p m payload hs hp
      exact ⟨es.length + u, by omega, by rwa [Schedule.prepend_at]⟩

def Reach (c d : Config n M S) : Prop := ∃ es, P.Run c es d

theorem Reach.refl (c : Config n M S) : P.Reach c c := ⟨[], .nil _⟩

theorem Reach.trans {c d f : Config n M S}
    (h : P.Reach c d) (k : P.Reach d f) : P.Reach c f := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  exact ⟨x ++ y, Run.append P hx hy⟩

theorem step_reach {c : Config n M S} {e : Event n} (he : e.Enabled c) :
    P.Reach c (P.step c e) := ⟨[e], P.run_one he⟩

def Decided (c : Config n M S) (b : Bool) : Prop := ∃ p, (c p).decided b

def CanDecide (c : Config n M S) (b : Bool) : Prop :=
  ∃ d, P.Reach c d ∧ Decided d b

def Bivalent (c : Config n M S) : Prop :=
  P.CanDecide c false ∧ P.CanDecide c true

def Agreement : Prop :=
  ∀ inputs c, P.Reach (P.initial inputs) c → ∀ b b',
    Decided c b → Decided c b' → b = b'

/-- The weak FLP task requires both decision values to occur somewhere, together
with agreement in each reachable history. -/
structure PartialCorrect : Prop where
  agreement : P.Agreement
  nontrivial : ∀ b, ∃ inputs, P.CanDecide (P.initial inputs) b

def Unanimity : Prop :=
  ∀ inputs b, (∀ p, inputs p = b) → ∀ b',
    P.CanDecide (P.initial inputs) b' → b' = b

theorem canDecide_before {c d : Config n M S} (hr : P.Reach c d) {b : Bool}
    (hd : P.CanDecide d b) : P.CanDecide c b := by
  obtain ⟨f, hf, hb⟩ := hd
  exact ⟨f, Reach.trans P hr hf, hb⟩

theorem no_decision_of_bivalent (hagree : P.Agreement) {inputs : Fin n → Bool}
    {c : Config n M S} (hr : P.Reach (P.initial inputs) c) (hb : P.Bivalent c) (b : Bool) :
    ¬ Decided c b := by
  rintro ⟨p, hp⟩
  have hcan : P.CanDecide c (!b) := by cases b; exact hb.2; exact hb.1
  obtain ⟨d, ⟨es, hes⟩, hd⟩ := hcan
  have heq := hagree inputs d (Reach.trans P hr ⟨es, hes⟩) b _ ⟨p, Run.decided P hes hp⟩ hd
  cases b <;> simp at heq

theorem Run.eq_at_of_omits {c d : Config n M S} {es : List (Event n)} (hr : P.Run c es d)
    {p : Fin n} (ho : ∀ e ∈ es, e.actor ≠ p) : d p = c p := by
  induction hr with
  | nil => rfl
  | cons e _ _ ih =>
    have h := ho e (by simp)
    exact (ih (fun f hf => ho f (by simp [hf]))).trans (P.step_other _ e h.symm)

def OmissionProgress : Prop :=
  ∀ inputs c, P.Reach (P.initial inputs) c → ∀ p,
    ∃ es d b, P.Run c es d ∧ (∀ e ∈ es, e.actor ≠ p) ∧ Decided d b

def NoDecisionExecution : Prop :=
  ∃ inputs σ, P.Admissible (P.initial inputs) σ ∧
    ∀ t b, ¬ Decided (P.state (P.initial inputs) σ t) b

/-- If some reachable state cannot decide along any continuation omitting an
actor, extend the reaching prefix with a fair run that omits that actor. -/
theorem omission_progress_or_nondecision (hn : 2 ≤ n) :
    P.OmissionProgress ∨ P.NoDecisionExecution := by
  classical
  by_cases progress : P.OmissionProgress
  · exact Or.inl progress
  right
  have failure : ∃ inputs c, P.Reach (P.initial inputs) c ∧ ∃ p,
      ¬ ∃ es d b, P.Run c es d ∧ (∀ e ∈ es, e.actor ≠ p) ∧ Decided d b := by
    by_contra hFailure
    apply progress
    intro inputs c hr p
    by_contra h
    exact hFailure ⟨inputs, c, hr, p, h⟩
  obtain ⟨inputs, c, hr, p, hfailure⟩ := failure
  obtain ⟨pre, hprefix⟩ := hr
  obtain ⟨σ, hσ, havoid⟩ := P.admissible_omitting hn c p
  have ha := P.prepend_admissible hprefix hσ
  refine ⟨inputs, Schedule.prepend pre σ, ha, ?_⟩
  intro t b hd
  have endDecision (u : Nat) (hu : t ≤ pre.length + u) :
      Decided (P.state c σ u) b := by
    obtain ⟨p', hp'⟩ := hd
    have persist {v : Nat} (hv : t ≤ v) :
        (P.state (P.initial inputs) (Schedule.prepend pre σ) v p').decided b := by
      induction hv with
      | refl => exact hp'
      | step _ ih =>
        rw [state_succ]
        exact P.decided_persists ih _
    exact ⟨p', P.prepend_state hprefix σ u ▸ persist hu⟩
  apply hfailure
  refine ⟨σ.prefix t, P.state c σ t, b, Legal.finiteRun P hσ.legal t, ?_, endDecision t (by omega)⟩
  intro e hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  exact havoid i

def Univalent (c : Config n M S) (b : Bool) : Prop :=
  P.CanDecide c b ∧ ∀ v, P.CanDecide c v → v = b

theorem univalent_or_bivalent {c : Config n M S} (h : ∃ b, P.CanDecide c b) :
    (∃ b, P.Univalent c b) ∨ P.Bivalent c := by
  classical
  obtain ⟨b, hb⟩ := h
  by_cases hother : P.CanDecide c (!b)
  · right
    cases b
    · exact ⟨hb, hother⟩
    · exact ⟨hother, hb⟩
  · left
    exact ⟨b, hb, fun v hv => by
      cases b <;> cases v <;> first | rfl | exact False.elim (hother hv)⟩

private theorem decide_from_reachable (progress : P.OmissionProgress) {inputs : Fin n → Bool}
    {c : Config n M S} (hr : P.Reach (P.initial inputs) c) (p : Fin n) :
    ∃ b, P.CanDecide c b := by
  obtain ⟨es, d, b, hd, _, hb⟩ := progress inputs c hr p
  exact ⟨b, d, ⟨es, hd⟩, hb⟩

private theorem initial_extendsOutside {inputs inputs' : Fin n → Bool} {p : Fin n}
    (h : ∀ q, q ≠ p → inputs q = inputs' q) :
    ExtendsOutside p (P.initial inputs) (P.initial inputs') := by
  refine ⟨fun q hq => by simp [initial, h q hq], ?_⟩
  intro m packet hm
  simp [initial] at hm

/-- The two decision values supplied by nontriviality can be joined by a path of
input assignments changing one process at a time. An execution omitting the
changed process is indistinguishable at every other process. -/
theorem bivalent_initial (hn : 2 ≤ n) (pc : P.PartialCorrect)
    (progress : P.OmissionProgress) : ∃ inputs, P.Bivalent (P.initial inputs) := by
  classical
  by_contra hnone
  obtain ⟨x, hx⟩ := pc.nontrivial false
  obtain ⟨y, hy⟩ := pc.nontrivial true
  let changed (k : Nat) (p : Fin n) := if p.val < k then y p else x p
  have initial_color : ∀ inputs, ∃ b, P.Univalent (P.initial inputs) b := by
    intro inputs
    have h := P.decide_from_reachable progress (Reach.refl P (P.initial inputs))
      (⟨0, by omega⟩ : Fin n)
    exact (P.univalent_or_bivalent h).resolve_right (fun hb => hnone ⟨inputs, hb⟩)
  have same (k : Nat) (hk : k < n) :
      ∀ b, P.Univalent (P.initial (changed k)) b →
        P.Univalent (P.initial (changed (k + 1))) b := by
    intro b hb
    let p : Fin n := ⟨k, hk⟩
    let c := P.initial (changed k)
    let c' := P.initial (changed (k + 1))
    have hlocal : ExtendsOutside p c c' := by
      apply P.initial_extendsOutside
      intro q hq
      have hv : q.val ≠ k := fun he => hq (Fin.ext he)
      have hh : (q.val < k) = (q.val < k + 1) := propext (by omega)
      simp [changed, hh]
    obtain ⟨es, d, v, hd, ha, q, hq⟩ := progress (changed k) c (Reach.refl P c) p
    have hqp : q ≠ p := by
      intro he
      subst q
      rw [Run.eq_at_of_omits P hd ha] at hq
      exact hq
    obtain ⟨d', hd', hout⟩ := Run.replay P hd hlocal ha
    have hv : v = b := hb.2 v ⟨d, ⟨es, hd⟩, q, hq⟩
    obtain ⟨bv, hbv⟩ := initial_color (changed (k + 1))
    have hv' : v = bv := hbv.2 v ⟨d', ⟨es, hd'⟩, q, hout.1 q hqp ▸ hq⟩
    exact (hv.symm.trans hv') ▸ hbv
  have hzero : changed 0 = x := by funext p; simp [changed]
  have hend : changed n = y := by funext p; simp [changed, p.isLt]
  have allFalse : ∀ k ≤ n, P.Univalent (P.initial (changed k)) false := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hzero]
      obtain ⟨b, hb⟩ := initial_color x
      exact (hb.2 false hx).symm ▸ hb
    | succ k ih =>
      intro hk
      exact same k (by omega) false (ih (by omega))
  have hfinal := allFalse n (Nat.le_refl _)
  rw [hend] at hfinal
  exact Bool.noConfusion (hfinal.2 true hy)

private theorem enabled_after_avoiding {c d : Config n M S} {e : Event n}
    {es : List (Event n)} (hr : P.Run c es d) (he : e.Enabled c) (ha : e ∉ es) :
    e.Enabled d := by
  induction hr with
  | nil => exact he
  | cons f _ _ ih =>
    rw [List.mem_cons, not_or] at ha
    exact ih (P.enabled_persists he f (Ne.symm ha.1)) ha.2

private theorem post_event_canDecide {c d : Config n M S} {e : Event n} {b : Bool}
    {es : List (Event n)} (hr : P.Run c es d) (he : e.Enabled c) (hd : Decided d b) :
    ∃ pre u, P.Run c pre u ∧ e ∉ pre ∧ P.CanDecide (P.step u e) b := by
  induction hr with
  | nil c =>
    obtain ⟨p, hp⟩ := hd
    exact ⟨[], c, .nil _, by simp, _, Reach.refl P _, p, P.decided_persists hp _⟩
  | cons f hf hs ih =>
    by_cases h : f = e
    · subst f
      exact ⟨[], _, .nil _, by simp, _, ⟨_, hs⟩, hd⟩
    · obtain ⟨pre, u, hpre, havoid, hval⟩ := ih (P.enabled_persists he f h) hd
      exact ⟨f :: pre, u, .cons f hf hpre, by simp [Ne.symm h, havoid], hval⟩

/-- When both events have the same actor, replay a finite decision path omitting
that actor after each of the two candidate prefixes. The replay uses the original
occurrences even if either prefix has added new sends. -/
theorem same_actor_post_event_color (hagree : P.Agreement) (progress : P.OmissionProgress)
    {inputs : Fin n → Bool} {c : Config n M S} {e f : Event n} {x y : Bool}
    (hr : P.Reach (P.initial inputs) c)
    (he : e.Enabled c) (hf : f.Enabled c) (hfe : f ≠ e) (hactor : f.actor = e.actor)
    (hx : P.Univalent (P.step c e) x) (hy : P.Univalent (P.step (P.step c f) e) y) :
    x = y := by
  by_contra hxy
  have hx' := P.canDecide_before (P.step_reach he) hx.1
  have hy' := P.canDecide_before
    (Reach.trans P (P.step_reach hf) (P.step_reach (P.enabled_persists he f hfe))) hy.1
  have hb : P.Bivalent c := by
    cases x <;> cases y <;> first | contradiction | exact ⟨hx', hy'⟩ | exact ⟨hy', hx'⟩
  obtain ⟨es, d, b, hd, ha, q, hq⟩ := progress inputs c hr e.actor
  have hqp : q ≠ e.actor := by
    intro h
    subst q
    rw [Run.eq_at_of_omits P hd ha] at hq
    exact P.no_decision_of_bivalent hagree hr hb b ⟨e.actor, hq⟩
  have hfext : ExtendsOutside e.actor c (P.step c f) :=
    hactor ▸ P.extendsOutside_step c f
  obtain ⟨u, hu, huView⟩ := Run.replay P hd (P.extendsOutside_step c e) ha
  obtain ⟨v, hv, hvView⟩ := Run.replay P hd
    (extendsOutside_trans hfext (P.extendsOutside_step (P.step c f) e)) ha
  exact hxy ((hx.2 b ⟨u, ⟨es, hu⟩, q, huView.1 q hqp ▸ hq⟩).symm.trans
    (hy.2 b ⟨v, ⟨es, hv⟩, q, hvView.1 q hqp ▸ hq⟩))

private theorem post_event_color_along (hagree : P.Agreement) (progress : P.OmissionProgress)
    {inputs : Fin n → Bool} {c d : Config n M S} {es : List (Event n)}
    {e : Event n} {b : Bool} (hr : P.Reach (P.initial inputs) c) (he : e.Enabled c)
    (all : ∀ xs u, P.Run c xs u → e ∉ xs →
      ∃ v, P.Univalent (P.step u e) v)
    (run : P.Run c es d) (ha : e ∉ es)
    (hb : P.Univalent (P.step c e) b) :
    P.Univalent (P.step d e) b := by
  induction run with
  | nil => exact hb
  | cons f hf hs ih =>
    rw [List.mem_cons, not_or] at ha
    have hfe : f ≠ e := Ne.symm ha.1
    have all' xs u (hu : P.Run (P.step _ f) xs u) (havoid : e ∉ xs) :=
      all (f :: xs) u (.cons f hf hu) (by simp [hfe.symm, havoid])
    obtain ⟨v, hv⟩ := all' [] _ (.nil _) (by simp)
    have he' := P.enabled_persists he f hfe
    have heq : b = v := by
      by_cases hactor : f.actor = e.actor
      · exact P.same_actor_post_event_color hagree progress hr he hf hfe hactor hb hv
      · have hvval := hv.1
        rw [← P.steps_commute he hf (Ne.symm hactor)] at hvval
        exact (hb.2 v (P.canDecide_before (P.step_reach (P.enabled_persists hf e hfe.symm)) hvval)).symm
    subst v
    exact ih (Reach.trans P hr (P.step_reach hf)) he' all' ha.2 hv

/-- An enabled event can be serviced by a finite legal block ending in that
event while leaving a bivalent configuration at the block boundary. -/
theorem bivalent_after_event (hagree : P.Agreement) (progress : P.OmissionProgress)
    {inputs : Fin n → Bool} {c : Config n M S} {e : Event n}
    (hr : P.Reach (P.initial inputs) c) (hb : P.Bivalent c) (he : e.Enabled c) :
    ∃ xs d, P.Run c xs d ∧ e ∉ xs ∧ e.Enabled d ∧ P.Bivalent (P.step d e) := by
  classical
  by_contra hno
  have all xs u (hu : P.Run c xs u) (havoid : e ∉ xs) :
      ∃ v, P.Univalent (P.step u e) v := by
    have hen := P.enabled_after_avoiding hu he havoid
    have hu' := Reach.trans P (Reach.trans P hr ⟨xs, hu⟩) (P.step_reach hen)
    obtain ⟨v, hv⟩ := P.decide_from_reachable progress hu' e.actor
    rcases P.univalent_or_bivalent ⟨v, hv⟩ with ⟨b, hb⟩ | hbiv
    · exact ⟨b, hb⟩
    · exact (hno ⟨xs, u, hu, havoid, hen, hbiv⟩).elim
  obtain ⟨b, hb0⟩ := all [] c (.nil _) (by simp)
  have hother : P.CanDecide c (!b) := by cases b; exact hb.2; exact hb.1
  obtain ⟨z, ⟨zs, hzs⟩, hz⟩ := hother
  obtain ⟨xs, d, hd, ha, hval⟩ := P.post_event_canDecide hzs he hz
  have hcontra := (P.post_event_color_along hagree progress hr he all hd ha hb0).2 (!b) hval
  cases b <;> simp at hcontra

/-- Under the finite omission-progress premise the bivalent construction never
decides, even though every process runs forever and every pending message is
eventually received. -/
theorem fair_bivalent_execution (hn : 2 ≤ n) (pc : P.PartialCorrect)
    (progress : P.OmissionProgress) :
    ∃ inputs σ, P.Legal (P.initial inputs) σ ∧ (∀ p, Correct σ p) ∧
      P.DeliveryFair (P.initial inputs) σ ∧
      ∀ t b, ¬ Decided (P.state (P.initial inputs) σ t) b := by
  obtain ⟨inputs, hi⟩ := P.bivalent_initial hn pc progress
  let start := P.initial inputs
  let good := fun c => P.Reach start c ∧ P.Bivalent c
  have serve (c) (hc : good c) (e : Event n) (_ : True) (he : e.Enabled c) :
      Nonempty (P.Stage (fun _ => True) good c e) := by
    obtain ⟨xs, d, hd, _, he', hbd⟩ := P.bivalent_after_event pc.agreement progress hc.1 hc.2 he
    have hr := Run.append P hd (P.run_one he')
    exact ⟨⟨xs, P.step d e, hr, fun _ _ => trivial, Reach.trans P hc.1 ⟨_, hr⟩, hbd⟩⟩
  obtain ⟨σ, hl, _, hp, hf, hb⟩ :=
    P.fair_construction (fallback := (⟨0, by omega⟩ : Fin n))
      (allowed := fun _ => True) (good := good) (by omega) trivial serve
      (c := start) ⟨Reach.refl P start, hi⟩
  refine ⟨inputs, σ, hl, fun p => hp p trivial, hf, ?_⟩
  intro t b hd
  obtain ⟨p, hdp⟩ := hd
  obtain ⟨u, hu, hgood⟩ := hb t
  have persist {v} (htv : t ≤ v) : (P.state start σ v p).decided b := by
    induction htv with
    | refl => exact hdp
    | step _ ih =>
      rw [state_succ]
      exact P.decided_persists ih _
  exact P.no_decision_of_bivalent pc.agreement hgood.1 hgood.2 b ⟨p, persist hu⟩

/-- Direct FLP impossibility with uniform agreement, nontriviality, and reliable
asynchronous delivery. The witness takes infinitely many steps, has at most
one stopping process, and contains no decision by any process. -/
theorem asynchronous_crash_flp (hn : 2 ≤ n) (pc : P.PartialCorrect) :
    P.NoDecisionExecution := by
  rcases P.omission_progress_or_nondecision hn with progress | counterexample
  · obtain ⟨inputs, σ, hl, hp, hf, hd⟩ := P.fair_bivalent_execution hn pc progress
    exact ⟨inputs, σ, ⟨hl, ⟨none, fun p _ => hp p⟩, hf⟩, hd⟩
  · exact counterexample

/-- Unanimity and any-decision termination would supply FLP nontriviality.
Unanimity alone permits a protocol that never decides. -/
theorem nontrivial_of_unanimity (hn : 2 ≤ n) (h : P.Unanimity) (p : P.OmissionProgress) :
    ∀ b, ∃ inputs, P.CanDecide (P.initial inputs) b := by
  intro b
  let inputs : Fin n → Bool := fun _ => b
  obtain ⟨v, hv⟩ := P.decide_from_reachable p (Reach.refl P (P.initial inputs))
    (⟨0, by omega⟩ : Fin n)
  exact ⟨inputs, h inputs b (fun _ => rfl) v hv ▸ hv⟩

end Protocol

end DistributedAlgorithms.IOA.CrashFLP

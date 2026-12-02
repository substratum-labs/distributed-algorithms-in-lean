import DistributedAlgorithms.SharedMemory.StoppingRMWAgreement
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-! Lynch, *Distributed Algorithms* (1996), §12.5, Example 12.5.1, Theorem 12.12
(printed pp. 389–390), and Exercises 12.10(a) and 12.11 (p. 394).

This module formalizes:
1. General decision problems specified by a total decision mapping `D` from
   total input vectors to nonempty predicates on total decision vectors, with
   trace validity extending observed decisions to a member of `D(x)` whenever
   all inputs arrive.
2. The ordinary agreement mapping (`agreementMapping`, Example 12.5.1) and its
   exact correspondence with the §12.1 stopping-agreement specification
   (`Exercise 12.10(a)`), including an explicit `InputCompletionClosed`
   interface and its proof for every I/O automaton with `role = algorithmRole`.
3. The `k`-agreement decision mapping (`kAgreementMapping`, Exercise 12.11) for
   `0 < k` and arbitrary finite `n` (including `n = 0`) and value type `V`,
   together with an explicit trace completion lemma.
4. A single-writer/multi-reader (SWMR) atomic read/write register algorithm
   solving `k`-agreement with `k - 1` stopping failures under weak
   process-task fairness (`theorem_12_12`), with explicit separation of write
   and read step rules, ownership/footprint/locality theorems, strong validity
   and fixed-palette safety on all traces, `(k - 1)`-failure termination on
   fair traces, and a concrete regression witness exhibiting two distinct
   decisions and a stopped owner. -/

namespace DistributedAlgorithms.SharedMemory.SetAgreement

open IOA
open StoppingRMWAgreement
  (Action algorithmRole InitAt DecideAt Stopped stoppedPorts stoppedCount
   mem_stoppedPorts UserWellFormed AllInit TraceSafety TraceStrongValidity
   FFailureTermination)

variable {n : Nat} {V : Type}

/-! ### 1. General decision problems and mappings (Lynch §12.5, p. 389) -/

/-- A general decision mapping (Lynch §12.5, p. 389) associates every total
input vector `x : Fin n → V` with a nonempty set (predicate) of allowed total
decision vectors `d : Fin n → V`. -/
structure DecisionMapping (n : Nat) (V : Type) where
  allowed : (Fin n → V) → (Fin n → V) → Prop
  nonempty : ∀ x : Fin n → V, ∃ d : Fin n → V, allowed x d

/-- Total input vector `x` agrees with every `init` event occurring in `w`. -/
def InputsMatch (w : Word (Action n V)) (x : Fin n → V) : Prop :=
  ∀ {k : Nat} {i : Fin n} {v : V}, w.get? k = some (.init i v) → x i = v

/-- Total decision vector `d` extends every `decide` event occurring in `w`. -/
def DecisionsExtend (w : Word (Action n V)) (d : Fin n → V) : Prop :=
  ∀ {k : Nat} {i : Fin n} {v : V}, w.get? k = some (.decide i v) → d i = v

/-- Algorithm-side per-port well-formedness (Lynch §12.1, p. 373; §12.5, p. 389):
every `decide(i, v)` is preceded by an `init(i, u)`, and at most one `decide`
occurs on each port `i`. -/
structure PortWellFormed (w : Word (Action n V)) : Prop where
  preceding_init : ∀ {k i v}, w.get? k = some (.decide i v) →
    ∃ m < k, ∃ u, w.get? m = some (.init i u)
  unique_decide : ∀ {k m i u v},
    w.get? k = some (.decide i u) → w.get? m = some (.decide i v) → k = m

/-- Trace validity for a general decision mapping `D` (Lynch §12.5, p. 389):
whenever every port receives an input (matching total input vector `x`), the
observed decisions in `w` extend to some allowed decision vector in `D.allowed x`. -/
def TraceDecisionValidity (D : DecisionMapping n V) (w : Word (Action n V)) : Prop :=
  AllInit w → ∀ x : Fin n → V, InputsMatch w x →
    ∃ d : Fin n → V, D.allowed x d ∧ DecisionsExtend w d

/-- Full trace-level safety for a general decision problem `D`: per-port
well-formedness together with decision-mapping validity. -/
def TraceDecisionSafety (D : DecisionMapping n V) (w : Word (Action n V)) : Prop :=
  PortWellFormed w ∧ TraceDecisionValidity D w

theorem exists_inputsMatch {w : Word (Action n V)}
    (hwf : UserWellFormed w) (hall : AllInit w) :
    ∃ x : Fin n → V, InputsMatch w x := by
  classical
  refine ⟨fun i => Classical.choose (Classical.choose_spec (hall i)), ?_⟩
  intro k i v hk
  have hspec := Classical.choose_spec (Classical.choose_spec (hall i))
  have heq : k = Classical.choose (hall i) := hwf hk hspec
  have hsame := Option.some.inj (hspec.symm.trans (heq ▸ hk))
  exact (Action.init.inj hsame).2

theorem inputsMatch_unique {w : Word (Action n V)} (hall : AllInit w)
    {x₁ x₂ : Fin n → V} (h₁ : InputsMatch w x₁) (h₂ : InputsMatch w x₂) :
    x₁ = x₂ := by
  funext i
  obtain ⟨k, v, hk⟩ := hall i
  exact (h₁ hk).trans (h₂ hk).symm

/-! ### 2. Ordinary agreement mapping and §12.1 correspondence
(Lynch Example 12.5.1, Exercise 12.10(a)) -/

/-- Ordinary agreement decision mapping (Lynch §12.5, Example 12.5.1): every
allowed decision vector is constant, and a unanimous input vector forces that
constant value. Inhabited for all `n` (including `n = 0`) and all `V`. -/
def agreementMapping (n : Nat) (V : Type) : DecisionMapping n V where
  allowed x d :=
    (∀ i j : Fin n, d i = d j) ∧
    (∀ v₀ : V, (∀ i : Fin n, x i = v₀) → ∀ i : Fin n, d i = v₀)
  nonempty x := by
    cases n with
    | zero => exact ⟨x, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
    | succ m =>
      refine ⟨fun _ => x ⟨0, Nat.zero_lt_succ m⟩, fun _ _ => rfl, ?_⟩
      intro v₀ hunan _
      exact hunan ⟨0, Nat.zero_lt_succ m⟩

/-- Forward direction of Exercise 12.10(a) (holds trace-by-trace): §12.1
`TraceSafety` implies §12.5 `TraceDecisionSafety` for `agreementMapping`. -/
theorem traceSafety_to_agreementDecisionSafety {w : Word (Action n V)}
    (hs : TraceSafety w) :
    TraceDecisionSafety (agreementMapping n V) w := by
  refine ⟨⟨hs.preceding_init, hs.unique_decide⟩, ?_⟩
  intro _ x hmatch
  by_cases hdec : ∃ k i v, w.get? k = some (.decide i v)
  · obtain ⟨k₀, i₀, v₀, hdec₀⟩ := hdec
    refine ⟨fun _ => v₀, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
    · intro u₀ hunan _
      apply hs.validity _ hdec₀
      intro m j u hinit
      exact (hmatch hinit).symm.trans (hunan j)
    · intro k i v hk
      exact hs.agreement hdec₀ hk
  · obtain ⟨d, hd⟩ := (agreementMapping n V).nonempty x
    refine ⟨d, hd, ?_⟩
    intro k i v hk
    exact False.elim (hdec ⟨k, i, v, hk⟩)

/-- Closure interface for a trace family `T`: for every user-well-formed trace
`w` in `T`, every prefix cutoff `N`, and every default input value `v₀`, there
exists a user-well-formed complete-input trace `w'` in `T` agreeing with all
observed letters of `w` before `N`, such that every newly added `init` uses
`v₀`. -/
def InputCompletionClosed (T : Word (Action n V) → Prop) : Prop :=
  ∀ ⦃w : Word (Action n V)⦄, T w → UserWellFormed w →
    ∀ (N : Nat) (v₀ : V),
      ∃ w' : Word (Action n V),
        T w' ∧ UserWellFormed w' ∧ AllInit w' ∧
        (∀ k < N, ∀ a, w.get? k = some a → w'.get? k = some a) ∧
        (∀ k i u, w'.get? k = some (.init i u) →
          (k < N ∧ w.get? k = some (.init i u)) ∨ u = v₀)

/-- Reverse direction of Exercise 12.10(a) across any `InputCompletionClosed`
trace family: §12.5 `TraceDecisionSafety` for `agreementMapping` recovers full
§12.1 `TraceSafety` (including partial-input traces). -/
theorem agreementDecisionSafety_to_traceSafety_of_closed
    {T : Word (Action n V) → Prop} (hclosed : InputCompletionClosed T)
    (hdec : ∀ w, T w → UserWellFormed w → TraceDecisionSafety (agreementMapping n V) w)
    {w : Word (Action n V)} (hT : T w) (hwf : UserWellFormed w) :
    TraceSafety w where
  preceding_init := (hdec w hT hwf).1.preceding_init
  unique_decide := (hdec w hT hwf).1.unique_decide
  agreement {k m i j u v} hk hm := by
    let N := max k m + 1
    obtain ⟨w', hT', hwf', hall', hpref, _⟩ := hclosed hT hwf N u
    obtain ⟨x, hmatch⟩ := exists_inputsMatch hwf' hall'
    obtain ⟨d, ⟨hconst, _⟩, hext⟩ := (hdec w' hT' hwf').2 hall' x hmatch
    have hk' : w'.get? k = some (.decide i u) :=
      hpref k (Nat.lt_succ_of_le (Nat.le_max_left k m)) _ hk
    have hm' : w'.get? m = some (.decide j v) :=
      hpref m (Nat.lt_succ_of_le (Nat.le_max_right k m)) _ hm
    exact (hext hk').symm.trans ((hconst i j).trans (hext hm'))
  validity {v₀} hallEq {k i v} hk := by
    let N := k + 1
    obtain ⟨w', hT', hwf', hall', hpref, hinit'⟩ := hclosed hT hwf N v₀
    obtain ⟨x, hmatch⟩ := exists_inputsMatch hwf' hall'
    have hunan : ∀ p : Fin n, x p = v₀ := by
      intro p
      obtain ⟨m, u, hm⟩ := hall' p
      have hxp : x p = u := hmatch hm
      rcases hinit' m p u hm with ⟨_, hwm⟩ | rfl
      · exact hxp.trans (hallEq hwm)
      · exact hxp
    obtain ⟨d, ⟨_, hvalid⟩, hext⟩ := (hdec w' hT' hwf').2 hall' x hmatch
    have hk' : w'.get? k = some (.decide i v) :=
      hpref k (Nat.lt_succ_self k) _ hk
    exact (hext hk').symm.trans (hvalid v₀ hunan i)

/-- Full Exercise 12.10(a) correspondence over any `InputCompletionClosed`
trace family. -/
theorem agreement_correspondence_of_closed {T : Word (Action n V) → Prop}
    (hclosed : InputCompletionClosed T) :
    (∀ w, T w → UserWellFormed w → TraceSafety w) ↔
    (∀ w, T w → UserWellFormed w → TraceDecisionSafety (agreementMapping n V) w) :=
  ⟨fun h w hT hwf => traceSafety_to_agreementDecisionSafety (h w hT hwf),
   fun h w hT hwf => agreementDecisionSafety_to_traceSafety_of_closed hclosed h hT hwf⟩

/-! #### Prefix and input-completion helpers for arbitrary I/O automata -/

private theorem stateAt_succ_none {S Act : Type} (r : Path S Act) {k : Nat}
    (h : r.events.get? k = none) : r.stateAt (k + 1) = r.stateAt k := by
  simp [Path.stateAt, h]

private theorem stateAt_succ_some {S Act : Type} (r : Path S Act) {k : Nat} {a : Act} {t : S}
    (h : r.events.get? k = some (a, t)) : r.stateAt (k + 1) = t := by
  simp [Path.stateAt, h]
private theorem observable_eq_filterMap {S Act : Type} (r : Path S Act) (A : Automaton S Act) :
    r.observable A = r.events.filterMap (fun e => Option.guard (external A) e.1) := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  rfl

private theorem external_init {S : Type} (A : Automaton S (Action n V))
    (hrole : A.role = algorithmRole) (i : Fin n) (v : V) :
    external A (.init i v) = true := by
  unfold external
  rw [hrole]
  rfl

private theorem ofList_get? {α : Type} (xs : List α) (i : Nat) :
    (Word.ofList xs).get? i = xs[i]? := rfl

private theorem lt_length_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_contra hge
  have hnone : l[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  rw [hnone] at h
  cases h

private theorem mem_of_getElem?_eq_some {α : Type} :
    ∀ {l : List α} {i : Nat} {a : α}, l[i]? = some a → a ∈ l
  | [], _, _, h => by simp at h
  | x :: _, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self
  | _ :: xs, i + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons_of_mem _ (mem_of_getElem?_eq_some h)

private theorem exists_getElem?_of_mem {α : Type} :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ i : Nat, l[i]? = some a
  | [], _, h => by cases h
  | x :: xs, a, h => by
    cases h with
    | head => exact ⟨0, by simp⟩
    | tail _ hmem =>
      obtain ⟨i, hi⟩ := exists_getElem?_of_mem hmem
      exact ⟨i + 1, by simp [hi]⟩

private theorem getElem?_eq_of_nodup {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} {a : α},
      l[i]? = some a → l[j]? = some a → i = j
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, a, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    simp only [List.getElem?_cons_succ] at h2
    subst h1
    exact False.elim ((List.nodup_cons.mp hnd).1 (mem_of_getElem?_eq_some h2))
  | x :: xs, hnd, i + 1, 0, a, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h2
    exact False.elim ((List.nodup_cons.mp hnd).1 (mem_of_getElem?_eq_some h1))
  | _ :: xs, hnd, i + 1, j + 1, _, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    exact congrArg Nat.succ (getElem?_eq_of_nodup (List.nodup_cons.mp hnd).2 h1 h2)

private theorem map_getElem? {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), (l.map f)[i]? = (l[i]?).map f
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: xs, i + 1 => by simpa using map_getElem? f xs i

private theorem take_succ_of_getElem? {α : Type} :
    ∀ (l : List α) (j : Nat),
      l.take (j + 1) = match l[j]? with
        | some a => l.take j ++ [a]
        | none   => l.take j
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, j + 1 => by
    have ih := take_succ_of_getElem? xs j
    dsimp only [List.take]
    simp only [List.getElem?_cons_succ]
    rw [ih]
    cases xs[j]? <;> simp

private theorem count_ofList {α β : Type} (l : List α) (f : α → Option β) :
    ∀ j : Nat, (Word.ofList l).count f j = ((l.take j).filterMap f).length
  | 0 => rfl
  | j + 1 => by
    rw [Word.count_succ, count_ofList l f j, take_succ_of_getElem? l j, ofList_get?]
    cases h : l[j]? with
    | none => simp
    | some a =>
      cases hf : f a with
      | none => simp [hf]
      | some b => simp [hf]

private theorem exists_take_filterMap_iff {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (k : Nat) (b : β),
      (∃ j, ((l.take j).filterMap f).length = k ∧ (l[j]?).bind f = some b) ↔
      (l.filterMap f)[k]? = some b
  | [], k, b => by simp
  | a :: t, k, b => by
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa]
      rw [← exists_take_filterMap_iff f t k b]
      constructor
      · rintro ⟨j, hlen, hit⟩
        cases j with
        | zero => simp [hfa] at hit
        | succ j' => exact ⟨j', by simpa [List.take, List.filterMap_cons, hfa] using hlen, by simpa using hit⟩
      · rintro ⟨j', hlen, hit⟩
        exact ⟨j' + 1, by simpa [List.take, List.filterMap_cons, hfa] using hlen, by simpa using hit⟩
    | some c =>
      simp only [List.filterMap_cons, hfa]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq]
        constructor
        · rintro ⟨j, hlen, hit⟩
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some, hfa, Option.some.injEq] at hit
            exact hit
          | succ j' =>
            simp [List.take, List.filterMap_cons, hfa] at hlen
        · intro hcb
          subst hcb
          exact ⟨0, by simp, by simp [hfa]⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ]
        rw [← exists_take_filterMap_iff f t k' b]
        constructor
        · rintro ⟨j, hlen, hit⟩
          cases j with
          | zero => simp at hlen
          | succ j' =>
            simp only [List.take, List.filterMap_cons, hfa, List.length_cons,
              Nat.succ.injEq] at hlen
            exact ⟨j', hlen, by simpa using hit⟩
        · rintro ⟨j', hlen, hit⟩
          exact ⟨j' + 1, by simp [List.take, List.filterMap_cons, hfa, hlen], by simpa using hit⟩

private theorem filterMap_ofList_get? {α β : Type} (l : List α) (f : α → Option β) (k : Nat) :
    ((Word.ofList l).filterMap f).get? k = (l.filterMap f)[k]? := by
  cases h : (l.filterMap f)[k]? with
  | some b =>
    rw [Word.filterMap_get?_iff]
    obtain ⟨j, hlen, hit⟩ := (exists_take_filterMap_iff f l k b).mpr h
    exact ⟨j, by rw [count_ofList, hlen], by simpa [ofList_get?] using hit⟩
  | none =>
    cases h2 : ((Word.ofList l).filterMap f).get? k with
    | none => rfl
    | some b =>
      obtain ⟨j, hcnt, hit⟩ := (Word.filterMap_get?_iff (Word.ofList l) f k b).mp h2
      have h3 : (l.filterMap f)[k]? = some b :=
        (exists_take_filterMap_iff f l k b).mp
          ⟨j, by rw [← count_ofList, hcnt], by simpa [ofList_get?] using hit⟩
      rw [h] at h3
      cases h3

private def takeEvents {S Act : Type} (r : Path S Act) : Nat → List (Act × S)
  | 0 => []
  | m + 1 =>
    match r.events.get? m with
    | some e => takeEvents r m ++ [e]
    | none => takeEvents r m

private theorem takeEvents_length {S Act : Type} (r : Path S Act) :
    ∀ M : Nat, (∀ m < M, (r.events.get? m).isSome) → (takeEvents r M).length = M
  | 0, _ => rfl
  | m + 1, hsome => by
    have hm : (r.events.get? m).isSome := hsome m (Nat.lt_succ_self m)
    cases h : r.events.get? m with
    | none => simp [h] at hm
    | some e =>
      simp only [takeEvents, h, List.length_append, List.length_singleton]
      rw [takeEvents_length r m (fun i hi => hsome i (Nat.lt_succ_of_lt hi))]

private theorem takeEvents_getElem? {S Act : Type} (r : Path S Act) :
    ∀ M : Nat, (∀ m < M, (r.events.get? m).isSome) → ∀ j : Nat,
      (takeEvents r M)[j]? = if j < M then r.events.get? j else none
  | 0, _, j => by simp [takeEvents]
  | m + 1, hsome, j => by
    have hm : (r.events.get? m).isSome := hsome m (Nat.lt_succ_self m)
    cases h : r.events.get? m with
    | none => simp [h] at hm
    | some e =>
      have hsome' : ∀ i < m, (r.events.get? i).isSome :=
        fun i hi => hsome i (Nat.lt_succ_of_lt hi)
      have hlen : (takeEvents r m).length = m := takeEvents_length r m hsome'
      have ih := takeEvents_getElem? r m hsome' j
      simp only [takeEvents, h]
      by_cases hlt : j < m
      · rw [List.getElem?_append_left (by omega), ih, if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
      · rw [List.getElem?_append_right (by omega), hlen]
        by_cases heq : j = m
        · subst heq
          simp [h]
        · have hgt : m < j := by omega
          have hsub : j - m = (j - m - 1) + 1 := by omega
          rw [if_neg (by omega), hsub]
          simp

private theorem stateAt_ofList_takeEvents {S Act : Type} (r : Path S Act)
    (M : Nat) (hsome : ∀ m < M, (r.events.get? m).isSome) :
    ∀ j ≤ M, (Path.ofList (r.stateAt 0) (takeEvents r M)).stateAt j = r.stateAt j
  | 0, _ => rfl
  | j + 1, hj => by
    have hjlt : j < M := hj
    have hjs := hsome j hjlt
    cases h : r.events.get? j with
    | none => simp [h] at hjs
    | some e =>
      rcases e with ⟨a, t⟩
      have h' : (Path.ofList (r.stateAt 0) (takeEvents r M)).events.get? j = some (a, t) := by
        simp only [Path.ofList, ofList_get?, takeEvents_getElem? r M hsome j, if_pos hjlt, h]
      rw [stateAt_succ_some _ h', stateAt_succ_some _ h]

private theorem legal_ofList_takeEvents {S Act : Type} {A : Automaton S Act}
    {r : Path S Act} (run : r.IsExecution A)
    (M : Nat) (hsome : ∀ m < M, (r.events.get? m).isSome) :
    (Path.ofList (r.stateAt 0) (takeEvents r M)).Legal A := by
  intro j a t he
  simp only [Path.ofList, ofList_get?, takeEvents_getElem? r M hsome j] at he
  by_cases hj : j < M
  · rw [if_pos hj] at he
    rw [stateAt_ofList_takeEvents r M hsome j (Nat.le_of_lt hj)]
    exact run.2 j a t he
  · rw [if_neg hj] at he
    cases he

private theorem count_takeEvents {S Act β : Type} (r : Path S Act)
    (f : Act × S → Option β) (M : Nat) (hsome : ∀ m < M, (r.events.get? m).isSome) :
    ∀ j ≤ M, (Word.ofList (takeEvents r M)).count f j = r.events.count f j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Word.count_succ, Word.count_succ, count_takeEvents r f M hsome j (Nat.le_of_lt hj),
      ofList_get?, takeEvents_getElem? r M hsome j, if_pos (show j < M from hj)]

private theorem stateAt_ofList_append_prefix {S Act : Type} (s₀ : S)
    (xs ys : List (Act × S)) :
    ∀ j ≤ xs.length, (Path.ofList s₀ (xs ++ ys)).stateAt j = (Path.ofList s₀ xs).stateAt j
  | 0, _ => rfl
  | j + 1, hj => by
    have hjlt : j < xs.length := hj
    have h1 : (Path.ofList s₀ xs).events.get? j = some xs[j] := by
      simp [Path.ofList, ofList_get?, List.getElem?_eq_getElem hjlt]
    have h2 : (Path.ofList s₀ (xs ++ ys)).events.get? j = some xs[j] := by
      simp [Path.ofList, ofList_get?, List.getElem?_append_left hjlt,
        List.getElem?_eq_getElem hjlt]
    rw [stateAt_succ_some _ h2, stateAt_succ_some _ h1]

private theorem legal_ofList_append_singleton {S Act : Type} {A : Automaton S Act}
    {s₀ : S} {xs : List (Act × S)} (hleg : (Path.ofList s₀ xs).Legal A)
    {a : Act} {t : S} (hstep : A.step ((Path.ofList s₀ xs).stateAt xs.length) a t) :
    (Path.ofList s₀ (xs ++ [(a, t)])).Legal A := by
  intro j b u he
  simp only [Path.ofList, ofList_get?] at he
  by_cases hj : j < xs.length
  · rw [List.getElem?_append_left hj] at he
    rw [stateAt_ofList_append_prefix s₀ xs [(a, t)] j (Nat.le_of_lt hj)]
    exact hleg j b u he
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at he
    cases hdiff : j - xs.length with
    | zero =>
      have hjeq : j = xs.length := by omega
      subst hjeq
      simp only [hdiff, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      rw [stateAt_ofList_append_prefix s₀ xs [(a, t)] xs.length le_rfl]
      exact hstep
    | succ d =>
      simp [hdiff] at he

private theorem extend_with_inputs {S : Type} (A : Automaton S (Action n V))
    (hrole : A.role = algorithmRole) (s₀ : S) (v₀ : V) :
    ∀ (ps : List (Fin n)) (xs : List (Action n V × S)),
      (Path.ofList s₀ xs).Legal A →
      ∃ ys : List (Action n V × S),
        (Path.ofList s₀ (xs ++ ys)).Legal A ∧
        ys.map Prod.fst = ps.map (fun p => Action.init p v₀)
  | [], xs, hleg => ⟨[], by simpa using hleg, rfl⟩
  | p :: ps', xs, hleg => by
    have hinp : A.role (.init p v₀) = .input := by rw [hrole]; rfl
    obtain ⟨t, hstep⟩ := A.input_enabled ((Path.ofList s₀ xs).stateAt xs.length) (.init p v₀) hinp
    have hleg1 : (Path.ofList s₀ (xs ++ [(.init p v₀, t)])).Legal A :=
      legal_ofList_append_singleton hleg hstep
    obtain ⟨ys', hleg2, hmap'⟩ := extend_with_inputs A hrole s₀ v₀ ps' (xs ++ [(.init p v₀, t)]) hleg1
    refine ⟨(.init p v₀, t) :: ys', ?_, by simp [hmap']⟩
    simpa [List.append_assoc] using hleg2

private theorem filterMap_vis_of_map_fst {S : Type} (A : Automaton S (Action n V))
    (hrole : A.role = algorithmRole) (v₀ : V) :
    ∀ (ys : List (Action n V × S)) (ps : List (Fin n)),
      ys.map Prod.fst = ps.map (fun p => Action.init p v₀) →
      ys.filterMap (fun e => Option.guard (external A) e.1) = ps.map (fun p => Action.init p v₀)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, s) :: ys, p :: ps, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    have hext : external A (.init p v₀) = true := external_init A hrole p v₀
    have hguard : Option.guard (external A) (.init p v₀) = some (.init p v₀) := by
      simp [Option.guard, hext]
    simp only [List.filterMap_cons, hguard, List.map_cons]
    exact congrArg (Action.init p v₀ :: ·) (filterMap_vis_of_map_fst A hrole v₀ ys ps htail)

private theorem word_prefix_bound {α : Type} (w : Word α) :
    ∀ N : Nat, ∃ K ≤ N, (∀ k < K, (w.get? k).isSome) ∧ (K < N → w.get? K = none)
  | 0 => ⟨0, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  | N' + 1 => by
    obtain ⟨K, hKN', hall, hnone⟩ := word_prefix_bound w N'
    by_cases hlt : K < N'
    · exact ⟨K, Nat.le_succ_of_le hKN', hall, fun _ => hnone hlt⟩
    · have hKeq : K = N' := by omega
      subst hKeq
      cases h : w.get? K with
      | none => exact ⟨K, Nat.le_succ K, hall, fun _ => h⟩
      | some a =>
        refine ⟨K + 1, le_rfl, ?_, fun hlt' => absurd hlt' (Nat.lt_irrefl _)⟩
        intro k hk
        by_cases hklt : k < K
        · exact hall k hklt
        · have hkeq : k = K := by omega
          subst hkeq
          simp [h]

/-- Every I/O automaton with `role = algorithmRole` has an
`InputCompletionClosed` trace family, via taking a finite execution prefix
through the observed cutoff `N` and extending with missing `init` inputs using
`A.input_enabled`. -/
theorem isTrace_inputCompletionClosed {S : Type} (A : Automaton S (Action n V))
    (hrole : A.role = algorithmRole) :
    InputCompletionClosed (IsTrace A) := by
  classical
  intro w tr hwf N v₀
  obtain ⟨r, run, rfl⟩ := tr
  let vis : Action n V × S → Option (Action n V) := fun e => Option.guard (external A) e.1
  have hobs_eq : r.observable A = r.events.filterMap vis := observable_eq_filterMap r A
  obtain ⟨K, hKN, hKsome, hKnone⟩ := word_prefix_bound (r.observable A) N
  -- Find a finite event prefix length `M` whose visible projection captures
  -- exactly the first `K` observable letters of `r`.
  have hprefix : ∃ M : Nat,
      (∀ m < M, (r.events.get? m).isSome) ∧
      ((takeEvents r M).filterMap vis).length = K ∧
      (∀ k < K, ∀ a, (r.observable A).get? k = some a →
        ((takeEvents r M).filterMap vis)[k]? = some a) ∧
      (∀ k a, ((takeEvents r M).filterMap vis)[k]? = some a →
        k < K ∧ (r.observable A).get? k = some a) := by
    cases K with
    | zero =>
      refine ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => by simp [takeEvents] at h⟩
    | succ K' =>
      have hK's : ((r.observable A).get? K').isSome := hKsome K' (Nat.lt_succ_self K')
      cases ha₀ : (r.observable A).get? K' with
      | none => simp [ha₀] at hK's
      | some a₀ =>
        rw [hobs_eq, Word.filterMap_get?_iff] at ha₀
        obtain ⟨j₀, hcnt₀, hhit₀⟩ := ha₀
        obtain ⟨⟨b₀, t₀⟩, hj₀, hguard₀⟩ := Option.bind_eq_some_iff.mp hhit₀
        obtain ⟨rfl, hext₀⟩ := Option.guard_eq_some_iff.mp hguard₀
        let M := j₀ + 1
        have hsomeM : ∀ m < M, (r.events.get? m).isSome := by
          intro m hm
          cases hm' : r.events.get? m with
          | some _ => rfl
          | none =>
            have hnone := Word.none_of_le r.events hm' (Nat.le_of_lt_succ hm)
            rw [hj₀] at hnone
            cases hnone
        have hcntM : r.events.count vis M = K' + 1 := by
          rw [show M = j₀ + 1 from rfl, Word.count_succ, hcnt₀, hj₀]
          simp [vis, Option.guard, hext₀]
        have hlen_obs : ((takeEvents r M).filterMap vis).length = K' + 1 := by
          have htake : (takeEvents r M).take M = takeEvents r M :=
            List.take_of_length_le (Nat.le_of_eq (takeEvents_length r M hsomeM))
          calc ((takeEvents r M).filterMap vis).length
              = (((takeEvents r M).take M).filterMap vis).length := by rw [htake]
            _ = (Word.ofList (takeEvents r M)).count vis M := (count_ofList _ _ _).symm
            _ = r.events.count vis M := count_takeEvents r vis M hsomeM M le_rfl
            _ = K' + 1 := hcntM
        refine ⟨M, hsomeM, hlen_obs, ?_, ?_⟩
        · intro k hk a hka
          rw [hobs_eq, Word.filterMap_get?_iff] at hka
          obtain ⟨j, hcntj, hhitj⟩ := hka
          have hjltM : j < M := by
            by_contra hge
            have hmono : r.events.count vis M ≤ r.events.count vis j :=
              Word.rank_mono _ (Nat.le_of_not_lt hge)
            omega
          rw [← filterMap_ofList_get?, Word.filterMap_get?_iff]
          refine ⟨j, ?_, ?_⟩
          · rw [count_takeEvents r vis M hsomeM j (Nat.le_of_lt hjltM), hcntj]
          · simpa [ofList_get?, takeEvents_getElem? r M hsomeM j, if_pos hjltM] using hhitj
        · intro k a hka
          have hklt : k < K' + 1 := by
            rw [← hlen_obs]
            exact lt_length_of_getElem?_eq_some hka
          rw [← filterMap_ofList_get?, Word.filterMap_get?_iff] at hka
          obtain ⟨j, hcntj, hhitj⟩ := hka
          have hjltM : j < M := by
            by_contra hge
            simp [ofList_get?, takeEvents_getElem? r M hsomeM j, if_neg hge] at hhitj
          refine ⟨hklt, ?_⟩
          rw [hobs_eq, Word.filterMap_get?_iff]
          refine ⟨j, ?_, ?_⟩
          · rw [← count_takeEvents r vis M hsomeM j (Nat.le_of_lt hjltM), hcntj]
          · simpa [ofList_get?, takeEvents_getElem? r M hsomeM j, if_pos hjltM] using hhitj
  obtain ⟨M, hsomeM, hlen_obs, hobs_fwd, hobs_bwd⟩ := hprefix
  let xs := takeEvents r M
  let obs_xs := xs.filterMap vis
  have hleg_xs : (Path.ofList (r.stateAt 0) xs).Legal A :=
    legal_ofList_takeEvents run M hsomeM
  let ps : List (Fin n) :=
    (List.finRange n).filter (fun p => decide (¬ ∃ u, Action.init p u ∈ obs_xs))
  have hps_nodup : ps.Nodup := (List.nodup_finRange n).filter _
  obtain ⟨ys, hleg', hmap_ys⟩ := extend_with_inputs A hrole (r.stateAt 0) v₀ ps xs hleg_xs
  let r' : Path S (Action n V) := Path.ofList (r.stateAt 0) (xs ++ ys)
  let w' : Word (Action n V) := r'.observable A
  have hvis_ys : ys.filterMap vis = ps.map (fun p => Action.init p v₀) :=
    filterMap_vis_of_map_fst A hrole v₀ ys ps hmap_ys
  have hw'_get : ∀ k, w'.get? k = (obs_xs ++ ps.map (fun p => Action.init p v₀))[k]? := by
    intro k
    dsimp only [w', r']
    rw [observable_eq_filterMap, Path.ofList, filterMap_ofList_get?, List.filterMap_append, hvis_ys]
  refine ⟨w', ⟨r', ⟨run.1, hleg'⟩, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- UserWellFormed w'
    intro k₁ k₂ i u₁ u₂ h1 h2
    rw [hw'_get] at h1 h2
    by_cases hk1 : k₁ < obs_xs.length <;> by_cases hk2 : k₂ < obs_xs.length
    · rw [List.getElem?_append_left hk1] at h1
      rw [List.getElem?_append_left hk2] at h2
      exact hwf (hobs_bwd k₁ _ h1).2 (hobs_bwd k₂ _ h2).2
    · rw [List.getElem?_append_left hk1] at h1
      rw [List.getElem?_append_right (Nat.le_of_not_lt hk2)] at h2
      rw [map_getElem?] at h2
      cases hp : ps[k₂ - obs_xs.length]? with
      | none => simp [hp] at h2
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq, Action.init.injEq] at h2
        rcases h2 with ⟨rfl, _⟩
        have hmem_ps : p ∈ ps := mem_of_getElem?_eq_some hp
        simp only [ps, List.mem_filter, decide_eq_true_eq] at hmem_ps
        exact False.elim (hmem_ps.2 ⟨u₁, mem_of_getElem?_eq_some h1⟩)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hk1)] at h1
      rw [List.getElem?_append_left hk2] at h2
      rw [map_getElem?] at h1
      cases hp : ps[k₁ - obs_xs.length]? with
      | none => simp [hp] at h1
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq, Action.init.injEq] at h1
        rcases h1 with ⟨rfl, _⟩
        have hmem_ps : p ∈ ps := mem_of_getElem?_eq_some hp
        simp only [ps, List.mem_filter, decide_eq_true_eq] at hmem_ps
        exact False.elim (hmem_ps.2 ⟨u₂, mem_of_getElem?_eq_some h2⟩)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hk1), map_getElem?] at h1
      rw [List.getElem?_append_right (Nat.le_of_not_lt hk2), map_getElem?] at h2
      cases hp1 : ps[k₁ - obs_xs.length]? with
      | none => simp [hp1] at h1
      | some p1 =>
        cases hp2 : ps[k₂ - obs_xs.length]? with
        | none => simp [hp2] at h2
        | some p2 =>
          simp only [hp1, Option.map_some, Option.some.injEq, Action.init.injEq] at h1
          simp only [hp2, Option.map_some, Option.some.injEq, Action.init.injEq] at h2
          rcases h1 with ⟨rfl, _⟩
          rcases h2 with ⟨rfl, _⟩
          have hidx := getElem?_eq_of_nodup hps_nodup hp1 hp2
          omega
  · -- AllInit w'
    intro p
    by_cases hex : ∃ u, Action.init p u ∈ obs_xs
    · obtain ⟨u, hmem⟩ := hex
      obtain ⟨k, hk⟩ := exists_getElem?_of_mem hmem
      have hklt : k < obs_xs.length := lt_length_of_getElem?_eq_some hk
      exact ⟨k, u, by rw [hw'_get, List.getElem?_append_left hklt, hk]⟩
    · have hmem_ps : p ∈ ps := by
        simp [ps]
        exact fun u hu => hex ⟨u, hu⟩
      obtain ⟨m, hm⟩ := exists_getElem?_of_mem hmem_ps
      refine ⟨obs_xs.length + m, v₀, ?_⟩
      rw [hw'_get, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, map_getElem?, hm]
      rfl
  · -- Prefix agreement on observed letters below `N`
    intro k hkN a hka
    have hkK : k < K := by
      by_contra hge
      have hKltN : K < N := by omega
      have hnone := Word.none_of_le (r.observable A) (hKnone hKltN) (Nat.le_of_not_lt hge)
      rw [hka] at hnone
      cases hnone
    have hobs_k : obs_xs[k]? = some a := hobs_fwd k hkK a hka
    have hklt : k < obs_xs.length := lt_length_of_getElem?_eq_some hobs_k
    rw [hw'_get, List.getElem?_append_left hklt, hobs_k]
  · -- Every `init` in `w'` is either from `w` below `N` or has value `v₀`
    intro k i u hku
    rw [hw'_get] at hku
    by_cases hk : k < obs_xs.length
    · rw [List.getElem?_append_left hk] at hku
      obtain ⟨hkK, hwk⟩ := hobs_bwd k _ hku
      exact Or.inl ⟨Nat.lt_of_lt_of_le hkK hKN, hwk⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hk), map_getElem?] at hku
      cases hp : ps[k - obs_xs.length]? with
      | none => simp [hp] at hku
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq, Action.init.injEq] at hku
        exact Or.inr hku.2.symm

/-- Exercise 12.10(a) correspondence for any I/O automaton with `role = algorithmRole`. -/
theorem agreement_correspondence_automaton {S : Type} (A : Automaton S (Action n V))
    (hrole : A.role = algorithmRole) :
    (∀ w, IsTrace A w → UserWellFormed w → TraceSafety w) ↔
    (∀ w, IsTrace A w → UserWellFormed w → TraceDecisionSafety (agreementMapping n V) w) :=
  agreement_correspondence_of_closed (isTrace_inputCompletionClosed A hrole)

/-! ### 3. `k`-agreement decision mapping and trace completion
(Lynch §12.5, p. 390; Exercise 12.11, p. 394) -/

section
open Classical

/-- Finite set of distinct values appearing in a total vector `d : Fin n → V`. -/
noncomputable def vectorImage (d : Fin n → V) : Finset V :=
  Finset.univ.image d

theorem mem_vectorImage {d : Fin n → V} {v : V} :
    v ∈ vectorImage d ↔ ∃ i : Fin n, d i = v := by
  simp [vectorImage]

/-- `k`-agreement decision mapping (Lynch §12.5, p. 390; Exercise 12.11, p. 394):
every decided value appears among the inputs, and at most `k` distinct values
appear in the decision vector. Inhabited for every `0 < k`, including `n = 0`. -/
noncomputable def kAgreementMapping (k : Nat) (hk : 0 < k) (n : Nat) (V : Type) :
    DecisionMapping n V where
  allowed x d :=
    (∀ i : Fin n, ∃ j : Fin n, d i = x j) ∧
    (vectorImage d).card ≤ k
  nonempty x := by
    cases n with
    | zero =>
      refine ⟨x, fun i => Fin.elim0 i, ?_⟩
      simp [vectorImage]
    | succ m =>
      let i₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      refine ⟨fun _ => x i₀, fun _ => ⟨i₀, rfl⟩, ?_⟩
      have hsub : vectorImage (fun _ : Fin (m + 1) => x i₀) ⊆ {x i₀} := by
        intro v hv
        rw [mem_vectorImage] at hv
        obtain ⟨_, rfl⟩ := hv
        exact Finset.mem_singleton_self _
      calc (vectorImage (fun _ : Fin (m + 1) => x i₀)).card
          ≤ ({x i₀} : Finset V).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ k := hk

end

/-- Trace-level `k`-agreement palette bound (holds even on traces with partial
inputs): there exists a finite set `S` of at most `k` values containing every
decided value in `w`. -/
def TraceAtMostKDecisions (k : Nat) (w : Word (Action n V)) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧
    ∀ {m : Nat} {i : Fin n} {v : V}, w.get? m = some (.decide i v) → v ∈ S

theorem TraceAtMostKDecisions.card_le {k : Nat} {w : Word (Action n V)}
    (hpal : TraceAtMostKDecisions k w) {T : Finset V}
    (hT : ∀ v ∈ T, ∃ m i, w.get? m = some (.decide i v)) :
    T.card ≤ k := by
  obtain ⟨S, hScard, hSmem⟩ := hpal
  have hsub : T ⊆ S := by
    intro v hv
    obtain ⟨m, i, hm⟩ := hT v hv
    exact hSmem hm
  exact (Finset.card_le_card hsub).trans hScard

theorem TraceAtMostKDecisions.pigeonhole {k : Nat} {w : Word (Action n V)}
    (hpal : TraceAtMostKDecisions k w) (f : Fin (k + 1) → Nat × Fin n × V)
    (hf : ∀ a : Fin (k + 1), w.get? (f a).1 = some (.decide (f a).2.1 (f a).2.2)) :
    ∃ a b : Fin (k + 1), a ≠ b ∧ (f a).2.2 = (f b).2.2 := by
  classical
  by_contra hno
  have hinj : Function.Injective (fun a : Fin (k + 1) => (f a).2.2) := by
    intro a b hab
    by_contra hne
    exact hno ⟨a, b, hne, hab⟩
  obtain ⟨S, hScard, hSmem⟩ := hpal
  have hsub : Finset.univ.image (fun a : Fin (k + 1) => (f a).2.2) ⊆ S := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨a, rfl⟩ := hv
    exact hSmem (hf a)
  have hcard : k + 1 ≤ k := by
    calc k + 1
        = Fintype.card (Fin (k + 1)) := (Fintype.card_fin (k + 1)).symm
      _ = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_univ).symm
      _ = (Finset.univ.image (fun a : Fin (k + 1) => (f a).2.2)).card :=
            (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ k := hScard
  omega

/-- Actual trace completion for `k`-agreement: given unique decisions per port,
strong validity, and a `k`-palette bound on `w`, whenever all inputs arrive
we complete the observed decisions to a total vector in `kAgreementMapping` by
filling undecided ports with an already decided value if one exists, or
otherwise with `x 0` for positive `n` (and `x` itself for `n = 0`). -/
theorem traceDecisionValidity_kAgreement_of_properties {k : Nat} (hk : 0 < k)
    {w : Word (Action n V)}
    (huniq : ∀ {m₁ m₂ i u v},
      w.get? m₁ = some (.decide i u) → w.get? m₂ = some (.decide i v) → m₁ = m₂)
    (hvalid : TraceStrongValidity w)
    (hpal : TraceAtMostKDecisions k w) :
    TraceDecisionValidity (kAgreementMapping k hk n V) w := by
  classical
  intro _ x hmatch
  obtain ⟨S, hScard, hSmem⟩ := hpal
  by_cases hhas : ∃ m₀ i₀ v₀, w.get? m₀ = some (.decide i₀ v₀)
  · obtain ⟨m₀, i₀, v₀, hdec₀⟩ := hhas
    let d : Fin n → V := fun i =>
      if h : ∃ m v, w.get? m = some (.decide i v) then
        Classical.choose (Classical.choose_spec h)
      else
        v₀
    refine ⟨d, ⟨?_, ?_⟩, ?_⟩
    · -- Every completed decision appears among inputs `x`
      intro i
      dsimp only [d]
      by_cases hi : ∃ m v, w.get? m = some (.decide i v)
      · rw [dif_pos hi]
        have hspec := Classical.choose_spec (Classical.choose_spec hi)
        obtain ⟨p, _, j, hinit⟩ := hvalid hspec
        exact ⟨j, (hmatch hinit).symm⟩
      · rw [dif_neg hi]
        obtain ⟨p, _, j, hinit⟩ := hvalid hdec₀
        exact ⟨j, (hmatch hinit).symm⟩
    · -- Image cardinality is at most `k` because every entry lies in `S`
      have hsub : vectorImage d ⊆ S := by
        intro v hv
        rw [mem_vectorImage] at hv
        obtain ⟨i, rfl⟩ := hv
        dsimp only [d]
        by_cases hi : ∃ m u, w.get? m = some (.decide i u)
        · rw [dif_pos hi]
          exact hSmem (Classical.choose_spec (Classical.choose_spec hi))
        · rw [dif_neg hi]
          exact hSmem hdec₀
      exact (Finset.card_le_card hsub).trans hScard
    · -- `d` extends all observed decisions in `w`
      intro m i v hm
      have hi : ∃ m' v', w.get? m' = some (.decide i v') := ⟨m, v, hm⟩
      dsimp only [d]
      rw [dif_pos hi]
      have hspec := Classical.choose_spec (Classical.choose_spec hi)
      have hmeq : Classical.choose hi = m := huniq hspec hm
      have hv := Option.some.inj (hspec.symm.trans (hmeq.symm ▸ hm))
      exact (Action.decide.inj hv).2
  · -- No decisions occurred in `w`: use `x 0` for positive `n` (and `x` for `n = 0`)
    obtain ⟨d, hd⟩ := (kAgreementMapping k hk n V).nonempty x
    refine ⟨d, hd, ?_⟩
    intro m i v hm
    exact False.elim (hhas ⟨m, i, v, hm⟩)

/-! ### 4. SWMR read/write register algorithm for `k`-agreement
(Lynch §12.5, Theorem 12.12, p. 390) -/

/-- Local control state of a process in the SWMR `k`-agreement algorithm.
Owners (`i.val < k`) must execute `.write input` to publish to their own
SWMR register before entering `.scan`, `.ready`, or `.done`. -/
inductive Phase (n : Nat) (V : Type) where
  | idle
  | write (input : V)
  | scan (cursor : Fin n)
  | ready (val : V)
  | done
  deriving DecidableEq

/-- Global state of the SWMR `k`-agreement system: per-process local phases,
one `Option V` SWMR register per index, and per-process stopped flags. -/
structure State (n : Nat) (V : Type) where
  proc : Fin n → Phase n V
  reg : Fin n → Option V
  stopped : Fin n → Bool

/-- Initial global state: all processes `.idle`, all registers `none`, none stopped. -/
def start : State n V where
  proc _ := .idle
  reg _ := none
  stopped _ := false

/-- Cyclic successor on `Fin n` used by deterministic single-cell scanning. -/
def nextCursor {n : Nat} (c : Fin n) : Fin n :=
  ⟨(c.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)⟩

/-- Input handler for `init(i, v)`: always enabled. If `i` is not stopped and
still `.idle`, owners (`i.val < k`) move to `.write v` and non-owners move to
`.scan i`. Stopped or already-initialized ports ignore subsequent `init`s. -/
def receive (k : Nat) (s : State n V) (i : Fin n) (v : V) : State n V :=
  if s.stopped i = false then
    match s.proc i with
    | .idle =>
      let nextPhase : Phase n V := if i.val < k then .write v else .scan i
      { s with proc := Function.update s.proc i nextPhase }
    | _ => s
  else
    s

/-- Input handler for `stop(i)`: always enabled, marks `i` as stopped while
leaving `proc` and all shared registers `reg` intact. -/
def stopProc (s : State n V) (i : Fin n) : State n V :=
  { s with stopped := Function.update s.stopped i true }

/-- Single-writer register publication step by designated owner `i` (`i.val < k`):
writes `v` once to `reg i` (requiring `s.reg i = none`) and advances to `.scan i`. -/
def WriteStep (k : Nat) (s : State n V) (i : Fin n) (t : State n V) : Prop :=
  s.stopped i = false ∧
  i.val < k ∧
  ∃ v : V,
    s.proc i = .write v ∧
    s.reg i = none ∧
    t = { s with
      proc := Function.update s.proc i (.scan i)
      reg := Function.update s.reg i (some v) }

/-- Single-register atomic read step by process `i` at its current cursor `c`:
inspects only `s.reg c`, never mutates `s.reg`, and either enters `.ready v`
(if `s.reg c = some v`) or advances to `.scan (nextCursor c)` (if `none`). -/
def ReadStep (s : State n V) (i : Fin n) (t : State n V) : Prop :=
  s.stopped i = false ∧
  ∃ c : Fin n,
    s.proc i = .scan c ∧
    match s.reg c with
    | some v => t = { s with proc := Function.update s.proc i (.ready v) }
    | none   => t = { s with proc := Function.update s.proc i (.scan (nextCursor c)) }

/-- Local output step `decide(i, v)`: does not mutate `s.reg`. -/
def DecideStep (s : State n V) (i : Fin n) (v : V) (t : State n V) : Prop :=
  s.stopped i = false ∧
  s.proc i = .ready v ∧
  t = { s with proc := Function.update s.proc i .done }

/-- Transition relation of the SWMR `k`-agreement automaton. The internal
`.access i` label dispatches explicitly to disjoint `WriteStep` and `ReadStep`
rules. -/
def Step (k : Nat) (s : State n V) (a : Action n V) (t : State n V) : Prop :=
  match a with
  | .init i v   => t = receive k s i v
  | .stop i     => t = stopProc s i
  | .access i   => WriteStep k s i t ∨ ReadStep s i t
  | .decide i v => DecideStep s i v t

/-- The open SWMR `k`-agreement I/O automaton. -/
def system (k : Nat) : Automaton (State n V) (Action n V) where
  initial s := s = start
  role := algorithmRole
  step := Step k
  initialized := ⟨start, rfl⟩
  step_labeled := by
    intro s a t _ e
    cases a <;> cases e
  input_enabled := by
    intro s a h
    cases a with
    | init i v => exact ⟨receive k s i v, rfl⟩
    | stop i => exact ⟨stopProc s i, rfl⟩
    | access _ => cases h
    | decide _ _ => cases h

/-- Weak process-task fairness partition: one task per process `i : Fin n`,
owning `.access i` (both write and read) and `.decide i v`. -/
def tasks (k : Nat) : TaskPartition (system (n := n) (V := V) k) where
  Task := Fin n
  member i a := StoppingRMWAgreement.owner a = some i
  nonempty i := ⟨.access i, rfl⟩
  covers a := by
    cases a <;> simp [LocallyControlled, system, algorithmRole, StoppingRMWAgreement.owner]
  disjoint h g := Option.some.inj (h.symm.trans g)

/-! #### SWMR ownership, footprint, locality, and stop semantics -/

/-- Port associated with any action. -/
def actionPort : Action n V → Fin n
  | .init i _   => i
  | .stop i     => i
  | .access i   => i
  | .decide i _ => i

theorem receive_reg (k : Nat) (s : State n V) (i : Fin n) (v : V) :
    (receive k s i v).reg = s.reg := by
  unfold receive
  by_cases hs : s.stopped i = false
  · rw [if_pos hs]
    cases s.proc i <;> try rfl
  · rw [if_neg hs]

theorem receive_stopped (k : Nat) (s : State n V) (i : Fin n) (v : V) :
    (receive k s i v).stopped = s.stopped := by
  unfold receive
  by_cases hs : s.stopped i = false
  · rw [if_pos hs]
    cases s.proc i <;> try rfl
  · rw [if_neg hs]

theorem receive_proc_of_ne (k : Nat) (s : State n V) {i j : Fin n} (v : V) (hne : j ≠ i) :
    (receive k s i v).proc j = s.proc j := by
  unfold receive
  by_cases hs : s.stopped i = false
  · rw [if_pos hs]
    cases s.proc i <;> try rfl
    by_cases ho : i.val < k <;> simp [ho, hne]
  · rw [if_neg hs]

theorem writeStep_owner {k : Nat} {s t : State n V} {i : Fin n}
    (hw : WriteStep k s i t) : i.val < k :=
  hw.2.1

theorem writeStep_once {k : Nat} {s t : State n V} {i : Fin n}
    (hw : WriteStep k s i t) : s.reg i = none := by
  obtain ⟨_, _, _, _, hnone, _⟩ := hw
  exact hnone

theorem writeStep_footprint {k : Nat} {s t : State n V} {i : Fin n}
    (hw : WriteStep k s i t) :
    (∀ j, j ≠ i → t.reg j = s.reg j) ∧
    (∀ j, j ≠ i → t.proc j = s.proc j) ∧
    t.stopped = s.stopped := by
  obtain ⟨_, _, _, _, _, rfl⟩ := hw
  exact ⟨fun _ hj => Function.update_of_ne hj ..,
         fun _ hj => Function.update_of_ne hj .., rfl⟩

theorem readStep_no_heap_mutation {s t : State n V} {i : Fin n}
    (hr : ReadStep s i t) : t.reg = s.reg := by
  obtain ⟨_, c, _, hbody⟩ := hr
  cases hreg : s.reg c <;> simp only [hreg] at hbody <;> subst hbody <;> rfl

theorem readStep_proc_footprint {s t : State n V} {i : Fin n}
    (hr : ReadStep s i t) :
    (∀ j, j ≠ i → t.proc j = s.proc j) ∧ t.stopped = s.stopped := by
  obtain ⟨_, c, _, hbody⟩ := hr
  cases hreg : s.reg c <;> simp only [hreg] at hbody <;> subst hbody <;>
    exact ⟨fun _ hj => Function.update_of_ne hj .., rfl⟩

/-- Single-cell read locality: a `ReadStep` of process `i` with cursor `c`
depends only on `i`'s local state (`proc i`, `stopped i`) and the single
register cell `reg c`. -/
theorem readStep_single_cell_locality {s t s' : State n V} {i c : Fin n}
    (hr : ReadStep s i t) (hcur : s.proc i = .scan c)
    (hp : s'.proc i = s.proc i) (hstop : s'.stopped i = s.stopped i)
    (hcell : s'.reg c = s.reg c) :
    ∃ t' : State n V, ReadStep s' i t' ∧ t'.proc i = t.proc i ∧ t'.reg = s'.reg := by
  obtain ⟨hlive, c', hc', hbody⟩ := hr
  rw [hcur] at hc'
  cases hc'
  cases hreg : s.reg c with
  | some v =>
    simp only [hreg] at hbody
    subst hbody
    refine ⟨{ s' with proc := Function.update s'.proc i (.ready v) }, ?_, by simp, rfl⟩
    refine ⟨hstop.trans hlive, c, hp.trans hcur, ?_⟩
    simp [hcell, hreg]
  | none =>
    simp only [hreg] at hbody
    subst hbody
    refine ⟨{ s' with proc := Function.update s'.proc i (.scan (nextCursor c)) }, ?_, by simp, rfl⟩
    refine ⟨hstop.trans hlive, c, hp.trans hcur, ?_⟩
    simp [hcell, hreg]

theorem writeStep_readStep_disjoint {k : Nat} {s t₁ t₂ : State n V} {i : Fin n} :
    ¬ (WriteStep k s i t₁ ∧ ReadStep s i t₂) := by
  rintro ⟨⟨_, _, v, hw, _⟩, ⟨_, c, hr, _⟩⟩
  rw [hw] at hr
  cases hr

theorem decideStep_no_heap_mutation {s t : State n V} {i : Fin n} {v : V}
    (hd : DecideStep s i v t) : t.reg = s.reg := by
  obtain ⟨_, _, rfl⟩ := hd
  rfl

theorem inputStep_no_heap_mutation {k : Nat} {s t : State n V} {i : Fin n} {v : V} :
    (Step k s (.init i v) t → t.reg = s.reg) ∧
    (Step k s (.stop i) t → t.reg = s.reg) :=
  ⟨fun h => by subst h; exact receive_reg k s i v, fun h => by subst h; rfl⟩

/-- SWMR ownership: the only step that can mutate register `j` is a `WriteStep`
by its designated owner `j` (with `j.val < k`). -/
theorem step_reg_change_only_by_owner_write {k : Nat} {s t : State n V}
    {a : Action n V} {j : Fin n}
    (hst : Step k s a t) (hchg : t.reg j ≠ s.reg j) :
    a = .access j ∧ WriteStep k s j t ∧ j.val < k := by
  cases a with
  | init i v =>
    subst hst
    exact False.elim (hchg (by rw [receive_reg]))
  | stop i =>
    subst hst
    exact False.elim (hchg rfl)
  | decide i v =>
    exact False.elim (hchg (by rw [decideStep_no_heap_mutation hst]))
  | access i =>
    rcases hst with hw | hr
    · by_cases hij : j = i
      · subst hij
        exact ⟨rfl, hw, hw.2.1⟩
      · exact False.elim (hchg ((writeStep_footprint hw).1 j hij))
    · exact False.elim (hchg (by rw [readStep_no_heap_mutation hr]))

/-- Register permanence: once written, a register value persists across all
future transitions (including after its writer stops). -/
theorem step_reg_permanent {k : Nat} {s t : State n V} {a : Action n V}
    {j : Fin n} {v : V} (hst : Step k s a t) (hreg : s.reg j = some v) :
    t.reg j = some v := by
  by_contra hne
  have hchg : t.reg j ≠ s.reg j := by rw [hreg]; exact hne
  obtain ⟨_, hw, _⟩ := step_reg_change_only_by_owner_write hst hchg
  have hnone := writeStep_once hw
  rw [hreg] at hnone
  cases hnone

/-- Stopping port `i` disables all locally controlled actions owned by `i`. -/
theorem step_stopped_disables_controlled {k : Nat} {s t : State n V}
    {a : Action n V} {i : Fin n}
    (hst : Step k s a t) (hstop : s.stopped i = true)
    (hown : StoppingRMWAgreement.owner a = some i) : False := by
  cases a with
  | init _ _ | stop _ => cases hown
  | access j =>
    have hij : j = i := Option.some.inj hown
    subst hij
    rcases hst with hw | hr
    · exact Bool.noConfusion (hstop.symm.trans hw.1)
    · exact Bool.noConfusion (hstop.symm.trans hr.1)
  | decide j v =>
    have hij : j = i := Option.some.inj hown
    subst hij
    exact Bool.noConfusion (hstop.symm.trans (show DecideStep s j v t from hst).1)

/-- `init` remains enabled in every state, including after port `i` has stopped. -/
theorem step_init_enabled_after_stop (k : Nat) (s : State n V) (i : Fin n) (v : V) :
    ∃ t : State n V, Step k s (.init i v) t :=
  ⟨receive k s i v, rfl⟩

/-- Process locality: any action at port `actionPort a` leaves all other ports'
local phases and stopped flags unchanged. -/
theorem step_process_locality {k : Nat} {s t : State n V} {a : Action n V} {j : Fin n}
    (hst : Step k s a t) (hne : j ≠ actionPort a) :
    t.proc j = s.proc j ∧ t.stopped j = s.stopped j := by
  cases a with
  | init i v =>
    subst hst
    exact ⟨receive_proc_of_ne k s v hne, by rw [receive_stopped]⟩
  | stop i =>
    subst hst
    exact ⟨rfl, Function.update_of_ne hne ..⟩
  | access i =>
    rcases hst with hw | hr
    · exact ⟨(writeStep_footprint hw).2.1 j hne, by rw [(writeStep_footprint hw).2.2]⟩
    · exact ⟨(readStep_proc_footprint hr).1 j hne, by rw [(readStep_proc_footprint hr).2]⟩
  | decide i v =>
    obtain ⟨_, _, rfl⟩ := hst
    exact ⟨Function.update_of_ne hne .., rfl⟩

/-! ### 5. Path invariants, genuine provenance, and fixed finite palette witness -/

abbrev Run (n : Nat) (V : Type) := Path (State n V) (Action n V)

def Event (r : Run n V) (m : Nat) (a : Action n V) : Prop :=
  ∃ t, r.events.get? m = some (a, t)

def Before (r : Run n V) (m : Nat) (a : Action n V) : Prop :=
  ∃ p < m, Event r p a

def PathStopped (r : Run n V) (i : Fin n) : Prop :=
  ∃ m, Event r m (.stop i)

section
open Classical

noncomputable def pathStoppedPorts (r : Run n V) : Finset (Fin n) :=
  Finset.univ.filter (fun i => PathStopped r i)

theorem mem_pathStoppedPorts {r : Run n V} {i : Fin n} :
    i ∈ pathStoppedPorts r ↔ PathStopped r i := by
  simp [pathStoppedPorts]

end

theorem reg_mono {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {j : Fin n} {v : V} {m₁ m₂ : Nat} (hle : m₁ ≤ m₂)
    (h : (r.stateAt m₁).reg j = some v) :
    (r.stateAt m₂).reg j = some v := by
  induction hle with
  | refl => exact h
  | @step m _ ih =>
    cases he : r.events.get? m with
    | none =>
      rw [stateAt_succ_none r he]
      exact ih
    | some e =>
      rcases e with ⟨a, t⟩
      rw [stateAt_succ_some r he]
      exact step_reg_permanent (run.2 m a t he) ih

theorem step_proc_ne_idle {k : Nat} {s t : State n V} {a : Action n V} {i : Fin n}
    (hst : Step k s a t) (hne : s.proc i ≠ .idle) : t.proc i ≠ .idle := by
  by_cases hport : i = actionPort a
  · cases a with
    | init p v =>
      subst hst
      dsimp only [actionPort] at hport
      subst hport
      unfold receive
      by_cases hs : s.stopped i = false
      · rw [if_pos hs]
        cases hp : s.proc i with
        | idle => exact False.elim (hne hp)
        | write _ | scan _ | ready _ | done => exact hne
      · rw [if_neg hs]; exact hne
    | stop p =>
      subst hst; exact hne
    | access p =>
      dsimp only [actionPort] at hport
      subst hport
      rcases hst with hw | hr
      · obtain ⟨_, _, _, _, _, rfl⟩ := hw
        simp
      · obtain ⟨_, c, _, hbody⟩ := hr
        cases hreg : s.reg c <;> simp only [hreg] at hbody <;> subst hbody <;> simp
    | decide p v =>
      dsimp only [actionPort] at hport
      subst hport
      obtain ⟨_, _, rfl⟩ := hst
      simp
  · rw [(step_process_locality hst hport).1]
    exact hne

theorem proc_ne_idle_mono {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {i : Fin n} {m₁ m₂ : Nat} (hle : m₁ ≤ m₂)
    (h : (r.stateAt m₁).proc i ≠ .idle) :
    (r.stateAt m₂).proc i ≠ .idle := by
  induction hle with
  | refl => exact h
  | @step m _ ih =>
    cases he : r.events.get? m with
    | none => rw [stateAt_succ_none r he]; exact ih
    | some e =>
      rcases e with ⟨a, t⟩
      rw [stateAt_succ_some r he]
      exact step_proc_ne_idle (run.2 m a t he) ih

/-- Inductive path history invariant at step index `m`. -/
structure History (k : Nat) (r : Run n V) (m : Nat) : Prop where
  reg_owner : ∀ j v, (r.stateAt m).reg j = some v → j.val < k
  write_owner : ∀ i v, (r.stateAt m).proc i = .write v → i.val < k
  reg_none_of_idle_or_write : ∀ i,
    ((r.stateAt m).proc i = .idle ∨ ∃ v, (r.stateAt m).proc i = .write v) →
    (r.stateAt m).reg i = none
  reg_provenance : ∀ j v, (r.stateAt m).reg j = some v →
    ∃ p < m, Event r p (.init j v)
  write_provenance : ∀ i v, (r.stateAt m).proc i = .write v →
    ∃ p < m, Event r p (.init i v)
  active_has_init : ∀ i, (r.stateAt m).proc i ≠ .idle →
    ∃ p < m, ∃ u, Event r p (.init i u)
  ready_from_reg : ∀ i v, (r.stateAt m).proc i = .ready v →
    ∃ j : Fin n, (r.stateAt m).reg j = some v
  done_of_decided : ∀ p < m, ∀ i v, Event r p (.decide i v) →
    (r.stateAt m).proc i = .done
  decided_of_done : ∀ i, (r.stateAt m).proc i = .done →
    ∃ p < m, ∃ v, Event r p (.decide i v)
  stopped_iff : ∀ i, (r.stateAt m).stopped i = true ↔
    ∃ p < m, Event r p (.stop i)
  owner_published : ∀ i, i.val < k →
    (r.stateAt m).proc i ≠ .idle → (∀ v, (r.stateAt m).proc i ≠ .write v) →
    ((r.stateAt m).reg i).isSome = true

theorem history {k : Nat} {r : Run n V} (run : r.IsExecution (system k)) :
    ∀ m : Nat, History k r m
  | 0 => by
    have h0 : r.stateAt 0 = start := run.1
    refine
      { reg_owner := fun j v h => by rw [h0] at h; cases h
        write_owner := fun i v h => by rw [h0] at h; cases h
        reg_none_of_idle_or_write := fun i _ => by rw [h0]; rfl
        reg_provenance := fun j v h => by rw [h0] at h; cases h
        write_provenance := fun i v h => by rw [h0] at h; cases h
        active_has_init := fun i h => by rw [h0] at h; exact False.elim (h rfl)
        ready_from_reg := fun i v h => by rw [h0] at h; cases h
        done_of_decided := fun p hp => absurd hp (Nat.not_lt_zero _)
        decided_of_done := fun i h => by rw [h0] at h; cases h
        stopped_iff := fun i => by
          rw [h0]
          simp [start]
        owner_published := fun i _ hne => by rw [h0] at hne; exact False.elim (hne rfl) }
  | m + 1 => by
    have ih := history run m
    cases he : r.events.get? m with
    | none =>
      have hst : r.stateAt (m + 1) = r.stateAt m := stateAt_succ_none r he
      have no_at_m : ∀ a, ¬ Event r m a := by
        intro a ⟨t, ht⟩
        rw [he] at ht
        cases ht
      refine
        { reg_owner := fun j v h => ih.reg_owner j v (hst ▸ h)
          write_owner := fun i v h => ih.write_owner i v (hst ▸ h)
          reg_none_of_idle_or_write := fun i h => by
            rw [hst]; exact ih.reg_none_of_idle_or_write i (hst ▸ h)
          reg_provenance := fun j v h => by
            obtain ⟨p, hp, ev⟩ := ih.reg_provenance j v (hst ▸ h)
            exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
          write_provenance := fun i v h => by
            obtain ⟨p, hp, ev⟩ := ih.write_provenance i v (hst ▸ h)
            exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
          active_has_init := fun i h => by
            obtain ⟨p, hp, ev⟩ := ih.active_has_init i (hst ▸ h)
            exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
          ready_from_reg := fun i v h => by
            obtain ⟨j, hj⟩ := ih.ready_from_reg i v (hst ▸ h)
            exact ⟨j, by rw [hst]; exact hj⟩
          done_of_decided := fun p hp i v ev => by
            by_cases hpm : p = m
            · subst hpm; exact False.elim (no_at_m _ ev)
            · rw [hst]; exact ih.done_of_decided p (by omega) i v ev
          decided_of_done := fun i h => by
            obtain ⟨p, hp, v, ev⟩ := ih.decided_of_done i (hst ▸ h)
            exact ⟨p, Nat.lt_succ_of_lt hp, v, ev⟩
          stopped_iff := fun i => by
            rw [hst, ih.stopped_iff i]
            constructor
            · rintro ⟨p, hp, ev⟩; exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
            · rintro ⟨p, hp, ev⟩
              by_cases hpm : p = m
              · subst hpm; exact False.elim (no_at_m _ ev)
              · exact ⟨p, by omega, ev⟩
          owner_published := fun i hi h1 h2 => by
            rw [hst]; exact ih.owner_published i hi (hst ▸ h1) (fun v => hst ▸ h2 v) }
    | some e =>
      rcases e with ⟨a, t⟩
      have hpost : r.stateAt (m + 1) = t := stateAt_succ_some r he
      have step_m : Step k (r.stateAt m) a t := run.2 m a t he
      have ev_at_m : ∀ b, Event r m b → b = a := by
        intro b ⟨t', ht'⟩
        rw [he] at ht'
        exact (Prod.mk.inj (Option.some.inj ht')).1.symm
      cases a with
      | init i₀ v₀ =>
        have ht : t = receive k (r.stateAt m) i₀ v₀ := step_m
        have hreg : t.reg = (r.stateAt m).reg := by rw [ht]; exact receive_reg k _ i₀ v₀
        have hstop : t.stopped = (r.stateAt m).stopped := by rw [ht]; exact receive_stopped k _ i₀ v₀
        have hchanged_or :
            (t.proc = (r.stateAt m).proc) ∨
            ((r.stateAt m).stopped i₀ = false ∧ (r.stateAt m).proc i₀ = .idle ∧
              t.proc = Function.update (r.stateAt m).proc i₀
                (if i₀.val < k then .write v₀ else .scan i₀)) := by
          rw [ht]
          unfold receive
          by_cases hs : (r.stateAt m).stopped i₀ = false
          · rw [if_pos hs]
            cases hp : (r.stateAt m).proc i₀ with
            | idle => exact Or.inr ⟨hs, rfl, rfl⟩
            | write _ | scan _ | ready _ | done => exact Or.inl rfl
          · rw [if_neg hs]; exact Or.inl rfl
        refine
          { reg_owner := fun j v h => ih.reg_owner j v (by rw [← hreg, ← hpost]; exact h)
            write_owner := fun i v h => by
              rw [hpost] at h
              rcases hchanged_or with heq | ⟨_, _, hupd⟩
              · exact ih.write_owner i v (heq ▸ h)
              · by_cases hij : i = i₀
                · subst hij
                  rw [hupd] at h
                  simp only [Function.update, ↓reduceIte] at h
                  by_cases ho : i.val < k
                  · exact ho
                  · rw [if_neg ho] at h; cases h
                · rw [hupd, Function.update_of_ne hij] at h
                  exact ih.write_owner i v h
            reg_none_of_idle_or_write := fun i h => by
              rw [hpost, hreg]
              rw [hpost] at h
              rcases hchanged_or with heq | ⟨_, hidle, hupd⟩
              · exact ih.reg_none_of_idle_or_write i (heq ▸ h)
              · by_cases hij : i = i₀
                · subst hij
                  exact ih.reg_none_of_idle_or_write i (Or.inl hidle)
                · rw [hupd, Function.update_of_ne hij] at h
                  exact ih.reg_none_of_idle_or_write i h
            reg_provenance := fun j v h => by
              obtain ⟨p, hp, ev⟩ := ih.reg_provenance j v (by rw [← hreg, ← hpost]; exact h)
              exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
            write_provenance := fun i v h => by
              rw [hpost] at h
              rcases hchanged_or with heq | ⟨_, _, hupd⟩
              · obtain ⟨p, hp, ev⟩ := ih.write_provenance i v (heq ▸ h)
                exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
              · by_cases hij : i = i₀
                · subst hij
                  rw [hupd] at h
                  by_cases ho : i.val < k
                  · simp [ho] at h
                    subst h
                    exact ⟨m, Nat.lt_succ_self m, ⟨t, he⟩⟩
                  · simp [ho] at h
                · rw [hupd, Function.update_of_ne hij] at h
                  obtain ⟨p, hp, ev⟩ := ih.write_provenance i v h
                  exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
            active_has_init := fun i h => by
              rw [hpost] at h
              rcases hchanged_or with heq | ⟨_, _, hupd⟩
              · obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i (heq ▸ h)
                exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
              · by_cases hij : i = i₀
                · subst hij
                  exact ⟨m, Nat.lt_succ_self m, v₀, ⟨t, he⟩⟩
                · rw [hupd, Function.update_of_ne hij] at h
                  obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i h
                  exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
            ready_from_reg := fun i v h => by
              rw [hpost, hreg]
              rw [hpost] at h
              rcases hchanged_or with heq | ⟨_, _, hupd⟩
              · exact ih.ready_from_reg i v (heq ▸ h)
              · by_cases hij : i = i₀
                · subst hij
                  rw [hupd] at h
                  by_cases ho : i.val < k <;> simp [ho] at h
                · rw [hupd, Function.update_of_ne hij] at h
                  exact ih.ready_from_reg i v h
            done_of_decided := fun p hp i v ev => by
              by_cases hpm : p = m
              · subst hpm; cases ev_at_m _ ev
              · have hdone : (r.stateAt m).proc i = .done :=
                  ih.done_of_decided p (by omega) i v ev
                rw [hpost]
                rcases hchanged_or with heq | ⟨_, hidle, hupd⟩
                · rw [heq]; exact hdone
                · by_cases hij : i = i₀
                  · subst hij; rw [hidle] at hdone; cases hdone
                  · rw [hupd, Function.update_of_ne hij]; exact hdone
            decided_of_done := fun i h => by
              rw [hpost] at h
              rcases hchanged_or with heq | ⟨_, _, hupd⟩
              · obtain ⟨p, hp, v, ev⟩ := ih.decided_of_done i (heq ▸ h)
                exact ⟨p, Nat.lt_succ_of_lt hp, v, ev⟩
              · by_cases hij : i = i₀
                · subst hij
                  rw [hupd] at h
                  by_cases ho : i.val < k <;> simp [ho] at h
                · rw [hupd, Function.update_of_ne hij] at h
                  obtain ⟨p, hp, v, ev⟩ := ih.decided_of_done i h
                  exact ⟨p, Nat.lt_succ_of_lt hp, v, ev⟩
            stopped_iff := fun i => by
              rw [hpost, hstop, ih.stopped_iff i]
              constructor
              · rintro ⟨p, hp, ev⟩; exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
              · rintro ⟨p, hp, ev⟩
                by_cases hpm : p = m
                · subst hpm; cases ev_at_m _ ev
                · exact ⟨p, by omega, ev⟩
            owner_published := fun i hi h1 h2 => by
              rw [hpost, hreg]
              rw [hpost] at h1 h2
              rcases hchanged_or with heq | ⟨_, _, hupd⟩
              · exact ih.owner_published i hi (heq ▸ h1) (fun v => heq ▸ h2 v)
              · by_cases hij : i = i₀
                · subst hij
                  rw [hupd] at h2
                  exact False.elim (h2 v₀ (by simp [hi]))
                · rw [hupd, Function.update_of_ne hij] at h1
                  exact ih.owner_published i hi h1 (fun v => by
                    have hv := h2 v; rw [hupd, Function.update_of_ne hij] at hv; exact hv) }
      | stop i₀ =>
        have ht : t = stopProc (r.stateAt m) i₀ := step_m
        have hproc : t.proc = (r.stateAt m).proc := by rw [ht]; rfl
        have hreg : t.reg = (r.stateAt m).reg := by rw [ht]; rfl
        refine
          { reg_owner := fun j v h => ih.reg_owner j v (by rw [← hreg, ← hpost]; exact h)
            write_owner := fun i v h => ih.write_owner i v (by rw [← hproc, ← hpost]; exact h)
            reg_none_of_idle_or_write := fun i h => by
              rw [hpost, hreg]
              exact ih.reg_none_of_idle_or_write i (by rw [← hproc, ← hpost]; exact h)
            reg_provenance := fun j v h => by
              obtain ⟨p, hp, ev⟩ := ih.reg_provenance j v (by rw [← hreg, ← hpost]; exact h)
              exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
            write_provenance := fun i v h => by
              obtain ⟨p, hp, ev⟩ := ih.write_provenance i v (by rw [← hproc, ← hpost]; exact h)
              exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
            active_has_init := fun i h => by
              obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i (by rw [← hproc, ← hpost]; exact h)
              exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
            ready_from_reg := fun i v h => by
              rw [hpost, hreg]
              exact ih.ready_from_reg i v (by rw [← hproc, ← hpost]; exact h)
            done_of_decided := fun p hp i v ev => by
              by_cases hpm : p = m
              · subst hpm; cases ev_at_m _ ev
              · rw [hpost, hproc]; exact ih.done_of_decided p (by omega) i v ev
            decided_of_done := fun i h => by
              obtain ⟨p, hp, v, ev⟩ := ih.decided_of_done i (by rw [← hproc, ← hpost]; exact h)
              exact ⟨p, Nat.lt_succ_of_lt hp, v, ev⟩
            stopped_iff := fun i => by
              rw [hpost, ht]
              by_cases hij : i = i₀
              · subst hij
                simp only [stopProc, Function.update_self, true_iff]
                exact ⟨m, Nat.lt_succ_self m, ⟨t, he⟩⟩
              · simp only [stopProc, Function.update_of_ne hij]
                rw [ih.stopped_iff i]
                constructor
                · rintro ⟨p, hp, ev⟩; exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
                · rintro ⟨p, hp, ev⟩
                  by_cases hpm : p = m
                  · subst hpm
                    have hact := ev_at_m _ ev
                    cases hact
                    exact False.elim (hij rfl)
                  · exact ⟨p, by omega, ev⟩
            owner_published := fun i hi h1 h2 => by
              rw [hpost, hreg]
              exact ih.owner_published i hi
                (by rw [← hproc, ← hpost]; exact h1)
                (fun v => by rw [← hproc, ← hpost]; exact h2 v) }
      | access i₀ =>
        rcases step_m with hw | hr
        · -- WriteStep
          obtain ⟨_, hi₀, v₀, hpw, hrnone, ht⟩ := hw
          refine
            { reg_owner := fun j v h => by
                rw [hpost, ht] at h
                by_cases hij : j = i₀
                · subst hij; exact hi₀
                · simp only [Function.update_of_ne hij] at h; exact ih.reg_owner j v h
              write_owner := fun i v h => by
                rw [hpost, ht] at h
                by_cases hij : i = i₀
                · subst hij; simp at h
                · simp only [Function.update_of_ne hij] at h; exact ih.write_owner i v h
              reg_none_of_idle_or_write := fun i h => by
                rw [hpost, ht] at h ⊢
                by_cases hij : i = i₀
                · subst hij
                  rcases h with h1 | ⟨v, h1⟩ <;> simp at h1
                · simp only [Function.update_of_ne hij] at h ⊢
                  exact ih.reg_none_of_idle_or_write i h
              reg_provenance := fun j v h => by
                rw [hpost, ht] at h
                by_cases hij : j = i₀
                · subst hij
                  simp at h
                  subst h
                  obtain ⟨p, hp, ev⟩ := ih.write_provenance j _ hpw
                  exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
                · simp only [Function.update_of_ne hij] at h
                  obtain ⟨p, hp, ev⟩ := ih.reg_provenance j v h
                  exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
              write_provenance := fun i v h => by
                rw [hpost, ht] at h
                by_cases hij : i = i₀
                · subst hij; simp at h
                · simp only [Function.update_of_ne hij] at h
                  obtain ⟨p, hp, ev⟩ := ih.write_provenance i v h
                  exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
              active_has_init := fun i h => by
                rw [hpost, ht] at h
                by_cases hij : i = i₀
                · subst hij
                  obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i (by rw [hpw]; simp)
                  exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
                · simp only [Function.update_of_ne hij] at h
                  obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i h
                  exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
              ready_from_reg := fun i v h => by
                rw [hpost, ht] at h ⊢
                by_cases hij : i = i₀
                · subst hij; simp at h
                · simp only [Function.update_of_ne hij] at h
                  obtain ⟨q, hq⟩ := ih.ready_from_reg i v h
                  have hqne : q ≠ i₀ := by
                    intro hqe; subst hqe; rw [hrnone] at hq; cases hq
                  exact ⟨q, by simp only [Function.update_of_ne hqne]; exact hq⟩
              done_of_decided := fun p hp i v ev => by
                by_cases hpm : p = m
                · subst hpm; cases ev_at_m _ ev
                · have hdone := ih.done_of_decided p (by omega) i v ev
                  rw [hpost, ht]
                  by_cases hij : i = i₀
                  · subst hij; rw [hpw] at hdone; cases hdone
                  · simp only [Function.update_of_ne hij]; exact hdone
              decided_of_done := fun i h => by
                rw [hpost, ht] at h
                by_cases hij : i = i₀
                · subst hij; simp at h
                · simp only [Function.update_of_ne hij] at h
                  obtain ⟨p, hp, v, ev⟩ := ih.decided_of_done i h
                  exact ⟨p, Nat.lt_succ_of_lt hp, v, ev⟩
              stopped_iff := fun i => by
                rw [hpost, ht]
                dsimp only
                rw [ih.stopped_iff i]
                constructor
                · rintro ⟨p, hp, ev⟩; exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
                · rintro ⟨p, hp, ev⟩
                  by_cases hpm : p = m
                  · subst hpm; cases ev_at_m _ ev
                  · exact ⟨p, by omega, ev⟩
              owner_published := fun i hi h1 h2 => by
                rw [hpost, ht] at h1 h2 ⊢
                by_cases hij : i = i₀
                · subst hij; simp
                · simp only [Function.update_of_ne hij] at h1 ⊢
                  exact ih.owner_published i hi h1 (fun v => by
                    have hv := h2 v; simp only [Function.update_of_ne hij] at hv; exact hv) }
        · -- ReadStep
          have hreg := readStep_no_heap_mutation hr
          obtain ⟨_, c, hpc, hbody⟩ := hr
          have hstop : t.stopped = (r.stateAt m).stopped := by
            cases hreg' : (r.stateAt m).reg c <;> simp only [hreg'] at hbody <;>
              subst hbody <;> rfl
          have hproc_ne : ∀ j, j ≠ i₀ → t.proc j = (r.stateAt m).proc j := by
            intro j hj
            cases hreg' : (r.stateAt m).reg c <;> simp only [hreg'] at hbody <;>
              subst hbody <;> exact Function.update_of_ne hj ..
          have hproc_i₀ :
              (∃ v, (r.stateAt m).reg c = some v ∧ t.proc i₀ = .ready v) ∨
              ((r.stateAt m).reg c = none ∧ t.proc i₀ = .scan (nextCursor c)) := by
            cases hreg' : (r.stateAt m).reg c with
            | some v =>
              simp only [hreg'] at hbody
              subst hbody
              exact Or.inl ⟨v, rfl, by simp⟩
            | none =>
              simp only [hreg'] at hbody
              subst hbody
              exact Or.inr ⟨rfl, by simp⟩
          refine
            { reg_owner := fun j v h => ih.reg_owner j v (by rw [← hreg, ← hpost]; exact h)
              write_owner := fun i v h => by
                rw [hpost] at h
                by_cases hij : i = i₀
                · subst hij
                  rcases hproc_i₀ with ⟨_, _, hi⟩ | ⟨_, hi⟩ <;> rw [hi] at h <;> cases h
                · rw [hproc_ne i hij] at h; exact ih.write_owner i v h
              reg_none_of_idle_or_write := fun i h => by
                rw [hpost, hreg]
                rw [hpost] at h
                by_cases hij : i = i₀
                · subst hij
                  rcases hproc_i₀ with ⟨_, _, hi⟩ | ⟨_, hi⟩ <;>
                    (rcases h with h1 | ⟨_, h1⟩ <;> rw [hi] at h1 <;> cases h1)
                · rw [hproc_ne i hij] at h
                  exact ih.reg_none_of_idle_or_write i h
              reg_provenance := fun j v h => by
                obtain ⟨p, hp, ev⟩ := ih.reg_provenance j v (by rw [← hreg, ← hpost]; exact h)
                exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
              write_provenance := fun i v h => by
                rw [hpost] at h
                by_cases hij : i = i₀
                · subst hij
                  rcases hproc_i₀ with ⟨_, _, hi⟩ | ⟨_, hi⟩ <;> rw [hi] at h <;> cases h
                · rw [hproc_ne i hij] at h
                  obtain ⟨p, hp, ev⟩ := ih.write_provenance i v h
                  exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
              active_has_init := fun i h => by
                rw [hpost] at h
                by_cases hij : i = i₀
                · subst hij
                  obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i (by rw [hpc]; simp)
                  exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
                · rw [hproc_ne i hij] at h
                  obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i h
                  exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
              ready_from_reg := fun i v h => by
                rw [hpost, hreg]
                rw [hpost] at h
                by_cases hij : i = i₀
                · subst hij
                  rcases hproc_i₀ with ⟨v', hv', hi⟩ | ⟨_, hi⟩
                  · rw [hi] at h; cases h; exact ⟨c, hv'⟩
                  · rw [hi] at h; cases h
                · rw [hproc_ne i hij] at h
                  exact ih.ready_from_reg i v h
              done_of_decided := fun p hp i v ev => by
                by_cases hpm : p = m
                · subst hpm; cases ev_at_m _ ev
                · have hdone := ih.done_of_decided p (by omega) i v ev
                  rw [hpost]
                  by_cases hij : i = i₀
                  · subst hij; rw [hpc] at hdone; cases hdone
                  · rw [hproc_ne i hij]; exact hdone
              decided_of_done := fun i h => by
                rw [hpost] at h
                by_cases hij : i = i₀
                · subst hij
                  rcases hproc_i₀ with ⟨_, _, hi⟩ | ⟨_, hi⟩ <;> rw [hi] at h <;> cases h
                · rw [hproc_ne i hij] at h
                  obtain ⟨p, hp, v, ev⟩ := ih.decided_of_done i h
                  exact ⟨p, Nat.lt_succ_of_lt hp, v, ev⟩
              stopped_iff := fun i => by
                rw [hpost, hstop, ih.stopped_iff i]
                constructor
                · rintro ⟨p, hp, ev⟩; exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
                · rintro ⟨p, hp, ev⟩
                  by_cases hpm : p = m
                  · subst hpm; cases ev_at_m _ ev
                  · exact ⟨p, by omega, ev⟩
              owner_published := fun i hi h1 h2 => by
                rw [hpost, hreg]
                rw [hpost] at h1 h2
                by_cases hij : i = i₀
                · subst hij
                  exact ih.owner_published i hi (by rw [hpc]; simp) (fun v => by rw [hpc]; simp)
                · rw [hproc_ne i hij] at h1
                  exact ih.owner_published i hi h1 (fun v => by
                    have hv := h2 v; rw [hproc_ne i hij] at hv; exact hv) }
      | decide i₀ v₀ =>
        obtain ⟨_, hpr, ht⟩ := step_m
        refine
          { reg_owner := fun j v h => by rw [hpost, ht] at h; exact ih.reg_owner j v h
            write_owner := fun i v h => by
              rw [hpost, ht] at h
              by_cases hij : i = i₀
              · subst hij; simp at h
              · simp only [Function.update_of_ne hij] at h; exact ih.write_owner i v h
            reg_none_of_idle_or_write := fun i h => by
              rw [hpost, ht] at h ⊢
              by_cases hij : i = i₀
              · subst hij
                rcases h with h1 | ⟨_, h1⟩ <;> simp at h1
              · simp only [Function.update_of_ne hij] at h
                exact ih.reg_none_of_idle_or_write i h
            reg_provenance := fun j v h => by
              rw [hpost, ht] at h
              obtain ⟨p, hp, ev⟩ := ih.reg_provenance j v h
              exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
            write_provenance := fun i v h => by
              rw [hpost, ht] at h
              by_cases hij : i = i₀
              · subst hij; simp at h
              · simp only [Function.update_of_ne hij] at h
                obtain ⟨p, hp, ev⟩ := ih.write_provenance i v h
                exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
            active_has_init := fun i h => by
              rw [hpost, ht] at h
              by_cases hij : i = i₀
              · subst hij
                obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i (by rw [hpr]; simp)
                exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
              · simp only [Function.update_of_ne hij] at h
                obtain ⟨p, hp, u, ev⟩ := ih.active_has_init i h
                exact ⟨p, Nat.lt_succ_of_lt hp, u, ev⟩
            ready_from_reg := fun i v h => by
              rw [hpost, ht] at h ⊢
              by_cases hij : i = i₀
              · subst hij; simp at h
              · simp only [Function.update_of_ne hij] at h
                exact ih.ready_from_reg i v h
            done_of_decided := fun p hp i v ev => by
              rw [hpost, ht]
              by_cases hpm : p = m
              · subst hpm
                have hact := ev_at_m _ ev
                cases hact
                simp
              · have hdone := ih.done_of_decided p (by omega) i v ev
                by_cases hij : i = i₀
                · subst hij; simp
                · simp only [Function.update_of_ne hij]; exact hdone
            decided_of_done := fun i h => by
              rw [hpost, ht] at h
              by_cases hij : i = i₀
              · subst hij
                exact ⟨m, Nat.lt_succ_self m, v₀, ⟨t, he⟩⟩
              · simp only [Function.update_of_ne hij] at h
                obtain ⟨p, hp, v, ev⟩ := ih.decided_of_done i h
                exact ⟨p, Nat.lt_succ_of_lt hp, v, ev⟩
            stopped_iff := fun i => by
              rw [hpost, ht]
              dsimp only
              rw [ih.stopped_iff i]
              constructor
              · rintro ⟨p, hp, ev⟩; exact ⟨p, Nat.lt_succ_of_lt hp, ev⟩
              · rintro ⟨p, hp, ev⟩
                by_cases hpm : p = m
                · subst hpm; cases ev_at_m _ ev
                · exact ⟨p, by omega, ev⟩
            owner_published := fun i hi h1 h2 => by
              rw [hpost, ht] at h1 h2 ⊢
              by_cases hij : i = i₀
              · subst hij
                exact ih.owner_published i hi (by rw [hpr]; simp) (fun v => by rw [hpr]; simp)
              · simp only [Function.update_of_ne hij] at h1
                exact ih.owner_published i hi h1 (fun v => by
                  have hv := h2 v; simp only [Function.update_of_ne hij] at hv; exact hv) }

/-! #### Owner index set and fixed finite publication palette -/

/-- Designated register owners (`i.val < k`). -/
def owners (k n : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j.val < k)

theorem mem_owners {k n : Nat} {j : Fin n} : j ∈ owners k n ↔ j.val < k := by
  simp [owners]

theorem card_owners_le (k n : Nat) : (owners k n).card ≤ k := by
  have hsub : (owners k n).image Fin.val ⊆ Finset.range k := by
    intro m hm
    simp only [Finset.mem_image, owners, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨j, hj, rfl⟩ := hm
    exact Finset.mem_range.mpr hj
  calc (owners k n).card
      = ((owners k n).image Fin.val).card :=
        (Finset.card_image_of_injective (owners k n) Fin.val_injective).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

theorem card_owners_eq_of_le {k n : Nat} (hle : k ≤ n) : (owners k n).card = k := by
  have heq : (owners k n).image Fin.val = Finset.range k := by
    ext m
    simp only [Finset.mem_image, owners, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hm; exact ⟨⟨m, Nat.lt_of_lt_of_le hm hle⟩, hm, rfl⟩
  calc (owners k n).card
      = ((owners k n).image Fin.val).card :=
        (Finset.card_image_of_injective (owners k n) Fin.val_injective).symm
    _ = (Finset.range k).card := by rw [heq]
    _ = k := Finset.card_range k

/-- Value `v` is published in register `j` at some point of run `r`. -/
def Published (r : Run n V) (j : Fin n) (v : V) : Prop :=
  ∃ m : Nat, (r.stateAt m).reg j = some v

/-- Because every register is written at most once and never overwritten, each
register `j` publishes at most one value across an entire execution. -/
theorem published_unique {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {j : Fin n} {u v : V} (hu : Published r j u) (hv : Published r j v) : u = v := by
  obtain ⟨m₁, hm₁⟩ := hu
  obtain ⟨m₂, hm₂⟩ := hv
  have h1 := reg_mono run (Nat.le_max_left m₁ m₂) hm₁
  have h2 := reg_mono run (Nat.le_max_right m₁ m₂) hm₂
  rw [h1] at h2
  exact Option.some.inj h2

private theorem card_biUnion_le_card_of_le_one {α β : Type} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (h : ∀ a ∈ s, (f a).card ≤ 1) :
    (s.biUnion f).card ≤ s.card := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro h
    have h1 : (f a).card ≤ 1 := h a (Finset.mem_insert_self a s)
    have h2 : (s.biUnion f).card ≤ s.card :=
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have h3 : (f a ∪ s.biUnion f).card ≤ (f a).card + (s.biUnion f).card :=
      Finset.card_union_le _ _
    have hcard : (insert a s).card = s.card + 1 := by simp [ha]
    rw [Finset.biUnion_insert, hcard]
    omega

section
open Classical

/-- Fixed finite witness set of values on run `r`, indexed by the `≤ k`
designated owners and their unique immutable publications. -/
noncomputable def palette (k : Nat) (r : Run n V) : Finset V :=
  (owners k n).biUnion (fun j =>
    if h : ∃ v, Published r j v then {Classical.choose h} else ∅)

theorem palette_card_le (k : Nat) (r : Run n V) : (palette k r).card ≤ k := by
  have hle : (palette k r).card ≤ (owners k n).card := by
    apply card_biUnion_le_card_of_le_one
    intro j _
    by_cases h : ∃ v, Published r j v
    · rw [dif_pos h]; simp
    · rw [dif_neg h]; simp
  exact hle.trans (card_owners_le k n)

theorem mem_palette_of_published {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {j : Fin n} {v : V} (hj : j.val < k) (hpub : Published r j v) :
    v ∈ palette k r := by
  rw [palette, Finset.mem_biUnion]
  refine ⟨j, mem_owners.mpr hj, ?_⟩
  have hex : ∃ u, Published r j u := ⟨v, hpub⟩
  rw [dif_pos hex, Finset.mem_singleton]
  exact published_unique run hpub (Classical.choose_spec hex)

end

/-! #### Path-level safety theorems -/

theorem path_preceding_init {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {m : Nat} {i : Fin n} {v : V} (hd : Event r m (.decide i v)) :
    ∃ p < m, ∃ u, Event r p (.init i u) := by
  obtain ⟨t, he⟩ := hd
  have hpr : (r.stateAt m).proc i = .ready v := (run.2 m (.decide i v) t he).2.1
  exact (history run m).active_has_init i (by rw [hpr]; simp)

theorem path_unique_decide {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {m₁ m₂ : Nat} {i : Fin n} {u v : V}
    (h1 : Event r m₁ (.decide i u)) (h2 : Event r m₂ (.decide i v)) : m₁ = m₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdone := (history run m₂).done_of_decided m₁ hlt i u h1
    obtain ⟨t, he⟩ := h2
    have hpr : (r.stateAt m₂).proc i = .ready v := (run.2 m₂ (.decide i v) t he).2.1
    rw [hdone] at hpr; cases hpr
  · have hdone := (history run m₁).done_of_decided m₂ hgt i v h2
    obtain ⟨t, he⟩ := h1
    have hpr : (r.stateAt m₁).proc i = .ready u := (run.2 m₁ (.decide i u) t he).2.1
    rw [hdone] at hpr; cases hpr

theorem path_strong_validity {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {m : Nat} {i : Fin n} {v : V} (hd : Event r m (.decide i v)) :
    ∃ p < m, ∃ j : Fin n, Event r p (.init j v) := by
  obtain ⟨t, he⟩ := hd
  have hpr : (r.stateAt m).proc i = .ready v := (run.2 m (.decide i v) t he).2.1
  obtain ⟨j, hj⟩ := (history run m).ready_from_reg i v hpr
  obtain ⟨p, hp, hinit⟩ := (history run m).reg_provenance j v hj
  exact ⟨p, hp, j, hinit⟩

theorem path_palette_bound {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {m : Nat} {i : Fin n} {v : V} (hd : Event r m (.decide i v)) :
    v ∈ palette k r := by
  obtain ⟨t, he⟩ := hd
  have hpr : (r.stateAt m).proc i = .ready v := (run.2 m (.decide i v) t he).2.1
  obtain ⟨j, hj⟩ := (history run m).ready_from_reg i v hpr
  have hown : j.val < k := (history run m).reg_owner j v hj
  exact mem_palette_of_published run hown ⟨m, hj⟩

/-- Owners must publish before performing any read step. -/
theorem owner_published_before_read {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {m : Nat} {i : Fin n} {t : State n V} (hi : i.val < k)
    (hr : ReadStep (r.stateAt m) i t) :
    ((r.stateAt m).reg i).isSome = true := by
  obtain ⟨_, c, hpc, _⟩ := hr
  exact (history run m).owner_published i hi (by rw [hpc]; simp) (fun _ => by rw [hpc]; simp)

/-- Owners must publish before performing any decide step. -/
theorem owner_published_before_decide {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {m : Nat} {i : Fin n} {v : V} (hi : i.val < k)
    (hd : Event r m (.decide i v)) :
    ((r.stateAt m).reg i).isSome = true := by
  obtain ⟨t, he⟩ := hd
  have hpr : (r.stateAt m).proc i = .ready v := (run.2 m (.decide i v) t he).2.1
  exact (history run m).owner_published i hi (by rw [hpr]; simp) (fun _ => by rw [hpr]; simp)

/-! ### 6. Cyclic distance, shrinking finite rank, and weak-fairness liveness -/

/-- Cyclic scan distance from cursor `c` to target register `j` in `Fin n`. -/
def cyclicDist {n : Nat} (c j : Fin n) : Nat :=
  (j.val + n - c.val) % n

theorem cyclicDist_lt {n : Nat} (c j : Fin n) : cyclicDist c j < n :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)

theorem cyclicDist_nextCursor_lt {n : Nat} {c j : Fin n} (hne : c ≠ j) :
    cyclicDist (nextCursor c) j < cyclicDist c j := by
  have hne' : c.val ≠ j.val := fun h => hne (Fin.ext h)
  have hc : c.val < n := c.isLt
  have hj : j.val < n := j.isLt
  unfold cyclicDist nextCursor
  dsimp only
  by_cases hlt : c.val < j.val
  · have h1 : (j.val + n - c.val) % n = j.val - c.val := by
      have heq : j.val + n - c.val = (j.val - c.val) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (c.val + 1) % n = c.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    by_cases hstep : c.val + 1 = j.val
    · have h3 : j.val + n - (c.val + 1) = n := by omega
      rw [h3, Nat.mod_self]
      omega
    · have h3 : (j.val + n - (c.val + 1)) % n = j.val - (c.val + 1) := by
        have heq : j.val + n - (c.val + 1) = (j.val - (c.val + 1)) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h3]
      omega
  · have hjl : j.val < c.val := by omega
    have h1 : (j.val + n - c.val) % n = j.val + n - c.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    by_cases hwrap : c.val + 1 < n
    · have h2 : (c.val + 1) % n = c.val + 1 := Nat.mod_eq_of_lt hwrap
      rw [h2, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hcn : c.val + 1 = n := by omega
      rw [hcn, Nat.mod_self]
      have h3 : (j.val + n - 0) % n = j.val := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [h3]
      omega

/-- Shrinking finite rank for a process once register `j` is published:
- `.done`    ↦ `0`
- `.ready _` ↦ `1`
- `.scan c`  ↦ `2 + cyclicDist c j` (in `[2, n + 1]`)
- `.write _` ↦ `n + 2`
- `.idle`    ↦ `n + 3`. -/
def rank (j : Fin n) : Phase n V → Nat
  | .done    => 0
  | .ready _ => 1
  | .scan c  => 2 + cyclicDist c j
  | .write _ => n + 2
  | .idle    => n + 3

theorem rank_eq_zero_iff {j : Fin n} {p : Phase n V} : rank j p = 0 ↔ p = .done := by
  cases p <;> simp [rank]

theorem rank_lt_idle_iff {j : Fin n} {p : Phase n V} : rank j p < n + 3 ↔ p ≠ .idle := by
  cases p with
  | done => simp [rank]
  | ready _ => simp [rank]
  | scan c =>
    have hlt := cyclicDist_lt c j
    simp [rank]
    omega
  | write _ => simp [rank]
  | idle => simp [rank]

theorem step_rank_lt {k : Nat} {s t : State n V} {a : Action n V} {i j : Fin n} {v_j : V}
    (hst : Step k s a t) (hreg : s.reg j = some v_j)
    (hown : StoppingRMWAgreement.owner a = some i) :
    rank j (t.proc i) < rank j (s.proc i) := by
  cases a with
  | init _ _ | stop _ => cases hown
  | access p =>
    have hip : p = i := Option.some.inj hown
    subst hip
    rcases hst with hw | hr
    · obtain ⟨_, _, v, hpw, _, rfl⟩ := hw
      have hlt := cyclicDist_lt p j
      simp [rank, hpw]
      omega
    · obtain ⟨_, c, hpc, hbody⟩ := hr
      cases hrc : s.reg c with
      | some w =>
        simp only [hrc] at hbody
        subst hbody
        simp [rank, hpc]
        omega
      | none =>
        have hne : c ≠ j := by
          intro hce; subst hce; rw [hreg] at hrc; cases hrc
        simp only [hrc] at hbody
        subst hbody
        have hlt := cyclicDist_nextCursor_lt hne
        simp [rank, hpc]
        omega
  | decide p v =>
    have hip : p = i := Option.some.inj hown
    subst hip
    obtain ⟨_, hpr, rfl⟩ := hst
    simp [rank, hpr]

theorem step_rank_le {k : Nat} {s t : State n V} {a : Action n V} {i j : Fin n} {v_j : V}
    (hst : Step k s a t) (hreg : s.reg j = some v_j) :
    rank j (t.proc i) ≤ rank j (s.proc i) := by
  by_cases hown : StoppingRMWAgreement.owner a = some i
  · exact Nat.le_of_lt (step_rank_lt hst hreg hown)
  · cases a with
    | init p v =>
      subst hst
      by_cases hip : i = p
      · subst hip
        unfold receive
        by_cases hs : s.stopped i = false
        · rw [if_pos hs]
          cases hp : s.proc i with
          | idle =>
            by_cases ho : i.val < k
            · simp [ho, rank]
            · have hlt := cyclicDist_lt i j
              simp [ho, rank]
              omega
          | write _ | scan _ | ready _ | done => simp [hp]
        · rw [if_neg hs]
      · rw [receive_proc_of_ne k s v hip]
    | stop p =>
      subst hst; exact le_rfl
    | access p =>
      have hip : i ≠ p := fun h => hown (by subst h; rfl)
      rw [(step_process_locality hst hip).1]
    | decide p v =>
      have hip : i ≠ p := fun h => hown (by subst h; rfl)
      rw [(step_process_locality hst hip).1]

theorem rank_mono {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {i j : Fin n} {v_j : V} {m₀ m₁ m₂ : Nat}
    (hpub : (r.stateAt m₀).reg j = some v_j) (h01 : m₀ ≤ m₁) (h12 : m₁ ≤ m₂) :
    rank j ((r.stateAt m₂).proc i) ≤ rank j ((r.stateAt m₁).proc i) := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    cases he : r.events.get? m with
    | none =>
      rw [stateAt_succ_none r he]; exact ih
    | some e =>
      rcases e with ⟨a, t⟩
      rw [stateAt_succ_some r he]
      have hreg_m : (r.stateAt m).reg j = some v_j :=
        reg_mono run (h01.trans hm) hpub
      exact (step_rank_le (run.2 m a t he) hreg_m).trans ih

theorem not_stopped_at {k : Nat} {r : Run n V} (run : r.IsExecution (system k))
    {i : Fin n} (alive : ¬ PathStopped r i) (m : Nat) :
    (r.stateAt m).stopped i = false := by
  cases h : (r.stateAt m).stopped i with
  | false => rfl
  | true =>
    obtain ⟨p, _, ev⟩ := ((history run m).stopped_iff i).mp h
    exact False.elim (alive ⟨p, ev⟩)

/-- Any surviving process that is neither `.idle` nor `.done` has its task enabled. -/
theorem enabled_of_active_not_done {k : Nat} {r : Run n V}
    (run : r.IsExecution (system k)) {m : Nat} {i : Fin n}
    (hlive : (r.stateAt m).stopped i = false)
    (hni : (r.stateAt m).proc i ≠ .idle)
    (hnd : (r.stateAt m).proc i ≠ .done) :
    (tasks k).Enabled i (r.stateAt m) := by
  have hhist := history run m
  cases hp : (r.stateAt m).proc i with
  | idle => exact False.elim (hni hp)
  | done => exact False.elim (hnd hp)
  | write v =>
    have hi : i.val < k := hhist.write_owner i v hp
    have hnone : (r.stateAt m).reg i = none :=
      hhist.reg_none_of_idle_or_write i (Or.inr ⟨v, hp⟩)
    refine ⟨.access i,
      { r.stateAt m with
        proc := Function.update (r.stateAt m).proc i (.scan i)
        reg := Function.update (r.stateAt m).reg i (some v) },
      rfl, Or.inl ⟨hlive, hi, v, hp, hnone, rfl⟩⟩
  | scan c =>
    cases hreg : (r.stateAt m).reg c with
    | some v =>
      refine ⟨.access i,
        { r.stateAt m with proc := Function.update (r.stateAt m).proc i (.ready v) },
        rfl, Or.inr ⟨hlive, c, hp, by simp [hreg]⟩⟩
    | none =>
      refine ⟨.access i,
        { r.stateAt m with proc := Function.update (r.stateAt m).proc i (.scan (nextCursor c)) },
        rfl, Or.inr ⟨hlive, c, hp, by simp [hreg]⟩⟩
  | ready v =>
    refine ⟨.decide i v,
      { r.stateAt m with proc := Function.update (r.stateAt m).proc i .done },
      rfl, ⟨hlive, hp, rfl⟩⟩

/-- On a fair execution, any surviving designated owner that receives an input
eventually publishes a value to its own register. -/
theorem surviving_owner_publishes {k : Nat} {r : Run n V}
    (fair : r.IsFairExecution (tasks k)) {j : Fin n} {m₀ : Nat} {v : V}
    (hj : j.val < k) (alive : ¬ PathStopped r j)
    (hinit : Event r m₀ (.init j v)) :
    ∃ m ≥ m₀ + 1, ∃ u : V, (r.stateAt m).reg j = some u := by
  obtain ⟨t₀, he₀⟩ := hinit
  have hlive₀ : (r.stateAt m₀).stopped j = false := not_stopped_at fair.1 alive m₀
  have hpost₀ : r.stateAt (m₀ + 1) = receive k (r.stateAt m₀) j v :=
    (stateAt_succ_some r he₀).trans (fair.1.2 m₀ (.init j v) t₀ he₀)
  have hcase :
      (∃ u, (r.stateAt (m₀ + 1)).reg j = some u) ∨
      (∃ u, (r.stateAt (m₀ + 1)).proc j = .write u) := by
    cases hp : (r.stateAt m₀).proc j with
    | idle =>
      refine Or.inr ⟨v, ?_⟩
      rw [hpost₀]
      simp [receive, hlive₀, hp, hj]
    | write u =>
      refine Or.inr ⟨u, ?_⟩
      rw [hpost₀]
      simp [receive, hlive₀, hp]
    | scan c =>
      have hsome := (history fair.1 m₀).owner_published j hj
        (by rw [hp]; simp) (fun _ => by rw [hp]; simp)
      cases hr : (r.stateAt m₀).reg j with
      | none => simp [hr] at hsome
      | some u => exact Or.inl ⟨u, reg_mono fair.1 (Nat.le_succ m₀) hr⟩
    | ready w =>
      have hsome := (history fair.1 m₀).owner_published j hj
        (by rw [hp]; simp) (fun _ => by rw [hp]; simp)
      cases hr : (r.stateAt m₀).reg j with
      | none => simp [hr] at hsome
      | some u => exact Or.inl ⟨u, reg_mono fair.1 (Nat.le_succ m₀) hr⟩
    | done =>
      have hsome := (history fair.1 m₀).owner_published j hj
        (by rw [hp]; simp) (fun _ => by rw [hp]; simp)
      cases hr : (r.stateAt m₀).reg j with
      | none => simp [hr] at hsome
      | some u => exact Or.inl ⟨u, reg_mono fair.1 (Nat.le_succ m₀) hr⟩
  rcases hcase with ⟨u, hu⟩ | ⟨u, hwrite⟩
  · exact ⟨m₀ + 1, le_rfl, u, hu⟩
  · by_contra hno
    have hnone : ∀ m ≥ m₀ + 1, (r.stateAt m).reg j = none := by
      intro m hm
      cases hreg : (r.stateAt m).reg j with
      | none => rfl
      | some w => exact False.elim (hno ⟨m, hm, w, hreg⟩)
    -- As long as `reg j` stays `none`, `proc j` stays `.write u`.
    have hstuck : ∀ m ≥ m₀ + 1, (r.stateAt m).proc j = .write u := by
      intro m hm
      induction hm with
      | refl => exact hwrite
      | @step m' hm' ih =>
        cases he : r.events.get? m' with
        | none => rw [stateAt_succ_none r he]; exact ih
        | some e =>
          rcases e with ⟨a, t⟩
          rw [stateAt_succ_some r he]
          have hst := fair.1.2 m' a t he
          by_cases hport : j = actionPort a
          · cases a with
            | init p w =>
              subst hst
              dsimp only [actionPort] at hport; subst hport
              unfold receive
              by_cases hs : (r.stateAt m').stopped j = false
              · rw [if_pos hs, ih]
                exact ih
              · rw [if_neg hs]; exact ih
            | stop p => subst hst; exact ih
            | access p =>
              dsimp only [actionPort] at hport; subst hport
              rcases hst with hw | hr
              · obtain ⟨_, _, w, hpw, _, rfl⟩ := hw
                have hnone' := hnone (m' + 1) (Nat.le_succ_of_le hm')
                rw [stateAt_succ_some r he] at hnone'
                simp at hnone'
              · obtain ⟨_, _, hpc, _⟩ := hr
                rw [ih] at hpc; cases hpc
            | decide p w =>
              dsimp only [actionPort] at hport; subst hport
              change DecideStep (r.stateAt m') j w t at hst
              have hphase := ih.symm.trans hst.2.1
              cases hphase
          · rw [(step_process_locality hst hport).1]; exact ih
    -- Apply weak fairness to task `j`: task `j` is continuously enabled and
    -- cannot execute without publishing to `reg j`.
    rcases fair.2 j with acts | disabled
    · obtain ⟨m, hm, a, t, he, hmem⟩ := acts (m₀ + 1)
      have hst := fair.1.2 m a t he
      have hpm := hstuck m hm
      cases a with
      | init _ _ | stop _ => cases hmem
      | decide p w =>
        have hjp : p = j := Option.some.inj hmem
        subst hjp
        change DecideStep (r.stateAt m) p w t at hst
        have hphase := hpm.symm.trans hst.2.1
        cases hphase
      | access p =>
        have hjp : p = j := Option.some.inj hmem
        subst hjp
        rcases hst with hw | hr
        · obtain ⟨_, _, w, _, _, rfl⟩ := hw
          have hnone' := hnone (m + 1) (Nat.le_succ_of_le hm)
          rw [stateAt_succ_some r he] at hnone'
          simp at hnone'
        · obtain ⟨_, _, hpc, _⟩ := hr
          rw [hpm] at hpc; cases hpc
    · obtain ⟨m, hm, hoff⟩ := disabled (m₀ + 1)
      have hpm := hstuck m hm
      exact hoff (enabled_of_active_not_done fair.1 (not_stopped_at fair.1 alive m)
        (by rw [hpm]; simp) (by rw [hpm]; simp))

/-- Cardinality argument: with `0 < k`, at most `k - 1` distinct stopped ports,
and at least one surviving port `i`, there exists a surviving designated owner
`j` (`j.val < k`). -/
theorem exists_surviving_owner {k : Nat} (hk : 0 < k) {r : Run n V} {i : Fin n}
    (alive : ¬ PathStopped r i) (hf : (pathStoppedPorts r).card ≤ k - 1) :
    ∃ j : Fin n, j.val < k ∧ ¬ PathStopped r j := by
  by_cases hkn : k ≤ n
  · by_contra hall
    have hsub : owners k n ⊆ pathStoppedPorts r := by
      intro j hj
      rw [mem_pathStoppedPorts]
      by_contra hlive
      exact hall ⟨j, mem_owners.mp hj, hlive⟩
    have hcard : k ≤ k - 1 := by
      calc k = (owners k n).card := (card_owners_eq_of_le hkn).symm
        _ ≤ (pathStoppedPorts r).card := Finset.card_le_card hsub
        _ ≤ k - 1 := hf
    omega
  · exact ⟨i, Nat.lt_trans i.isLt (Nat.lt_of_not_ge hkn), alive⟩

/-- Rank-descent helper: once register `j` is permanently published, any
surviving active port `i` reaches `.done` in finitely many steps under weak
process-task fairness. -/
private theorem fair_reaches_done_aux {k : Nat} {r : Run n V}
    (fair : r.IsFairExecution (tasks k)) {i j : Fin n} {v_j : V} {m₀ : Nat}
    (alive : ¬ PathStopped r i) (hpub : (r.stateAt m₀).reg j = some v_j) :
    ∀ (R m : Nat), m₀ ≤ m →
      rank j ((r.stateAt m).proc i) = R →
      (r.stateAt m).proc i ≠ .idle →
      ∃ m' ≥ m, (r.stateAt m').proc i = .done
  | R, m, hm₀, hrank, hni => by
    by_cases hdone : (r.stateAt m).proc i = .done
    · exact ⟨m, le_rfl, hdone⟩
    · rcases fair.2 i with acts | disabled
      · obtain ⟨q, hmq, a, t, he, hmem⟩ := acts m
        have hreg_q : (r.stateAt q).reg j = some v_j :=
          reg_mono fair.1 (hm₀.trans hmq) hpub
        have hle_q : rank j ((r.stateAt q).proc i) ≤ R := by
          rw [← hrank]
          exact rank_mono fair.1 hpub hm₀ hmq
        have hlt_succ : rank j ((r.stateAt (q + 1)).proc i) < R := by
          rw [stateAt_succ_some r he]
          exact Nat.lt_of_lt_of_le (step_rank_lt (fair.1.2 q a t he) hreg_q hmem) hle_q
        have hni_succ : (r.stateAt (q + 1)).proc i ≠ .idle :=
          proc_ne_idle_mono fair.1 (Nat.le_succ_of_le hmq) hni
        obtain ⟨m', hm'q, hm'done⟩ :=
          fair_reaches_done_aux fair alive hpub
            (rank j ((r.stateAt (q + 1)).proc i)) (q + 1)
            (Nat.le_succ_of_le (hm₀.trans hmq)) rfl hni_succ
        exact ⟨m', (Nat.le_succ_of_le hmq).trans hm'q, hm'done⟩
      · obtain ⟨q, hmq, hoff⟩ := disabled m
        by_cases hqdone : (r.stateAt q).proc i = .done
        · exact ⟨q, hmq, hqdone⟩
        · have hqni : (r.stateAt q).proc i ≠ .idle :=
            proc_ne_idle_mono fair.1 hmq hni
          exact False.elim (hoff (enabled_of_active_not_done fair.1
            (not_stopped_at fair.1 alive q) hqni hqdone))
  termination_by R => R

theorem fair_reaches_done_of_published {k : Nat} {r : Run n V}
    (fair : r.IsFairExecution (tasks k)) {i j : Fin n} {v_j : V} {m₀ : Nat}
    (alive : ¬ PathStopped r i)
    (hpub : (r.stateAt m₀).reg j = some v_j)
    (hact : (r.stateAt m₀).proc i ≠ .idle) :
    ∃ m' ≥ m₀, (r.stateAt m').proc i = .done :=
  fair_reaches_done_aux fair alive hpub (rank j ((r.stateAt m₀).proc i)) m₀ le_rfl rfl hact

/-- Path-level `(k - 1)`-failure termination under weak process-task fairness. -/
theorem path_fFailureTermination {k : Nat} (hk : 0 < k) {r : Run n V}
    (fair : r.IsFairExecution (tasks k))
    (hall : ∀ p : Fin n, ∃ m v, Event r m (.init p v))
    (hf : (pathStoppedPorts r).card ≤ k - 1)
    {i : Fin n} (alive : ¬ PathStopped r i) :
    ∃ m v, Event r m (.decide i v) := by
  obtain ⟨j, hjown, hjlive⟩ := exists_surviving_owner hk alive hf
  obtain ⟨m_j, v_j, hinit_j⟩ := hall j
  obtain ⟨m_pub, _, u_j, hpub⟩ := surviving_owner_publishes fair hjown hjlive hinit_j
  obtain ⟨m_i, v_i, ⟨t_i, he_i⟩⟩ := hall i
  have hlive_i : (r.stateAt m_i).stopped i = false := not_stopped_at fair.1 alive m_i
  have hact_i : (r.stateAt (m_i + 1)).proc i ≠ .idle := by
    have hpost : r.stateAt (m_i + 1) = receive k (r.stateAt m_i) i v_i :=
      (stateAt_succ_some r he_i).trans (fair.1.2 m_i (.init i v_i) t_i he_i)
    rw [hpost]
    unfold receive
    rw [if_pos hlive_i]
    cases hp : (r.stateAt m_i).proc i with
    | idle => by_cases ho : i.val < k <;> simp [ho]
    | write _ | scan _ | ready _ | done => simp [hp]
  let m₀ := max m_pub (m_i + 1)
  have hpub₀ : (r.stateAt m₀).reg j = some u_j :=
    reg_mono fair.1 (Nat.le_max_left m_pub (m_i + 1)) hpub
  have hact₀ : (r.stateAt m₀).proc i ≠ .idle :=
    proc_ne_idle_mono fair.1 (Nat.le_max_right m_pub (m_i + 1)) hact_i
  obtain ⟨m', _, hdone⟩ := fair_reaches_done_of_published fair alive hpub₀ hact₀
  obtain ⟨p, _, d, hdec⟩ := (history fair.1 m').decided_of_done i hdone
  exact ⟨p, d, hdec⟩

/-! ### 7. Trace lifting and Theorem 12.12 (Lynch §12.5, p. 390) -/

private def visibleLetter (k : Nat) (e : Action n V × State n V) : Option (Action n V) :=
  Option.guard (external (system (n := n) (V := V) k)) e.1

private def visibleCount (k : Nat) (r : Run n V) : Nat → Nat :=
  r.events.count (visibleLetter k)

private theorem observable_iff {k : Nat} {r : Run n V} {a : Action n V}
    (visible : external (system (n := n) (V := V) k) a = true) (m : Nat) :
    (r.observable (system k)).get? m = some a ↔
      ∃ j, visibleCount k r j = m ∧ Event r j a := by
  have word : r.observable (system k) = r.events.filterMap (visibleLetter k) :=
    observable_eq_filterMap r (system k)
  rw [word, Word.filterMap_get?_iff]
  constructor
  · rintro ⟨j, hcnt, hit⟩
    obtain ⟨⟨b, t⟩, he, keep⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl, _⟩ := Option.guard_eq_some_iff.mp keep
    exact ⟨j, hcnt, t, he⟩
  · rintro ⟨j, hcnt, t, he⟩
    exact ⟨j, hcnt, by simp [he, visibleLetter, Option.guard, visible]⟩

private theorem visible_order {k : Nat} {r : Run n V} {a : Action n V}
    (visible : external (system (n := n) (V := V) k) a = true) {j m : Nat}
    (hit : Event r j a) (lt : j < m) :
    visibleCount k r j < visibleCount k r m := by
  obtain ⟨t, he⟩ := hit
  have le : visibleCount k r (j + 1) ≤ visibleCount k r m := Word.rank_mono _ lt
  change visibleCount k r j + 1 ≤ visibleCount k r m
  simpa [visibleCount, Word.count_succ, he, visibleLetter, Option.guard, visible] using le

private theorem observable_before {k : Nat} {r : Run n V} {a : Action n V}
    (visible : external (system (n := n) (V := V) k) a = true) {m : Nat}
    (h : Before r m a) :
    ∃ p < visibleCount k r m, (r.observable (system k)).get? p = some a := by
  obtain ⟨j, lt, ev⟩ := h
  exact ⟨_, visible_order visible ev lt, (observable_iff visible _).mpr ⟨j, rfl, ev⟩⟩

/-- Port well-formedness holds on every trace of the SWMR algorithm. -/
theorem trace_port_well_formed {k : Nat} {w : Word (Action n V)}
    (tr : IsTrace (system (n := n) (V := V) k) w) :
    PortWellFormed w := by
  obtain ⟨r, run, rfl⟩ := tr
  refine ⟨?_, ?_⟩
  · intro m i v hit
    obtain ⟨j, rfl, ev⟩ := (observable_iff rfl m).mp hit
    obtain ⟨p, hlt, u, hinit⟩ := path_preceding_init run ev
    obtain ⟨q, hq, hobs⟩ := observable_before rfl ⟨p, hlt, hinit⟩
    exact ⟨q, hq, u, hobs⟩
  · intro m₁ m₂ i u v h1 h2
    obtain ⟨j₁, rfl, e1⟩ := (observable_iff rfl m₁).mp h1
    obtain ⟨j₂, rfl, e2⟩ := (observable_iff rfl m₂).mp h2
    exact congrArg (visibleCount k r) (path_unique_decide run e1 e2)

/-- Strong validity holds on every trace of the SWMR algorithm (even unfair
and with partial inputs): every decision is an earlier received input. -/
theorem trace_strong_validity {k : Nat} {w : Word (Action n V)}
    (tr : IsTrace (system (n := n) (V := V) k) w) :
    TraceStrongValidity w := by
  obtain ⟨r, run, rfl⟩ := tr
  intro m i v hit
  obtain ⟨j, rfl, ev⟩ := (observable_iff rfl m).mp hit
  obtain ⟨p, hlt, q, hinit⟩ := path_strong_validity run ev
  obtain ⟨l, hl, hobs⟩ := observable_before rfl ⟨p, hlt, hinit⟩
  exact ⟨l, hl, q, hobs⟩

/-- At most `k` distinct values are decided on every trace of the SWMR algorithm,
witnessed by the fixed finite set `palette k r`. -/
theorem trace_atMostKDecisions {k : Nat} {w : Word (Action n V)}
    (tr : IsTrace (system (n := n) (V := V) k) w) :
    TraceAtMostKDecisions k w := by
  obtain ⟨r, run, rfl⟩ := tr
  refine ⟨palette k r, palette_card_le k r, ?_⟩
  intro m i v hit
  obtain ⟨j, _, ev⟩ := (observable_iff rfl m).mp hit
  exact path_palette_bound run ev

/-- General §12.5 decision-mapping validity for `kAgreementMapping` holds on
every trace of the SWMR algorithm via explicit trace completion. -/
theorem trace_decision_validity {k : Nat} (hk : 0 < k) {w : Word (Action n V)}
    (tr : IsTrace (system (n := n) (V := V) k) w) :
    TraceDecisionValidity (kAgreementMapping k hk n V) w :=
  traceDecisionValidity_kAgreement_of_properties hk
    (trace_port_well_formed tr).unique_decide
    (trace_strong_validity tr)
    (trace_atMostKDecisions tr)

/-- `(k - 1)`-failure termination holds on every fair trace of the SWMR
algorithm under weak one-task-per-process fairness. -/
theorem trace_fFailureTermination {k : Nat} (hk : 0 < k) {w : Word (Action n V)}
    (tr : IsFairTrace (tasks (n := n) (V := V) k) w) :
    FFailureTermination (k - 1) w := by
  obtain ⟨r, fair, rfl⟩ := tr
  intro hall hstop i hlive
  have hall_path : ∀ p : Fin n, ∃ m v, Event r m (.init p v) := by
    intro p
    obtain ⟨m, v, hm⟩ := hall p
    obtain ⟨j, _, ev⟩ := (observable_iff rfl m).mp hm
    exact ⟨j, v, ev⟩
  have hstop_iff : ∀ p : Fin n, PathStopped r p ↔ Stopped (r.observable (system k)) p := by
    intro p
    constructor
    · rintro ⟨j, ev⟩
      exact ⟨visibleCount k r j, (observable_iff rfl _).mpr ⟨j, rfl, ev⟩⟩
    · rintro ⟨m, hm⟩
      obtain ⟨j, _, ev⟩ := (observable_iff rfl m).mp hm
      exact ⟨j, ev⟩
  have hports_eq : pathStoppedPorts r = stoppedPorts (r.observable (system k)) := by
    ext p
    rw [mem_pathStoppedPorts, mem_stoppedPorts]
    exact hstop_iff p
  have hf_path : (pathStoppedPorts r).card ≤ k - 1 := by
    rw [hports_eq]; exact hstop
  have hlive_path : ¬ PathStopped r i := fun h => hlive ((hstop_iff i).mp h)
  obtain ⟨j, d, hdec⟩ := path_fFailureTermination hk fair hall_path hf_path hlive_path
  exact ⟨visibleCount k r j, d, (observable_iff rfl _).mpr ⟨j, rfl, hdec⟩⟩

/-- Lynch, Theorem 12.12 (printed p. 390): for `0 < k` and arbitrary finite `n`
and value type `V`, the SWMR read/write register algorithm solves `k`-agreement
with `k - 1` stopping failures under weak process-task fairness.
- On every trace with one-shot user inputs (and in fact even without
  `UserWellFormed` or full inputs), port well-formedness, strong validity,
  at-most-`k` distinct decisions, and `kAgreementMapping` trace validity hold.
- On every fair trace under the one-task-per-process partition `tasks k`,
  `(k - 1)`-failure termination holds. -/
theorem theorem_12_12 {k : Nat} (hk : 0 < k) :
    (∀ w : Word (Action n V), IsTrace (system (n := n) (V := V) k) w →
      UserWellFormed w →
        UserWellFormed w ∧
        PortWellFormed w ∧
        TraceStrongValidity w ∧
        TraceAtMostKDecisions k w ∧
        TraceDecisionValidity (kAgreementMapping k hk n V) w) ∧
    (∀ w : Word (Action n V), IsFairTrace (tasks (n := n) (V := V) k) w →
      FFailureTermination (k - 1) w) :=
  ⟨fun _ tr users =>
    ⟨users,
     trace_port_well_formed tr,
     trace_strong_validity tr,
     trace_atMostKDecisions tr,
     trace_decision_validity hk tr⟩,
   fun _ tr => trace_fFailureTermination hk tr⟩

/-! ### 8. Concrete regression witness: two distinct decisions and a stopped owner -/

section Regression

private def exS0 : State 3 Nat := start
private def exS1 : State 3 Nat := receive 2 exS0 0 10
private def exS2 : State 3 Nat :=
  { exS1 with
    proc := Function.update exS1.proc 0 (.scan 0)
    reg := Function.update exS1.reg 0 (some 10) }
private def exS3 : State 3 Nat :=
  { exS2 with proc := Function.update exS2.proc 0 (.ready 10) }
private def exS4 : State 3 Nat :=
  { exS3 with proc := Function.update exS3.proc 0 .done }
private def exS5 : State 3 Nat := stopProc exS4 0
private def exS6 : State 3 Nat := receive 2 exS5 1 20
private def exS7 : State 3 Nat :=
  { exS6 with
    proc := Function.update exS6.proc 1 (.scan 1)
    reg := Function.update exS6.reg 1 (some 20) }
private def exS8 : State 3 Nat :=
  { exS7 with proc := Function.update exS7.proc 1 (.ready 20) }
private def exS9 : State 3 Nat :=
  { exS8 with proc := Function.update exS8.proc 1 .done }
private def exS10 : State 3 Nat := receive 2 exS9 2 30
private def exS11 : State 3 Nat :=
  { exS10 with proc := Function.update exS10.proc 2 (.scan (nextCursor (2 : Fin 3))) }
private def exS12 : State 3 Nat :=
  { exS11 with proc := Function.update exS11.proc 2 (.ready 10) }
private def exS13 : State 3 Nat :=
  { exS12 with proc := Function.update exS12.proc 2 .done }

private def exEvents : List (Action 3 Nat × State 3 Nat) :=
  [ (.init 0 10, exS1),
    (.access 0, exS2),
    (.access 0, exS3),
    (.decide 0 10, exS4),
    (.stop 0, exS5),
    (.init 1 20, exS6),
    (.access 1, exS7),
    (.access 1, exS8),
    (.decide 1 20, exS9),
    (.init 2 30, exS10),
    (.access 2, exS11),
    (.access 2, exS12),
    (.decide 2 10, exS13) ]

private def exPath : Run 3 Nat := Path.ofList exS0 exEvents

private def exObs : List (Action 3 Nat) :=
  [ .init 0 10,
    .decide 0 10,
    .stop 0,
    .init 1 20,
    .decide 1 20,
    .init 2 30,
    .decide 2 10 ]

private theorem exPath_execution : exPath.IsExecution (system (n := 3) (V := Nat) 2) := by
  refine ⟨rfl, ?_⟩
  intro j a t he
  match j with
  | 0 => cases he; exact rfl
  | 1 => cases he; exact Or.inl ⟨rfl, by decide, 10, rfl, rfl, rfl⟩
  | 2 => cases he; exact Or.inr ⟨rfl, 0, rfl, rfl⟩
  | 3 => cases he; exact ⟨rfl, rfl, rfl⟩
  | 4 => cases he; exact rfl
  | 5 => cases he; exact rfl
  | 6 => cases he; exact Or.inl ⟨rfl, by decide, 20, rfl, rfl, rfl⟩
  | 7 => cases he; exact Or.inr ⟨rfl, 1, rfl, rfl⟩
  | 8 => cases he; exact ⟨rfl, rfl, rfl⟩
  | 9 => cases he; exact rfl
  | 10 => cases he; exact Or.inr ⟨rfl, 2, rfl, rfl⟩
  | 11 => cases he; exact Or.inr ⟨rfl, nextCursor (2 : Fin 3), rfl, rfl⟩
  | 12 => cases he; exact ⟨rfl, rfl, rfl⟩
  | _ + 13 => cases he

/-- Concrete regression witness for `n = 3`, `k = 2`, `V = Nat`:
an executable trace of `system 2` with all inputs, user well-formedness,
a stopped owner (`0`), two distinct decisions (`10 ≠ 20`), and non-owner `2`
reading stopped owner `0`'s register after `stop(0)` and deciding `10`. -/
theorem regression_two_decisions_and_stopped_owner :
    ∃ w : Word (Action 3 Nat),
      IsTrace (system (n := 3) (V := Nat) 2) w ∧
      UserWellFormed w ∧
      AllInit w ∧
      Stopped w 0 ∧
      (0 : Fin 3).val < 2 ∧
      (∃ m₁ m₂, w.get? m₁ = some (.decide 0 10) ∧
                w.get? m₂ = some (.decide 1 20) ∧ (10 : Nat) ≠ 20) ∧
      (∃ mStop mDec, mStop < mDec ∧
                w.get? mStop = some (.stop 0) ∧
                w.get? mDec = some (.decide 2 10)) := by
  let w := exPath.observable (system (n := 3) (V := Nat) 2)
  have hw : ∀ m, w.get? m = exObs[m]? := by
    intro m
    dsimp only [w]
    rw [observable_eq_filterMap, exPath, Path.ofList, filterMap_ofList_get?]
    rfl
  refine ⟨w, ⟨exPath, exPath_execution, rfl⟩, ?_, ?_,
    ⟨2, by rw [hw]; rfl⟩, by decide,
    ⟨1, 4, by rw [hw]; rfl, by rw [hw]; rfl, by decide⟩,
    ⟨2, 6, by decide, by rw [hw]; rfl, by rw [hw]; rfl⟩⟩
  · -- UserWellFormed w
    intro p q i u v hp hq
    rw [hw] at hp hq
    match p with
    | 0 =>
      cases hp
      match q with
      | 0 => rfl
      | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => cases hq
    | 3 =>
      cases hp
      match q with
      | 3 => rfl
      | 0 | 1 | 2 | 4 | 5 | 6 | _ + 7 => cases hq
    | 5 =>
      cases hp
      match q with
      | 5 => rfl
      | 0 | 1 | 2 | 3 | 4 | 6 | _ + 7 => cases hq
    | 1 | 2 | 4 | 6 | _ + 7 => cases hp
  · -- AllInit w
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact ⟨0, 10, by rw [hw]; rfl⟩
    | 1, _ => exact ⟨3, 20, by rw [hw]; rfl⟩
    | 2, _ => exact ⟨5, 30, by rw [hw]; rfl⟩

end Regression

end DistributedAlgorithms.SharedMemory.SetAgreement

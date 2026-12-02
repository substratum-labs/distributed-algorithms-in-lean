import DistributedAlgorithms.StoppingConsensus

/-! # Worst-case rounds for stopping agreement (§6.7)

Boundary zero contains the initial local states. A stop at transition `t` can
affect sends on that transition, and freezes the sender at boundary `t`.
-/

namespace DistributedAlgorithms.StoppingRounds

open StoppingConsensus (Schedule PartialSends live emitted)

universe u v
variable {n : Nat} {S : Type u} {M : Type v}

/-- The private input is available at initialization. Subsequent calls use local storage. -/
structure Program (n : Nat) (S : Type u) (M : Type v) where
  init : Fin n → Bool → S
  send : Nat → Fin n → Fin n → S → Option M
  next : Nat → Fin n → S → (Fin n → Option M) → S
  decide : Nat → Fin n → S → Option Bool

structure Execution (n : Nat) where
  input : Fin n → Bool
  stop : Schedule n
  fragment : PartialSends n

def stopped (s : Schedule n) := (List.finRange n).filter (fun i => (s i).isSome)

def Execution.initial (input : Fin n → Bool) : Execution n :=
  ⟨input, fun _ => none, fun _ _ _ => false⟩

/-- The first recorded decision travels with the local state, including when it freezes. -/
structure Local (S : Type u) where
  state : S
  seen : Option Bool
  deriving DecidableEq

variable (P : Program n S M)

def slot (e : Execution n) (t : Nat) (old : Fin n → Local S) (p q : Fin n) : Option M :=
  if emitted e.stop e.fragment t p q then P.send t p q (old p).state else none

def advance (t : Nat) (q : Fin n) (own : Local S) (inbox : Fin n → Option M) : Local S :=
  let x := P.next t q own.state inbox
  ⟨x, own.seen.or (P.decide (t+1) q x)⟩

def run (e : Execution n) : Nat → Fin n → Local S
  | 0 => fun q =>
    let x := P.init q (e.input q)
    ⟨x, P.decide 0 q x⟩
  | t+1 => fun q =>
    let old := run e t
    if live e.stop (t+1) q then advance P t q (old q) (fun p => slot P e t old p q)
    else old q

def arrival (e : Execution n) (t : Nat) (p q : Fin n) : Option M :=
  slot P e t (run P e t) p q

def event (e : Execution n) (t : Nat) (q : Fin n) : Option Bool :=
  if live e.stop t q then P.decide t q (run P e t q).state else none

theorem live_zero (s : Schedule n) (q : Fin n) : live s 0 q = true := by
  cases h : s q <;> simp [live, h]

theorem frozen (e : Execution n) (t : Nat) (q : Fin n) (h : live e.stop (t+1) q = false) :
    run P e (t+1) q = run P e t q := by simp [run, h]

theorem seen_zero (e : Execution n) (q : Fin n) : (run P e 0 q).seen = event P e 0 q := by
  simp [event, live_zero, run]

theorem seen_succ (e : Execution n) (t : Nat) (q : Fin n) :
    (run P e (t+1) q).seen = (run P e t q).seen.or (event P e (t+1) q) := by
  cases h : live e.stop (t+1) q <;> simp [event, run, advance, h]

theorem latch_none_iff (e : Execution n) (t : Nat) (q : Fin n) :
    (run P e t q).seen = none ↔ ∀ k ≤ t, event P e k q = none := by
  induction t with
  | zero => simp [seen_zero]
  | succ t ih =>
    rw [seen_succ, Option.or_eq_none_iff, ih]
    constructor
    · rintro ⟨earlier, last⟩ k hk
      rcases Nat.lt_or_eq_of_le hk with h | rfl
      · exact earlier k (by omega)
      · exact last
    · intro h
      exact ⟨fun k hk => h k (by omega), h _ (by omega)⟩

theorem latch_witness (e : Execution n) (t : Nat) (q : Fin n) {b : Bool}
    (h : (run P e t q).seen = some b) : ∃ k ≤ t, event P e k q = some b := by
  induction t with
  | zero => exact ⟨0, Nat.le_refl _, (seen_zero P e q).symm.trans h⟩
  | succ t ih =>
    rw [seen_succ] at h
    cases old : (run P e t q).seen with
    | none => exact ⟨_, Nat.le_refl _, by simpa [old] using h⟩
    | some a =>
      have eq : a = b := by simpa [old] using h
      obtain ⟨k, hk, he⟩ := ih (eq ▸ old)
      exact ⟨k, by omega, he⟩

/-- Agreement compares actual decision events, at arbitrary boundaries. Validity
is required on the two failure-free constant inputs. Termination is per survivor. -/
structure Solves (f : Nat) : Prop where
  agreement : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ i j, e.stop i = none → e.stop j = none → ∀ k l a b,
      event P e k i = some a → event P e l j = some b → a = b
  validity : ∀ (e : Execution n) (a : Bool), (∀ i, e.input i = a) → (∀ i, e.stop i = none) →
    ∀ i k b, event P e k i = some b → b = a
  termination : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ i, e.stop i = none → ∃ k b, event P e k i = some b

/-- Extend the total schedule by one fresh stop. Earlier fragments are preserved. -/
def Execution.crash (e : Execution n) (t : Nat) (p : Fin n) (_fresh : e.stop p = none)
    (mask : Fin n → Bool) : Execution n where
  input := e.input
  stop i := if i = p then some t else e.stop i
  fragment k i q := if k = t ∧ i = p then mask q else e.fragment k i q

/-- These executions have no further stops scheduled after their constructed prefix. -/
inductive Reachable : Nat → Execution n → Prop where
  | initial (x : Fin n → Bool) : Reachable 0 (.initial x)
  | clean {t e} : Reachable t e → Reachable (t+1) e
  | crash {t e} (h : Reachable t e) (p : Fin n) (fresh : e.stop p = none) (mask) :
      Reachable (t+1) (e.crash t p fresh mask)

theorem Reachable.past {t : Nat} {e : Execution n} (h : Reachable t e) :
    ∀ i k, e.stop i = some k → k < t := by
  induction h with
  | initial => simp [Execution.initial]
  | clean _ ih => exact fun i k hk => Nat.lt_succ_of_lt (ih i k hk)
  | @crash t e _ p fresh mask ih =>
    intro i k hk
    by_cases hip : i = p
    · have eq : t = k := by simpa [Execution.crash, hip] using hk
      omega
    · exact Nat.lt_succ_of_lt (ih i k (by simpa [Execution.crash, hip] using hk))

private theorem mem_stopped {s : Schedule n} {i : Fin n} :
    i ∈ stopped s ↔ (s i).isSome := by simp [stopped]

theorem Reachable.budget {t : Nat} {e : Execution n} (h : Reachable t e) :
    (stopped e.stop).length ≤ t := by
  induction h with
  | initial => simp [Execution.initial, stopped]
  | clean _ ih => exact Nat.le_succ_of_le ih
  | @crash t e _ p fresh mask ih =>
    let s := (e.crash t p fresh mask).stop
    have sub : stopped s ⊆ p :: stopped e.stop := by
      intro i hi
      by_cases eq : i = p
      · simp [eq]
      · exact List.mem_cons_of_mem p (mem_stopped.mpr (by
          simpa [s, Execution.crash, eq] using mem_stopped.mp hi))
    have distinct : (stopped s).Nodup := (List.nodup_finRange n).filter _
    have le := distinct.length_le_of_subset sub
    change (stopped s).length ≤ t+1
    exact Nat.le_trans le (Nat.succ_le_succ ih)

structure Prefix (n t : Nat) where
  exec : Execution n
  reachable : Reachable t exec

variable {t : Nat}

def Prefix.clean (A : Prefix n t) : Prefix n (t+1) := ⟨A.exec, A.reachable.clean⟩

def Prefix.crash (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) (mask : Fin n → Bool) :
    Prefix n (t+1) := ⟨A.exec.crash t p h mask, A.reachable.crash p h mask⟩

theorem crash_changes_schedule (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) (mask) :
    (A.crash p h mask).exec.stop ≠ A.clean.exec.stop := by
  intro eq
  have atSender := congrFun eq p
  simp [Prefix.crash, Prefix.clean, Execution.crash, h] at atSender

def quiet (x : Fin n → Bool) : (t : Nat) → Prefix n t
  | 0 => ⟨.initial x, .initial x⟩
  | t+1 => (quiet x t).clean

@[simp] theorem quiet_exec (x : Fin n → Bool) (t : Nat) : (quiet x t).exec = .initial x := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem Prefix.live_iff (A : Prefix n t) (i : Fin n) :
    live A.exec.stop t i = true ↔ A.exec.stop i = none := by
  cases h : A.exec.stop i with
  | none => simp [live, h]
  | some k => simp [live, h, Nat.not_le_of_gt (A.reachable.past i k h)]

/-- A fresh stop at t leaves the entire execution through boundary t intact. -/
theorem run_before_crash (e : Execution n) (p : Fin n) (h : e.stop p = none) (mask)
    {k : Nat} (hk : k ≤ t) : run P (e.crash t p h mask) k = run P e k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (by omega)
    funext q
    have sameLive : live (e.crash t p h mask).stop (k+1) q = live e.stop (k+1) q := by
      by_cases eq : q = p <;> simp [live, Execution.crash, eq, h, hk]
    have sameGate (u : Fin n) :
        emitted (e.crash t p h mask).stop (e.crash t p h mask).fragment k u q =
        emitted e.stop e.fragment k u q := by
      have lt : k < t := by omega
      by_cases eq : u = p <;> simp [emitted, Execution.crash, eq, lt, Nat.ne_of_lt lt, h]
    simp only [run, prev, sameLive, slot, sameGate]

/-- On a reachable totalization the live senders are exactly the permanent survivors.
The local send function can still omit a nominal packet on a nonself port. -/
theorem arrival_clean (A : Prefix n t) (u q : Fin n) :
    arrival P A.exec t u q =
      (if A.exec.stop u = none ∧ u ≠ q then P.send t u q (run P A.exec t u).state else none) := by
  cases h : A.exec.stop u with
  | none => simp [arrival, slot, emitted, h]
  | some k =>
    have silent := StoppingConsensus.silent_after_crash A.exec.stop A.exec.fragment u q k t h
      (A.reachable.past u k h)
    simp [arrival, slot, silent]

/-- In the stopping round the mask gates the sender's own nominal payload. -/
theorem arrival_crash (A : Prefix n t) (p : Fin n) (fresh : A.exec.stop p = none) (mask)
    (u q : Fin n) :
    arrival P (A.crash p fresh mask).exec t u q =
      (if u = p then
        if p ≠ q ∧ mask q then P.send t p q (run P A.exec t p).state else none
       else arrival P A.exec t u q) := by
  simp only [arrival, Prefix.crash, slot, run_before_crash P _ _ _ _ (Nat.le_refl t)]
  by_cases eq : u = p <;> simp [emitted, Execution.crash, eq]

theorem successor_eq {a b : Execution n} {q : Fin n}
    (ha : a.stop q = none) (hb : b.stop q = none)
    (own : run P a t q = run P b t q)
    (inbox : ∀ u, arrival P a t u q = arrival P b t u q) :
    run P a (t+1) q = run P b (t+1) q := by
  have step (e : Execution n) (he : e.stop q = none) :
      run P e (t+1) q = advance P t q (run P e t q) (fun u => arrival P e t u q) := by
    simp [run, arrival, live, he]
  rw [step a ha, step b hb, own, funext inbox]

/-- Away from the exception, liveness agrees. The equality of local views is
required only for live processes (`Prefix.live_iff`). -/
structure LinkAt (A B : Prefix n t) (p : Fin n) : Prop where
  survivors : ∀ q, q ≠ p → (A.exec.stop q = none ↔ B.exec.stop q = none)
  views : ∀ q, q ≠ p → A.exec.stop q = none → run P A.exec t q = run P B.exec t q

theorem LinkAt.liveness {A B : Prefix n t} {p} (h : LinkAt P A B p) (q) (ne : q ≠ p) :
    live A.exec.stop t q = true ↔ live B.exec.stop t q = true := by
  rw [A.live_iff, B.live_iff]
  exact h.survivors q ne

theorem LinkAt.symm {A B : Prefix n t} {p} (h : LinkAt P A B p) : LinkAt P B A p :=
  ⟨fun q ne => (h.survivors q ne).symm,
   fun q ne hb => (h.views q ne ((h.survivors q ne).mpr hb)).symm⟩

/-- Finite chains with explicit edges. Every vertex at depth t carries reachability. -/
inductive Chain : Prefix n t → Prefix n t → Prop where
  | refl (A) : Chain A A
  | edge {A B p} : LinkAt P A B p → Chain A B
  | trans {A B C} : Chain A B → Chain B C → Chain A C

theorem Chain.symm {A B : Prefix n t} (path : Chain P A B) : Chain P B A := by
  induction path with
  | refl A => exact .refl A
  | edge h => exact .edge (h.symm P)
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- Changing the schedule to a fresh full-send stop preserves every other
survivor's view, even for a program with optional nominal sends. -/
theorem clean_full_link (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) :
    LinkAt P A.clean (A.crash p h (fun _ => true)) p := by
  have outside (q : Fin n) (ne : q ≠ p) :
      (A.crash p h (fun _ => true)).exec.stop q = A.exec.stop q := by
    simp [Prefix.crash, Execution.crash, ne]
  refine ⟨fun q ne => by rw [outside q ne]; rfl, ?_⟩
  intro q ne alive
  apply successor_eq P alive ((outside q ne).trans alive)
  · exact congrFun (run_before_crash P _ _ h _ (Nat.le_refl t)).symm q
  · intro u
    rw [arrival_crash]
    by_cases eq : u = p
    · subst u
      change arrival P A.exec t p q = _
      rw [arrival_clean]
      simp [h]
    · simp [eq, Prefix.clean]

/-- With the schedule held fixed, only the recipient of a changed mask bit
can distinguish the two successors. -/
theorem mask_link (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) (g g' : Fin n → Bool)
    (r : Fin n) (agree : ∀ q, q ≠ r → g q = g' q) :
    LinkAt P (A.crash p h g) (A.crash p h g') r := by
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro q ne alive
  apply successor_eq P (b := (A.crash p h g').exec) alive alive
  · change run P (A.exec.crash t p h g) t q = run P (A.exec.crash t p h g') t q
    rw [run_before_crash P _ _ _ _ (Nat.le_refl t), run_before_crash P _ _ _ _ (Nat.le_refl t)]
  · intro u
    rw [arrival_crash, arrival_crash, agree q ne]

/-- The first j identities have bit true. Used for both input and mask paths. -/
def firstBits (n j : Nat) (q : Fin n) : Bool := q.val < j

private theorem firstBits_zero : firstBits n 0 = fun _ => false := by
  funext q; simp [firstBits]

private theorem firstBits_all : firstBits n n = fun _ => true := by
  funext q; simp [firstBits]

private theorem firstBits_other {j : Nat} (hj : j < n) (q : Fin n) (ne : q ≠ ⟨j,hj⟩) :
    firstBits n j q = firstBits n (j+1) q := by
  have diff : q.val ≠ j := fun eq => ne (Fin.ext eq)
  simp only [firstBits, decide_eq_decide]
  omega

private theorem sweep (F : (Fin n → Bool) → Prefix n t)
    (one : ∀ j (hj : j < n), LinkAt P (F (firstBits n j)) (F (firstBits n (j+1))) ⟨j,hj⟩) :
    Chain P (F (fun _ => false)) (F (fun _ => true)) := by
  have upto (j : Nat) (hj : j ≤ n) : Chain P (F (firstBits n 0)) (F (firstBits n j)) := by
    induction j with
    | zero => exact .refl _
    | succ j ih => exact .trans (ih (by omega)) (.edge (one j (by omega)))
  simpa only [firstBits_zero, firstBits_all] using upto n (Nat.le_refl n)

theorem initial_chain :
    Chain P (quiet (fun _ => false) 0) (quiet (fun _ => true) 0) := by
  apply sweep P (fun x => quiet x 0)
  intro j hj
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro q ne _
  simp [quiet_exec, run, Execution.initial, firstBits_other hj q ne]

theorem full_empty_chain (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) :
    Chain P (A.crash p h (fun _ => true)) (A.crash p h (fun _ => false)) := by
  apply Chain.symm
  exact sweep P (A.crash p h) (fun j hj => mask_link P A p h _ _ ⟨j,hj⟩ (firstBits_other hj))

/-- A dead exception is extended cleanly. Only a live one can acquire a fresh stop. -/
def Prefix.silence (A : Prefix n t) (p : Fin n) : Prefix n (t+1) :=
  if h : A.exec.stop p = none then A.crash p h (fun _ => false) else A.clean

theorem silence_dead (A : Prefix n t) (p : Fin n) (h : A.exec.stop p ≠ none) :
    A.silence p = A.clean := by simp [Prefix.silence, h]

theorem silence_dead_stopped (A : Prefix n t) (p : Fin n) (h : A.exec.stop p ≠ none) :
    stopped (A.silence p).exec.stop = stopped A.exec.stop := by rw [silence_dead A p h]; rfl

theorem silence_not_survivor (A : Prefix n t) (p : Fin n) : (A.silence p).exec.stop p ≠ none := by
  unfold Prefix.silence
  split
  · simp [Prefix.crash, Execution.crash]
  · assumption

theorem clean_silence_chain (A : Prefix n t) (p : Fin n) : Chain P A.clean (A.silence p) := by
  unfold Prefix.silence
  split
  · rename_i h
    exact .trans (.edge (clean_full_link P A p h)) (full_empty_chain P A p h)
  · exact .refl _

private theorem silence_stop (A : Prefix n t) (p q : Fin n) (ne : q ≠ p) :
    (A.silence p).exec.stop q = A.exec.stop q := by
  unfold Prefix.silence
  split <;> simp [Prefix.clean, Prefix.crash, Execution.crash, ne]

private theorem silence_old (A : Prefix n t) (p : Fin n) :
    run P (A.silence p).exec t = run P A.exec t := by
  unfold Prefix.silence
  split
  · rename_i fresh
    exact run_before_crash P A.exec p fresh _ (Nat.le_refl t)
  · rfl

theorem silence_arrival (A : Prefix n t) (p u q : Fin n) :
    arrival P (A.silence p).exec t u q = if u = p then none else arrival P A.exec t u q := by
  unfold Prefix.silence
  split
  · rw [arrival_crash]
    simp
  · rename_i dead
    by_cases eq : u = p
    · subst u
      change arrival P A.exec t p q = _
      simp [arrival_clean, dead]
    · simp [eq, Prefix.clean]

/-- Killing a live exception with an empty mask matches an already silent
exception on the other side. This also covers two empty masks and two clean
extensions when the exception has already stopped on both sides. -/
theorem silence_link {A B : Prefix n t} {p : Fin n} (h : LinkAt P A B p) :
    LinkAt P (A.silence p) (B.silence p) p := by
  refine ⟨fun q ne => by rw [silence_stop A p q ne, silence_stop B p q ne]; exact h.survivors q ne, ?_⟩
  intro q ne alive
  have ha := (silence_stop A p q ne).symm.trans alive
  have hb := (h.survivors q ne).mp ha
  apply successor_eq P alive ((silence_stop B p q ne).trans hb)
  · rw [silence_old, silence_old]
    exact h.views q ne ha
  · intro u
    rw [silence_arrival, silence_arrival]
    by_cases eq : u = p
    · simp [eq]
    · simp only [eq, ite_false, arrival_clean]
      by_cases hu : A.exec.stop u = none
      · simp [hu, (h.survivors u eq).mp hu, h.views u eq hu]
      · have dead : B.exec.stop u ≠ none := fun hb => hu ((h.survivors u eq).mpr hb)
        simp [hu, dead]

theorem lift_link {A B : Prefix n t} {p : Fin n} (h : LinkAt P A B p) :
    Chain P A.clean B.clean :=
  .trans (clean_silence_chain P A p)
    (.trans (.edge (silence_link P h)) ((clean_silence_chain P B p).symm P))

theorem lift_chain {A B : Prefix n t} (path : Chain P A B) : Chain P A.clean B.clean := by
  induction path with
  | refl => exact .refl _
  | edge h => exact lift_link P h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem round_chain (t : Nat) : Chain P (quiet (fun _ => false) t) (quiet (fun _ => true) t) := by
  induction t with
  | zero => exact initial_chain P
  | succ t ih => exact lift_chain P ih

/-- Discard all stopped identities and one possible exception. -/
theorem survivor_away (A : Prefix n t) (hn : t+2 ≤ n) (p : Fin n) :
    ∃ q, q ≠ p ∧ A.exec.stop q = none := by
  apply Classical.byContradiction
  intro missing
  have sub : List.finRange n ⊆ p :: stopped A.exec.stop := by
    intro q _
    by_cases eq : q = p
    · simp [eq]
    · apply List.mem_cons_of_mem
      apply mem_stopped.mpr
      cases h : A.exec.stop q with
      | none => exact False.elim (missing ⟨q, eq, h⟩)
      | some k => rfl
  have bound := A.reachable.budget
  have card := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange, List.length_cons] at card
  omega

theorem shared_observer {A B : Prefix n t} {p : Fin n} (hn : t+2 ≤ n) (h : LinkAt P A B p) :
    ∃ q, q ≠ p ∧ A.exec.stop q = none ∧ B.exec.stop q = none ∧
      run P A.exec t q = run P B.exec t q := by
  obtain ⟨q, ne, ha⟩ := survivor_away A hn p
  exact ⟨q, ne, ha, (h.survivors q ne).mp ha, h.views q ne ha⟩

def Common (A : Prefix n t) (b : Bool) :=
  ∀ q, A.exec.stop q = none → (run P A.exec t q).seen = some b

private theorem common_of_deadline {f : Nat} (hn : f+2 ≤ n) (solves : Solves P f)
    (deadline : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
      ∀ q, e.stop q = none → (run P e f q).seen ≠ none)
    (A : Prefix n f) : ∃ b, Common P A b := by
  have has (q : Fin n) (hq : A.exec.stop q = none) : ∃ b, (run P A.exec f q).seen = some b := by
    cases h : (run P A.exec f q).seen with
    | none => exact False.elim (deadline _ A.reachable.budget q hq h)
    | some b => exact ⟨b, rfl⟩
  obtain ⟨i, _, hi⟩ := survivor_away A hn ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := has i hi
  obtain ⟨k, _, he⟩ := latch_witness P _ _ _ ha
  refine ⟨a, ?_⟩
  intro j hj
  obtain ⟨b, hb⟩ := has j hj
  obtain ⟨l, _, he'⟩ := latch_witness P _ _ _ hb
  rw [solves.agreement _ A.reachable.budget i j hi hj k l a b he he']
  exact hb

/-- Each intermediate execution has its own common bit by agreement and the
hypothetical deadline. The shared observer may change at every edge. -/
theorem transfer_chain {f : Nat} {A B : Prefix n f} (hn : f+2 ≤ n)
    (bits : ∀ C : Prefix n f, ∃ b, Common P C b) (path : Chain P A B) (a : Bool) :
    Common P A a → Common P B a := by
  induction path with
  | refl => exact id
  | @edge C D p h =>
    intro left
    obtain ⟨b, right⟩ := bits D
    obtain ⟨q, _, hc, hd, same⟩ := shared_observer P hn h
    have bit : some a = some b :=
      (left q hc).symm.trans ((congrArg Local.seen same).trans (right q hd))
    exact Option.some.inj bit ▸ right
  | trans _ _ ih₁ ih₂ => exact fun left => ih₂ (ih₁ left)

private theorem endpoint_bit {f : Nat} (hn : f+2 ≤ n) (solves : Solves P f) (x b : Bool)
    (h : Common P (quiet (fun _ => x) f) b) : b = x := by
  let q : Fin n := ⟨0, by omega⟩
  have seen := h q (by simp [Execution.initial])
  obtain ⟨k, _, he⟩ := latch_witness P _ _ _ seen
  rw [quiet_exec] at he
  exact solves.validity _ x (fun _ => rfl) (fun _ => rfl) q k b he

/-- Lynch §6.7, the chain lower bound. Some permanent survivor has not
observed any decision through boundary f on one admissible execution. -/
theorem stopping_round_lower_bound {f : Nat} (hn : f+2 ≤ n) (solves : Solves P f) :
    ∃ (e : Execution n) (i : Fin n), (stopped e.stop).length ≤ f ∧
      e.stop i = none ∧ (run P e f i).seen = none := by
  apply Classical.byContradiction
  intro neg
  have bits := common_of_deadline P hn solves (fun e hb q hq he => neg ⟨e,q,hb,hq,he⟩)
  obtain ⟨a, left⟩ := bits (quiet (fun _ => false) f)
  have zero := endpoint_bit P hn solves false a left
  have right := transfer_chain P hn bits (round_chain P f) a left
  have one := endpoint_bit P hn solves true a right
  exact Bool.noConfusion (zero.symm.trans one)

/-! ## Controls at the population boundary -/

/-- The single process decides its input at initialization. -/
def oneProcess : Program 1 Bool Bool where
  init _ x := x
  send _ _ _ _ := none
  next _ _ x _ := x
  decide t _ x := if t = 0 then some x else none

theorem one_deadline (e : Execution 1) (i : Fin 1) :
    (run oneProcess e 0 i).seen = some (e.input i) := rfl

private theorem one_event {e : Execution 1} {i k b} (h : event oneProcess e k i = some b) :
    b = e.input i := by
  cases k with
  | zero => simpa [event, live_zero, run, oneProcess] using h.symm
  | succ k =>
    cases hl : live e.stop (k+1) i <;> simp [event, hl, oneProcess] at h

theorem one_solves : Solves oneProcess 0 where
  agreement e _ i j _ _ _ _ _ _ ha hb := by
    have eq : i = j := Subsingleton.elim _ _
    subst j
    exact (one_event ha).trans (one_event hb).symm
  validity _ _ uniform _ i _ _ h := (one_event h).trans (uniform i)
  termination e _ i _ := ⟨0, e.input i, by simp [event, live_zero, run, oneProcess]⟩

def peer (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- In round zero each process offers its own bit to its peer and takes
Boolean minimum over its bit and the received bit, if present. -/
def twoProcess : Program 2 Bool Bool where
  init _ x := x
  send t _ _ x := if t = 0 then some x else none
  next t i x inbox := if t = 0 then x && (inbox (peer i)).getD x else x
  decide t _ x := if t = 1 then some x else none

def twoResult (e : Execution 2) (i : Fin 2) : Bool :=
  if emitted e.stop e.fragment 0 (peer i) i then e.input i && e.input (peer i) else e.input i

private theorem two_state_one (e : Execution 2) (i : Fin 2) (live₁ : live e.stop 1 i = true) :
    (run twoProcess e 1 i).state = twoResult e i := by
  cases gate : emitted e.stop e.fragment 0 (peer i) i <;>
    simp [twoProcess, run, live₁, advance, slot, gate, twoResult]

theorem two_event_one (e : Execution 2) (i : Fin 2) (live₁ : live e.stop 1 i = true) :
    event twoProcess e 1 i = some (twoResult e i) := by
  simp only [event, live₁, ite_true, two_state_one e i live₁]
  rfl

theorem two_deadline (e : Execution 2) (i : Fin 2) (live₁ : live e.stop 1 i = true) :
    (run twoProcess e 1 i).seen = some (twoResult e i) := by
  rw [seen_succ]
  exact two_event_one e i live₁

private theorem two_event {e : Execution 2} {i k b} (h : event twoProcess e k i = some b) :
    b = twoResult e i := by
  cases hl : live e.stop k i with
  | false => simp [event, hl] at h
  | true =>
    by_cases hk : k = 1
    · subst k
      exact Option.some.inj (h.symm.trans (two_event_one e i hl))
    · simp [event, hl, twoProcess, hk] at h

/-- Even with stops, a live process deciding on a unanimous input decides that bit. -/
theorem two_unanimity (e : Execution 2) (a : Bool) (uniform : ∀ i, e.input i = a)
    (i : Fin 2) (k : Nat) (b : Bool) (h : event twoProcess e k i = some b) : b = a := by
  rw [two_event h]
  simp [twoResult, uniform]

/-- The mixed-input case matters when both processes are permanently correct.
If they are distinct then each receives the other's input. -/
theorem two_agreement (e : Execution 2) (i j : Fin 2) (hi : e.stop i = none) (hj : e.stop j = none)
    (k l : Nat) (a b : Bool) (ha : event twoProcess e k i = some a)
    (hb : event twoProcess e l j = some b) : a = b := by
  rw [two_event ha, two_event hb]
  by_cases eq : i = j
  · rw [eq]
  · have other : ∀ u v : Fin 2, u ≠ v → peer u = v := by decide
    have ij := other i j eq
    have ji := other j i (Ne.symm eq)
    simp [twoResult, ij, ji, emitted, hi, hj, eq, Ne.symm eq, Bool.and_comm]

theorem two_solves : Solves twoProcess 1 where
  agreement e _ := two_agreement e
  validity e a uniform _ := two_unanimity e a uniform
  termination e _ i hi := ⟨1, twoResult e i, two_event_one e i (by simp [live, hi])⟩

end DistributedAlgorithms.StoppingRounds

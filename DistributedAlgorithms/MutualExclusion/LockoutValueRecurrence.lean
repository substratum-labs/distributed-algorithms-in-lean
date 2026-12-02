import DistributedAlgorithms.MutualExclusion.RegisterCount
import DistributedAlgorithms.MutualExclusion.Enabledness
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat

/-! Lynch, *Distributed Algorithms* (1996), §10.9.3, Theorem 10.44:
single-waiter value-recurrence lemma.

Given a reachable configuration `s` in `cyclic M` with critical holder `h`, distinct
remainder waiter `p`, and a finite set `V` containing all cell values attainable from `s`
by `p`-only executions, we construct:
* a finite `p`-only execution from `s` to a trying configuration `t`,
* a natural-indexed sequence of nonempty, `p`-controlled, grant-free execution blocks
  originating at `t` (through potentially distinct local states of `p`), and
* a common cell value `value ∈ V` occurring at all block boundaries,
while `p` remains trying and `h` remains frozen critical throughout the solo execution. -/

namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay RegisterCount

variable {n : Nat} {M : Signature n}

/-- Every action in `as` belongs to process `p`. -/
def SoloActions (p : Fin n) (as : List (Label M)) : Prop :=
  ∀ a ∈ as, a.1 = p

/-- Every action in `as` is a locally controlled (`Owned`) action of process `p`. -/
def ControlledActions (p : Fin n) (as : List (Label M)) : Prop :=
  ∀ a ∈ as, Owned p a

/-- No action in `as` emits a `grant` reply for any process. -/
def NoGrantActions (as : List (Label M)) : Prop :=
  ∀ a ∈ as, ∀ i : Fin n, a ≠ ⟨i, .port .output .grant⟩

/-- No action in `as` emits any port output reply for any process. -/
def NoOutputActions (as : List (Label M)) : Prop :=
  ∀ a ∈ as, ∀ (i : Fin n) (b : Reply), a ≠ ⟨i, .port .output b⟩

/-- Process `h` has the same local state and user region in `u` as in `s`. -/
def HolderFrozen (s u : Config (cyclic M)) (h : Fin n) : Prop :=
  u.1.proc h = s.1.proc h ∧ u.2 h = s.2 h

/-! ### Local execution, step-preservation, and finite-range recurrence helpers -/

private def isPortReply (a : Label M) : Bool :=
  match a.2 with
  | .port .output _ => true
  | _ => false

private theorem appendExecutions {A : Machine M} {U : Collection M}
    {s u t : Config U} {as bs : List (Label M)}
    (e1 : Execution (closed A U) s as u) :
    Execution (closed A U) u bs t → Execution (closed A U) s (as ++ bs) t := by
  induction e1 with
  | nil => exact id
  | cons st _ ih => exact fun e2 => .cons st (ih e2)

private theorem reachableAfterExecution {A : Machine M} {U : Collection M}
    {s t : Config U} {bs : List (Label M)}
    (hreach : Reachable A U s) (exec : Execution (closed A U) s bs t) :
    Reachable A U t := by
  obtain ⟨z, as, hinit, exec0⟩ := hreach
  exact ⟨z, as ++ bs, hinit, appendExecutions exec0 exec⟩

private theorem reachableAfterStep {A : Machine M} {U : Collection M}
    {s t : Config U} {a : Label M}
    (hreach : Reachable A U s) (st : (closed A U).step s a t) :
    Reachable A U t :=
  reachableAfterExecution hreach (.cons st (.nil t))

private theorem enabledWhileTrying {A : Machine M} {s : Config (cyclic M)} {p : Fin n}
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s)
    (htry : regionAt (cyclic M) s p = .trying) :
    Enabled A (cyclic M) s p := by
  have hact : Active (regionAt (cyclic M) s p) := Or.inl htry
  apply enabled_of_active <;> assumption

private theorem soloStepWhileHeld {A : Machine M} {u v : Config (cyclic M)}
    {h p : Fin n} {a : Label M}
    (hsol : Solves A) (hne : h ≠ p)
    (hreach : Reachable A (cyclic M) u)
    (htry : regionAt (cyclic M) u p = .trying)
    (hcrit : regionAt (cyclic M) u h = .critical)
    (hown : Owned p a)
    (st : (closed A (cyclic M)).step u a v) :
    regionAt (cyclic M) v p = .trying ∧
      HolderFrozen u v h ∧
      Reachable A (cyclic M) v ∧
      (∀ (j : Fin n) (b : Reply), a ≠ ⟨j, .port .output b⟩) := by
  have hreach_v : Reachable A (cyclic M) v := reachableAfterStep hreach st
  have hne_ap : a.1 ≠ h := by
    rw [hown.1]
    exact hne.symm
  have hfrz : HolderFrozen u v h := step_frame_other st hne_ap
  have hcrit_v : regionAt (cyclic M) v h = .critical := hfrz.2.trans hcrit
  obtain ⟨i, op⟩ := a
  have hip : i = p := hown.1
  subst i
  cases op with
  | port d b =>
    cases d with
    | input =>
      have hsrc : u.2 p = b.source := st.2.1.1
      cases b with
      | tryEntry =>
        have hcontra : Region.trying = Region.remainder := htry.symm.trans hsrc
        cases hcontra
      | release =>
        have hcontra : Region.trying = Region.critical := htry.symm.trans hsrc
        cases hcontra
    | output =>
      cases b with
      | grant =>
        have hcrit_p : regionAt (cyclic M) v p = .critical := st.2.1
        have heq : h = p := hsol.mutex (cyclic M) v hreach_v h p hcrit_v hcrit_p
        exact (hne heq).elim
      | done =>
        have hexit : regionAt (cyclic M) u p = .exit :=
          hsol.wellFormed (cyclic M) u hreach p .done v st
        have hcontra : Region.trying = Region.exit := htry.symm.trans hexit
        cases hcontra
  | user _ =>
    refine ⟨st.2.1.trans htry, hfrz, hreach_v, fun j b heq => ?_⟩
    have hfalse : false = true := congrArg isPortReply heq
    cases hfalse
  | internal _ =>
    refine ⟨st.2.1.trans htry, hfrz, hreach_v, fun j b heq => ?_⟩
    have hfalse : false = true := congrArg isPortReply heq
    cases hfalse
  | access _ _ =>
    refine ⟨st.2.1.trans htry, hfrz, hreach_v, fun j b heq => ?_⟩
    have hfalse : false = true := congrArg isPortReply heq
    cases hfalse

private structure ParkedWaiterState (A : Machine M) (s : Config (cyclic M)) (h p : Fin n) where
  cfg : Config (cyclic M)
  reachable : Reachable A (cyclic M) cfg
  trying : regionAt (cyclic M) cfg p = .trying
  holder_frozen : HolderFrozen s cfg h
  holder_critical : regionAt (cyclic M) cfg h = .critical

private theorem existsWaiterStep {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (hsol : Solves A) (hne : h ≠ p) (cur : ParkedWaiterState A s h p) :
    ∃ step : Label M × ParkedWaiterState A s h p,
      Owned p step.1 ∧
      (closed A (cyclic M)).step cur.cfg step.1 step.2.cfg ∧
      (∀ (i : Fin n) (b : Reply), step.1 ≠ ⟨i, .port .output b⟩) := by
  have hen : Enabled A (cyclic M) cur.cfg p :=
    enabledWhileTrying hsol cur.reachable cur.trying
  obtain ⟨a, v, hown, hstep⟩ := hen
  obtain ⟨htry_v, hfrz_uv, hreach_v, hnoout⟩ :=
    soloStepWhileHeld hsol hne cur.reachable cur.trying cur.holder_critical hown hstep
  have hfrz_sv : HolderFrozen s v h :=
    ⟨hfrz_uv.1.trans cur.holder_frozen.1, hfrz_uv.2.trans cur.holder_frozen.2⟩
  exact ⟨(a, ⟨v, hreach_v, htry_v, hfrz_sv, hfrz_uv.2.trans cur.holder_critical⟩),
    hown, hstep, hnoout⟩

private noncomputable def chooseWaiterStep {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (hsol : Solves A) (hne : h ≠ p) (cur : ParkedWaiterState A s h p) :
    Label M × ParkedWaiterState A s h p :=
  Classical.choose (existsWaiterStep hsol hne cur)

private noncomputable def soloWaiterStates {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (hsol : Solves A) (hne : h ≠ p) (init : ParkedWaiterState A s h p) :
    Nat → ParkedWaiterState A s h p
  | 0 => init
  | k + 1 => (chooseWaiterStep hsol hne (soloWaiterStates hsol hne init k)).2

private theorem existsRecurringValue {α : Type*} {V : Set α} (hV : V.Finite)
    (f : Nat → α) (hf : ∀ k : Nat, f k ∈ V) :
    ∃ x : α, x ∈ V ∧ ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f k = x := by
  let _ : Fintype V := hV.fintype
  let value (k : Nat) : V := ⟨f k, hf k⟩
  obtain ⟨v, fiber⟩ := Finite.exists_infinite_fiber value
  have recurring : (value ⁻¹' {v}).Infinite := Set.infinite_coe_iff.mp fiber
  refine ⟨v, v.property, fun N => ?_⟩
  obtain ⟨k, hk, lt⟩ := recurring.exists_gt N
  exact ⟨k, lt.le, congrArg Subtype.val (Set.mem_singleton_iff.mp hk)⟩

private noncomputable def chooseOccurrence {α : Type*} (f : Nat → α) (x : α)
    (hfreq : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f k = x) (N : Nat) : Nat :=
  Classical.choose (hfreq N)

private theorem chooseOccurrence_ge {α : Type*} (f : Nat → α) (x : α)
    (hfreq : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f k = x) (N : Nat) :
    N ≤ chooseOccurrence f x hfreq N :=
  (Classical.choose_spec (hfreq N)).1

private theorem chooseOccurrence_eq {α : Type*} (f : Nat → α) (x : α)
    (hfreq : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f k = x) (N : Nat) :
    f (chooseOccurrence f x hfreq N) = x :=
  (Classical.choose_spec (hfreq N)).2

private noncomputable def recurringOccurrences {α : Type*} (f : Nat → α) (x : α)
    (hfreq : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f k = x) : Nat → Nat
  | 0 => chooseOccurrence f x hfreq 0
  | m + 1 => chooseOccurrence f x hfreq (recurringOccurrences f x hfreq m + 1)

private theorem recurringOccurrences_eq {α : Type*} (f : Nat → α) (x : α)
    (hfreq : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f k = x) :
    ∀ m : Nat, f (recurringOccurrences f x hfreq m) = x
  | 0 => chooseOccurrence_eq f x hfreq 0
  | m + 1 => chooseOccurrence_eq f x hfreq (recurringOccurrences f x hfreq m + 1)

private theorem recurringOccurrences_lt_succ {α : Type*} (f : Nat → α) (x : α)
    (hfreq : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f k = x) (m : Nat) :
    recurringOccurrences f x hfreq m < recurringOccurrences f x hfreq (m + 1) :=
  chooseOccurrence_ge f x hfreq (recurringOccurrences f x hfreq m + 1)

/-! ### Infinite solo trying execution of a waiter while a holder stays critical -/

/-- An infinite solo execution of waiter `p` starting with `tryEntry` from `s` and
continuing solely with `Owned p` steps while holder `h` remains frozen critical. -/
structure WaiterSoloRun (A : Machine M) (s : Config (cyclic M)) (h p : Fin n) where
  start : Config (cyclic M)
  tryStep : (closed A (cyclic M)).step s ⟨p, .port .input .tryEntry⟩ start
  cfg : Nat → Config (cyclic M)
  cfg_zero : cfg 0 = start
  act : Nat → Label M
  step : ∀ k, (closed A (cyclic M)).step (cfg k) (act k) (cfg (k + 1))
  owned : ∀ k, Owned p (act k)
  noOutput : ∀ k (i : Fin n) (b : Reply), act k ≠ ⟨i, .port .output b⟩
  trying : ∀ k, regionAt (cyclic M) (cfg k) p = .trying
  holder_frozen : ∀ k, HolderFrozen s (cfg k) h
  holder_critical : ∀ k, regionAt (cyclic M) (cfg k) h = .critical
  reachable : ∀ k, Reachable A (cyclic M) (cfg k)

/-- The list of `len` consecutive actions starting at index `k`. -/
def WaiterSoloRun.steps {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) : Nat → Nat → List (Label M)
  | _, 0 => []
  | k, len + 1 => run.act k :: run.steps (k + 1) len

/-- The finite subsegment of actions from index `k` to index `l`. -/
def WaiterSoloRun.segment {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k l : Nat) : List (Label M) :=
  run.steps k (l - k)

/-- The finite `p`-only execution prefix from `s` to `run.cfg k`. -/
def WaiterSoloRun.prefixFromS {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k : Nat) : List (Label M) :=
  ⟨p, .port .input .tryEntry⟩ :: run.segment 0 k

theorem WaiterSoloRun.steps_exec {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k len : Nat) :
    Execution (closed A (cyclic M)) (run.cfg k) (run.steps k len) (run.cfg (k + len)) := by
  induction len generalizing k with
  | zero => exact .nil (run.cfg k)
  | succ len ih =>
    have hrest : Execution (closed A (cyclic M)) (run.cfg (k + 1)) (run.steps (k + 1) len)
        (run.cfg (k + (len + 1))) := by
      rw [show k + (len + 1) = (k + 1) + len by omega]
      exact ih (k + 1)
    exact .cons (run.step k) hrest

theorem WaiterSoloRun.segment_exec {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) {k l : Nat} (hkl : k ≤ l) :
    Execution (closed A (cyclic M)) (run.cfg k) (run.segment k l) (run.cfg l) := by
  have hexec := run.steps_exec k (l - k)
  rw [Nat.add_sub_of_le hkl] at hexec
  exact hexec

theorem WaiterSoloRun.steps_controlled {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k len : Nat) :
    ControlledActions p (run.steps k len) := by
  induction len generalizing k with
  | zero =>
    intro a ha
    cases ha
  | succ len ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact run.owned k
    · exact ih (k + 1) a hmem

theorem WaiterSoloRun.segment_controlled {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k l : Nat) :
    ControlledActions p (run.segment k l) :=
  run.steps_controlled k (l - k)

theorem WaiterSoloRun.steps_noOutput {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k len : Nat) :
    NoOutputActions (run.steps k len) := by
  induction len generalizing k with
  | zero =>
    intro a ha
    cases ha
  | succ len ih =>
    intro a ha i b
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact run.noOutput k i b
    · exact ih (k + 1) a hmem i b

theorem WaiterSoloRun.segment_noOutput {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k l : Nat) :
    NoOutputActions (run.segment k l) :=
  run.steps_noOutput k (l - k)

theorem WaiterSoloRun.segment_noGrant {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k l : Nat) :
    NoGrantActions (run.segment k l) :=
  fun a ha i => run.segment_noOutput k l a ha i .grant

theorem WaiterSoloRun.segment_nonempty {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) {k l : Nat} (hkl : k < l) :
    run.segment k l ≠ [] := by
  have hpos : 0 < l - k := Nat.sub_pos_of_lt hkl
  cases hdiff : l - k with
  | zero =>
    rw [hdiff] at hpos
    cases hpos
  | succ d =>
    rw [WaiterSoloRun.segment, hdiff]
    intro hnil
    cases hnil

theorem WaiterSoloRun.prefixFromS_exec {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k : Nat) :
    Execution (closed A (cyclic M)) s (run.prefixFromS k) (run.cfg k) := by
  have hseg : Execution (closed A (cyclic M)) run.start (run.segment 0 k) (run.cfg k) := by
    rw [← run.cfg_zero]
    exact run.segment_exec (Nat.zero_le k)
  exact .cons run.tryStep hseg

theorem WaiterSoloRun.prefixFromS_nonempty {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k : Nat) :
    run.prefixFromS k ≠ [] := by
  intro hnil
  cases hnil

theorem WaiterSoloRun.prefixFromS_solo {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k : Nat) :
    SoloActions p (run.prefixFromS k) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hmem
  · rfl
  · exact (run.segment_controlled 0 k a hmem).1

theorem WaiterSoloRun.prefixFromS_noOutput {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k : Nat) :
    NoOutputActions (run.prefixFromS k) := by
  intro a ha i b
  rcases List.mem_cons.mp ha with rfl | hmem
  · intro heq
    have hfalse : false = true := congrArg isPortReply heq
    cases hfalse
  · exact run.segment_noOutput 0 k a hmem i b

theorem WaiterSoloRun.prefixFromS_noGrant {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (run : WaiterSoloRun A s h p) (k : Nat) :
    NoGrantActions (run.prefixFromS k) :=
  fun a ha i => run.prefixFromS_noOutput k a ha i .grant

/-- Construct an infinite solo trying run for remainder waiter `p` while distinct
holder `h` stays critical. -/
noncomputable def waiter_solo_run {A : Machine M} {s : Config (cyclic M)} {h p : Fin n}
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hne : h ≠ p)
    (hcrit : regionAt (cyclic M) s h = .critical)
    (hrem : regionAt (cyclic M) s p = .remainder) :
    WaiterSoloRun A s h p := by
  let htryEx := try_step_cyclic A hrem
  let t0 : Config (cyclic M) := Classical.choose htryEx
  have htrySpec := Classical.choose_spec htryEx
  have htryStep : (closed A (cyclic M)).step s ⟨p, .port .input .tryEntry⟩ t0 := htrySpec.1
  have htry0 : regionAt (cyclic M) t0 p = .trying := htrySpec.2.1
  have hreach0 : Reachable A (cyclic M) t0 := reachableAfterStep hreach htryStep
  have hfrz0 : HolderFrozen s t0 h := step_frame_other htryStep hne.symm
  have hcrit0 : regionAt (cyclic M) t0 h = .critical := hfrz0.2.trans hcrit
  let init : ParkedWaiterState A s h p :=
    { cfg := t0
      reachable := hreach0
      trying := htry0
      holder_frozen := hfrz0
      holder_critical := hcrit0 }
  let seq : Nat → ParkedWaiterState A s h p := soloWaiterStates hsol hne init
  have hspec : ∀ k,
      Owned p (chooseWaiterStep hsol hne (seq k)).1 ∧
      (closed A (cyclic M)).step (seq k).cfg (chooseWaiterStep hsol hne (seq k)).1
        (seq (k + 1)).cfg ∧
      (∀ (i : Fin n) (b : Reply),
        (chooseWaiterStep hsol hne (seq k)).1 ≠ ⟨i, .port .output b⟩) :=
    fun k => Classical.choose_spec (existsWaiterStep hsol hne (seq k))
  exact
    { start := t0
      tryStep := htryStep
      cfg := fun k => (seq k).cfg
      cfg_zero := rfl
      act := fun k => (chooseWaiterStep hsol hne (seq k)).1
      step := fun k => (hspec k).2.1
      owned := fun k => (hspec k).1
      noOutput := fun k => (hspec k).2.2
      trying := fun k => (seq k).trying
      holder_frozen := fun k => (seq k).holder_frozen
      holder_critical := fun k => (seq k).holder_critical
      reachable := fun k => (seq k).reachable }

/-! ### Single-waiter value-recurrence witness and theorem -/

/-- Witness for the single-waiter recurrence lemma in Lynch §10.9.3, Theorem 10.44:
a finite `p`-only prefix `toT` from `s` to `t`, a natural-indexed chain of nonempty
`p`-controlled grant-free blocks `block m` from `boundary m` to `boundary (m + 1)`
with `boundary 0 = t`, and a common cell value `value ∈ V` at all boundaries,
backed by the underlying ever-trying solo run `run` in which `h` stays frozen critical. -/
structure WaiterValueRecurrence (A : Machine M) (s : Config (cyclic M)) (h p : Fin n)
    {α : Type*} (cell : Config (cyclic M) → α) (V : Set α) where
  run : WaiterSoloRun A s h p
  idx : Nat → Nat
  idx_lt_succ : ∀ m, idx m < idx (m + 1)
  t : Config (cyclic M)
  toT : List (Label M)
  toT_exec : Execution (closed A (cyclic M)) s toT t
  toT_solo : SoloActions p toT
  toT_nonempty : toT ≠ []
  toT_noOutput : NoOutputActions toT
  toT_noGrant : NoGrantActions toT
  value : α
  value_mem : value ∈ V
  boundary : Nat → Config (cyclic M)
  boundary_zero : boundary 0 = t
  boundary_eq : ∀ m, boundary m = run.cfg (idx m)
  block : Nat → List (Label M)
  block_eq : ∀ m, block m = run.segment (idx m) (idx (m + 1))
  block_exec : ∀ m, Execution (closed A (cyclic M)) (boundary m) (block m) (boundary (m + 1))
  block_nonempty : ∀ m, block m ≠ []
  block_controlled : ∀ m, ControlledActions p (block m)
  block_noOutput : ∀ m, NoOutputActions (block m)
  block_noGrant : ∀ m, NoGrantActions (block m)
  boundary_value : ∀ m, cell (boundary m) = value
  boundary_trying : ∀ m, regionAt (cyclic M) (boundary m) p = .trying
  boundary_holder_frozen : ∀ m, HolderFrozen s (boundary m) h
  boundary_holder_critical : ∀ m, regionAt (cyclic M) (boundary m) h = .critical
  boundary_reachable : ∀ m, Reachable A (cyclic M) (boundary m)

theorem WaiterValueRecurrence.t_value {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} {cell : Config (cyclic M) → α} {V : Set α}
    (w : WaiterValueRecurrence A s h p cell V) :
    cell w.t = w.value :=
  w.boundary_zero ▸ w.boundary_value 0

theorem WaiterValueRecurrence.t_trying {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} {cell : Config (cyclic M) → α} {V : Set α}
    (w : WaiterValueRecurrence A s h p cell V) :
    regionAt (cyclic M) w.t p = .trying :=
  w.boundary_zero ▸ w.boundary_trying 0

theorem WaiterValueRecurrence.t_holder_frozen {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} {cell : Config (cyclic M) → α} {V : Set α}
    (w : WaiterValueRecurrence A s h p cell V) :
    HolderFrozen s w.t h :=
  w.boundary_zero ▸ w.boundary_holder_frozen 0

theorem WaiterValueRecurrence.t_holder_critical {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} {cell : Config (cyclic M) → α} {V : Set α}
    (w : WaiterValueRecurrence A s h p cell V) :
    regionAt (cyclic M) w.t h = .critical :=
  w.boundary_zero ▸ w.boundary_holder_critical 0

theorem WaiterValueRecurrence.t_reachable {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} {cell : Config (cyclic M) → α} {V : Set α}
    (w : WaiterValueRecurrence A s h p cell V) :
    Reachable A (cyclic M) w.t :=
  w.boundary_zero ▸ w.boundary_reachable 0

theorem WaiterValueRecurrence.block_solo {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} {cell : Config (cyclic M) → α} {V : Set α}
    (w : WaiterValueRecurrence A s h p cell V) (m : Nat) :
    SoloActions p (w.block m) :=
  fun a ha => (w.block_controlled m a ha).1

/-- Single-waiter value-recurrence construction for Lynch §10.9.3, Theorem 10.44. -/
noncomputable def waiter_value_recurrence {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} (cell : Config (cyclic M) → α) (V : Set α)
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hne : h ≠ p)
    (hcrit : regionAt (cyclic M) s h = .critical)
    (hrem : regionAt (cyclic M) s p = .remainder)
    (hV : V.Finite)
    (hcell : ∀ {as : List (Label M)} {u : Config (cyclic M)},
      Execution (closed A (cyclic M)) s as u → SoloActions p as → cell u ∈ V) :
    WaiterValueRecurrence A s h p cell V := by
  let run := waiter_solo_run hsol hreach hne hcrit hrem
  let hex := existsRecurringValue hV (fun k => cell (run.cfg k))
    (fun k => hcell (run.prefixFromS_exec k) (run.prefixFromS_solo k))
  let x : α := Classical.choose hex
  have hxSpec := Classical.choose_spec hex
  have hxV : x ∈ V := hxSpec.1
  have hfreq : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ cell (run.cfg k) = x := hxSpec.2
  let idx : Nat → Nat := recurringOccurrences (fun k => cell (run.cfg k)) x hfreq
  have hidx_lt : ∀ m, idx m < idx (m + 1) :=
    fun m => recurringOccurrences_lt_succ (fun k => cell (run.cfg k)) x hfreq m
  exact
    { run := run
      idx := idx
      idx_lt_succ := hidx_lt
      t := run.cfg (idx 0)
      toT := run.prefixFromS (idx 0)
      toT_exec := run.prefixFromS_exec (idx 0)
      toT_solo := run.prefixFromS_solo (idx 0)
      toT_nonempty := run.prefixFromS_nonempty (idx 0)
      toT_noOutput := run.prefixFromS_noOutput (idx 0)
      toT_noGrant := run.prefixFromS_noGrant (idx 0)
      value := x
      value_mem := hxV
      boundary := fun m => run.cfg (idx m)
      boundary_zero := rfl
      boundary_eq := fun _ => rfl
      block := fun m => run.segment (idx m) (idx (m + 1))
      block_eq := fun _ => rfl
      block_exec := fun m => run.segment_exec (Nat.le_of_lt (hidx_lt m))
      block_nonempty := fun m => run.segment_nonempty (hidx_lt m)
      block_controlled := fun m => run.segment_controlled (idx m) (idx (m + 1))
      block_noOutput := fun m => run.segment_noOutput (idx m) (idx (m + 1))
      block_noGrant := fun m => run.segment_noGrant (idx m) (idx (m + 1))
      boundary_value := fun m => recurringOccurrences_eq (fun k => cell (run.cfg k)) x hfreq m
      boundary_trying := fun m => run.trying (idx m)
      boundary_holder_frozen := fun m => run.holder_frozen (idx m)
      boundary_holder_critical := fun m => run.holder_critical (idx m)
      boundary_reachable := fun m => run.reachable (idx m) }

/-- Propositional existence form of `waiter_value_recurrence`. -/
theorem exists_waiter_value_recurrence {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} (cell : Config (cyclic M) → α) (V : Set α)
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hne : h ≠ p)
    (hcrit : regionAt (cyclic M) s h = .critical)
    (hrem : regionAt (cyclic M) s p = .remainder)
    (hV : V.Finite)
    (hcell : ∀ {as : List (Label M)} {u : Config (cyclic M)},
      Execution (closed A (cyclic M)) s as u → SoloActions p as → cell u ∈ V) :
    Nonempty (WaiterValueRecurrence A s h p cell V) :=
  ⟨waiter_value_recurrence cell V hsol hreach hne hcrit hrem hV hcell⟩

end DistributedAlgorithms.MutualExclusion

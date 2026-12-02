import DistributedAlgorithms.MutualExclusion.LockoutValueRecurrence
import Mathlib.Data.Fintype.Pigeonhole

namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay RegisterCount

variable {n : Nat} {M : Signature n}

/-! ### Execution concatenation and prefix-restricted executions -/

theorem appendFiniteExecutions {A : Machine M} {U : Collection M}
    {s t u : Config U} {as bs : List (Label M)}
    (h1 : Execution (closed A U) s as t)
    (h2 : Execution (closed A U) t bs u) :
    Execution (closed A U) s (as ++ bs) u :=
  match h1 with
  | .nil _ => h2
  | .cons st rest => .cons st (appendFiniteExecutions rest h2)

private theorem reachable_of_exec {A : Machine M} {s t : Config (cyclic M)}
    {bs : List (Label M)}
    (hreach : Reachable A (cyclic M) s)
    (exec' : Execution (closed A (cyclic M)) s bs t) :
    Reachable A (cyclic M) t := by
  obtain ⟨z, as, hinit, exec⟩ := hreach
  exact ⟨z, as ++ bs, hinit, appendFiniteExecutions exec exec'⟩

/-- Every action in `as` belongs to a process with index `< m`. -/
def PrefixActions (m : Nat) (as : List (Label M)) : Prop :=
  ∀ a ∈ as, a.1.val < m

/-- A finite execution from `s` to `t` using only actions of processes with index `< m`. -/
def PrefixExecution (A : Machine M) (m : Nat) (s : Config (cyclic M))
    (as : List (Label M)) (t : Config (cyclic M)) : Prop :=
  Execution (closed A (cyclic M)) s as t ∧ PrefixActions m as

theorem PrefixActions.nil (m : Nat) : PrefixActions (M := M) m [] := by
  intro _ h
  cases h

theorem PrefixActions.append {m : Nat} {as bs : List (Label M)}
    (ha : PrefixActions m as) (hb : PrefixActions m bs) :
    PrefixActions m (as ++ bs) := by
  intro a hmem
  rcases List.mem_append.mp hmem with h | h
  · exact ha a h
  · exact hb a h

theorem PrefixActions.mono {m₁ m₂ : Nat} {as : List (Label M)}
    (hle : m₁ ≤ m₂) (h : PrefixActions m₁ as) :
    PrefixActions m₂ as :=
  fun a ha => Nat.lt_of_lt_of_le (h a ha) hle

theorem PrefixActions.of_solo {m : Nat} {p : Fin n} {as : List (Label M)}
    (hsolo : SoloActions p as) (hp : p.val < m) :
    PrefixActions m as := by
  intro a ha
  have heq : a.1 = p := hsolo a ha
  rw [heq]
  exact hp

theorem PrefixExecution.nil (A : Machine M) (m : Nat) (s : Config (cyclic M)) :
    PrefixExecution A m s [] s :=
  ⟨.nil s, PrefixActions.nil m⟩

theorem PrefixExecution.append {A : Machine M} {m : Nat}
    {s t u : Config (cyclic M)} {as bs : List (Label M)}
    (h1 : PrefixExecution A m s as t) (h2 : PrefixExecution A m t bs u) :
    PrefixExecution A m s (as ++ bs) u :=
  ⟨appendFiniteExecutions h1.1 h2.1, h1.2.append h2.2⟩

theorem PrefixExecution.mono {A : Machine M} {m₁ m₂ : Nat}
    {s t : Config (cyclic M)} {as : List (Label M)}
    (hle : m₁ ≤ m₂) (h : PrefixExecution A m₁ s as t) :
    PrefixExecution A m₂ s as t :=
  ⟨h.1, h.2.mono hle⟩

theorem exec_frame_outside_prefix {A : Machine M} {m : Nat}
    {s t : Config (cyclic M)} {as : List (Label M)} {j : Fin n}
    (exec : Execution (closed A (cyclic M)) s as t)
    (hpref : PrefixActions m as) (hj : m ≤ j.val) :
    t.1.proc j = s.1.proc j ∧ t.2 j = s.2 j := by
  refine exec_frame_other exec ?_
  intro a ha heq
  have hlt : a.1.val < m := hpref a ha
  rw [heq] at hlt
  exact Nat.not_lt.mpr hj hlt

theorem exec_regionAt_outside_prefix {A : Machine M} {m : Nat}
    {s t : Config (cyclic M)} {as : List (Label M)} {j : Fin n}
    (exec : Execution (closed A (cyclic M)) s as t)
    (hpref : PrefixActions m as) (hj : m ≤ j.val) :
    regionAt (cyclic M) t j = regionAt (cyclic M) s j :=
  (exec_frame_outside_prefix exec hpref hj).2

theorem exec_frame_of_solo {A : Machine M} {p q : Fin n}
    {s t : Config (cyclic M)} {as : List (Label M)}
    (exec : Execution (closed A (cyclic M)) s as t)
    (hsolo : SoloActions p as) (hne : q ≠ p) :
    t.1.proc q = s.1.proc q ∧ t.2 q = s.2 q := by
  refine exec_frame_other exec ?_
  intro a ha heq
  exact hne (heq.symm.trans (hsolo a ha))

/-- Values of shared cell `x` reachable from `s` by finite executions
using only actors with index `< m` (including the empty execution). -/
def reachableCellValues (A : Machine M) (x : M.Var) (m : Nat)
    (s : Config (cyclic M)) : Set (M.Value x) :=
  { v | ∃ (as : List (Label M)) (u : Config (cyclic M)),
    Execution (closed A (cyclic M)) s as u ∧ PrefixActions m as ∧ u.1.heap x = v }

theorem heap_mem_reachableCellValues_self (A : Machine M) (x : M.Var) (m : Nat)
    (s : Config (cyclic M)) :
    s.1.heap x ∈ reachableCellValues A x m s :=
  ⟨[], s, .nil s, PrefixActions.nil m, rfl⟩

theorem heap_mem_reachableCellValues_of_exec {A : Machine M} {x : M.Var} {m : Nat}
    {s t : Config (cyclic M)} {as : List (Label M)}
    (exec : Execution (closed A (cyclic M)) s as t) (hpref : PrefixActions m as) :
    t.1.heap x ∈ reachableCellValues A x m s :=
  ⟨as, t, exec, hpref, rfl⟩

theorem reachableCellValues_mono_prefix {A : Machine M} {x : M.Var} {m₁ m₂ : Nat}
    {s : Config (cyclic M)} (hle : m₁ ≤ m₂) :
    reachableCellValues A x m₁ s ⊆ reachableCellValues A x m₂ s := by
  rintro v ⟨as, u, exec, hpref, rfl⟩
  exact ⟨as, u, exec, hpref.mono hle, rfl⟩

theorem reachableCellValues_mono_exec {A : Machine M} {x : M.Var} {m₁ m₂ : Nat}
    {s t : Config (cyclic M)} {as : List (Label M)}
    (exec : Execution (closed A (cyclic M)) s as t)
    (hpref : PrefixActions m₂ as) (hle : m₁ ≤ m₂) :
    reachableCellValues A x m₁ t ⊆ reachableCellValues A x m₂ s := by
  rintro v ⟨bs, u, exec', hpref', rfl⟩
  exact ⟨as ++ bs, u, appendFiniteExecutions exec exec', hpref.append (hpref'.mono hle), rfl⟩

theorem reachableCellValues_finite_of_exec {A : Machine M} {x : M.Var} {m₁ m₂ : Nat}
    {s t : Config (cyclic M)} {as : List (Label M)}
    (hfin : (reachableCellValues A x m₂ s).Finite)
    (exec : Execution (closed A (cyclic M)) s as t)
    (hpref : PrefixActions m₂ as) (hle : m₁ ≤ m₂) :
    (reachableCellValues A x m₁ t).Finite :=
  hfin.subset (reachableCellValues_mono_exec exec hpref hle)

/-! ### Count-indexed ordered cuts for Lynch §10.9.3, Theorem 10.44 -/

/-- Count-indexed cuts after introducing `0, 1, ..., m` processes from an idle
configuration `s`. Cut `0` is `s`, cut `1` is a solo `grant` of process `0`, and
for `1 ≤ j < m`, cut `j + 1` introduces process `j` via a single archived
`WaiterValueRecurrence` series anchored at `cut j`. -/
structure OrderedValueCuts (A : Machine M) (x : M.Var) (m : Nat)
    (s : Config (cyclic M)) where
  hm1 : 1 ≤ m
  hmn : m ≤ n
  cut : Nat → Config (cyclic M)
  cut_zero : cut 0 = s
  stepTrace : Nat → List (Label M)
  step_exec : ∀ j, j < m →
    Execution (closed A (cyclic M)) (cut j) (stepTrace j) (cut (j + 1))
  step_solo : ∀ (j : Nat) (hj : j < m),
    SoloActions ⟨j, Nat.lt_of_lt_of_le hj hmn⟩ (stepTrace j)
  grant_mem : ⟨⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩, .port .output .grant⟩ ∈ stepTrace 0
  cut1_crit0 : regionAt (cyclic M) (cut 1) ⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩ = .critical
  series : ∀ (j : Nat), 1 ≤ j → (hjm : j < m) →
    WaiterValueRecurrence A (cut j)
      ⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩
      ⟨j, Nat.lt_of_lt_of_le hjm hmn⟩
      (fun u => u.1.heap x)
      (reachableCellValues A x m s)
  series_t : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjm : j < m),
    (series j hj1 hjm).t = cut (j + 1)
  series_toT : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjm : j < m),
    (series j hj1 hjm).toT = stepTrace j

private structure CutState (A : Machine M) (x : M.Var) (m : Nat)
    (s : Config (cyclic M)) (h0 : 0 < n) (k : Nat) where
  cfg : Config (cyclic M)
  traceFromS : List (Label M)
  execFromS : Execution (closed A (cyclic M)) s traceFromS cfg
  prefixK : PrefixActions k traceFromS
  prefixM : PrefixActions m traceFromS
  crit0 : 1 ≤ k → regionAt (cyclic M) cfg ⟨0, h0⟩ = .critical

private noncomputable def buildWaiter
    {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hidle : Idle (cyclic M) s)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hfin : (reachableCellValues A x m s).Finite)
    {k : Nat} (hk : k + 1 < m)
    (prev : CutState A x m s (Nat.lt_of_lt_of_le hm1 hmn) (k + 1)) :
    WaiterValueRecurrence A prev.cfg
      ⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩
      ⟨k + 1, Nat.lt_of_lt_of_le hk hmn⟩
      (fun u => u.1.heap x)
      (reachableCellValues A x m s) :=
  waiter_value_recurrence (fun u => u.1.heap x) (reachableCellValues A x m s)
    hsol
    (reachable_of_exec hreach prev.execFromS)
    (fun heq => Nat.succ_ne_zero k (congrArg Fin.val heq).symm)
    (prev.crit0 (Nat.succ_le_succ (Nat.zero_le k)))
    ((exec_regionAt_outside_prefix prev.execFromS prev.prefixK (Nat.le_refl (k + 1))).trans
      (hidle ⟨k + 1, Nat.lt_of_lt_of_le hk hmn⟩))
    hfin
    (fun {_} {_} hexec hsolo =>
      heap_mem_reachableCellValues_of_exec
        (appendFiniteExecutions prev.execFromS hexec)
        (prev.prefixM.append (PrefixActions.of_solo hsolo hk)))

private noncomputable def nextCutState
    {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hidle : Idle (cyclic M) s)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hfin : (reachableCellValues A x m s).Finite)
    {k : Nat} (hk : k + 1 < m)
    (prev : CutState A x m s (Nat.lt_of_lt_of_le hm1 hmn) (k + 1)) :
    CutState A x m s (Nat.lt_of_lt_of_le hm1 hmn) (k + 2) :=
  let w := buildWaiter hsol hreach hidle hm1 hmn hfin hk prev
  { cfg := w.t
    traceFromS := prev.traceFromS ++ w.toT
    execFromS := appendFiniteExecutions prev.execFromS w.toT_exec
    prefixK := (prev.prefixK.mono (Nat.le_succ (k + 1))).append
      (PrefixActions.of_solo w.toT_solo (Nat.lt_succ_self (k + 1)))
    prefixM := prev.prefixM.append (PrefixActions.of_solo w.toT_solo hk)
    crit0 := fun _ => w.t_holder_critical }

private noncomputable def buildCutState
    {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hidle : Idle (cyclic M) s)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hfin : (reachableCellValues A x m s).Finite)
    (as0 : List (Label M)) (cut1 : Config (cyclic M))
    (hexec0 : Execution (closed A (cyclic M)) s as0 cut1)
    (hsolo0 : SoloActions ⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩ as0)
    (hcrit0 : regionAt (cyclic M) cut1 ⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩ = .critical) :
    (k : Nat) → CutState A x m s (Nat.lt_of_lt_of_le hm1 hmn) k
  | 0 =>
    { cfg := s
      traceFromS := []
      execFromS := .nil s
      prefixK := PrefixActions.nil 0
      prefixM := PrefixActions.nil m
      crit0 := fun h => absurd h (Nat.not_succ_le_zero 0) }
  | 1 =>
    { cfg := cut1
      traceFromS := as0
      execFromS := hexec0
      prefixK := PrefixActions.of_solo hsolo0 Nat.zero_lt_one
      prefixM := PrefixActions.of_solo hsolo0 hm1
      crit0 := fun _ => hcrit0 }
  | k + 2 =>
    if hk : k + 1 < m then
      nextCutState hsol hreach hidle hm1 hmn hfin hk
        (buildCutState hsol hreach hidle hm1 hmn hfin as0 cut1 hexec0 hsolo0 hcrit0 (k + 1))
    else
      let prev := buildCutState hsol hreach hidle hm1 hmn hfin as0 cut1 hexec0 hsolo0 hcrit0 (k + 1)
      { cfg := prev.cfg
        traceFromS := prev.traceFromS
        execFromS := prev.execFromS
        prefixK := prev.prefixK.mono (Nat.le_succ (k + 1))
        prefixM := prev.prefixM
        crit0 := fun _ => prev.crit0 (Nat.succ_le_succ (Nat.zero_le k)) }

private theorem buildCutState_succ_succ_cfg
    {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hidle : Idle (cyclic M) s)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hfin : (reachableCellValues A x m s).Finite)
    (as0 : List (Label M)) (cut1 : Config (cyclic M))
    (hexec0 : Execution (closed A (cyclic M)) s as0 cut1)
    (hsolo0 : SoloActions ⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩ as0)
    (hcrit0 : regionAt (cyclic M) cut1 ⟨0, Nat.lt_of_lt_of_le hm1 hmn⟩ = .critical)
    {k : Nat} (hk : k + 1 < m) :
    (buildCutState hsol hreach hidle hm1 hmn hfin as0 cut1 hexec0 hsolo0 hcrit0 (k + 2)).cfg =
      (buildWaiter hsol hreach hidle hm1 hmn hfin hk
        (buildCutState hsol hreach hidle hm1 hmn hfin as0 cut1 hexec0 hsolo0 hcrit0 (k + 1))).t := by
  simp only [buildCutState, dite_eq_left hk, nextCutState]

/-- Construct the count-indexed cuts introducing processes `0, ..., m - 1`
from an arbitrary reachable `Idle` configuration `s`. -/
noncomputable def ordered_value_cuts {A : Machine M} {x : M.Var} {m : Nat}
    {s : Config (cyclic M)}
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hidle : Idle (cyclic M) s)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hfin : (reachableCellValues A x m s).Finite) :
    OrderedValueCuts A x m s := by
  let h0 : 0 < n := Nat.lt_of_lt_of_le hm1 hmn
  let ex0 := lemma_10_29 hsol hreach hidle ⟨0, h0⟩
  let as0 : List (Label M) := Classical.choose ex0
  let ex0' := Classical.choose_spec ex0
  let cut1 : Config (cyclic M) := Classical.choose ex0'
  let hcut1 := Classical.choose_spec ex0'
  let state : (k : Nat) → CutState A x m s h0 k :=
    buildCutState hsol hreach hidle hm1 hmn hfin as0 cut1 hcut1.1 hcut1.2.1 hcut1.2.2.2
  let ser : ∀ (j : Nat), 1 ≤ j → (hjm : j < m) →
      WaiterValueRecurrence A (state j).cfg
        ⟨0, h0⟩ ⟨j, Nat.lt_of_lt_of_le hjm hmn⟩
        (fun u => u.1.heap x) (reachableCellValues A x m s) :=
    fun j hj1 hjm =>
      match j, hj1, hjm with
      | 0, hj1, _ => absurd hj1 (Nat.not_succ_le_zero 0)
      | k + 1, _, hjm =>
        buildWaiter hsol hreach hidle hm1 hmn hfin hjm (state (k + 1))
  let tr : Nat → List (Label M) := fun j =>
    match j with
    | 0 => as0
    | k + 1 =>
      if hjm : k + 1 < m then
        (ser (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hjm).toT
      else
        []
  refine
    { hm1 := hm1
      hmn := hmn
      cut := fun j => (state j).cfg
      cut_zero := rfl
      stepTrace := tr
      step_exec := ?_
      step_solo := ?_
      grant_mem := hcut1.2.2.1
      cut1_crit0 := hcut1.2.2.2
      series := ser
      series_t := ?_
      series_toT := ?_ }
  · intro j hj
    cases j with
    | zero => exact hcut1.1
    | succ k =>
      have hcfg : (ser (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hj).t =
          (state (k + 2)).cfg :=
        (buildCutState_succ_succ_cfg hsol hreach hidle hm1 hmn hfin
          as0 cut1 hcut1.1 hcut1.2.1 hcut1.2.2.2 hj).symm
      rw [← hcfg]
      dsimp only [tr]
      rw [dite_eq_left hj]
      exact (ser (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hj).toT_exec
  · intro j hj
    cases j with
    | zero => exact hcut1.2.1
    | succ k =>
      dsimp only [tr]
      rw [dite_eq_left hj]
      exact (ser (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hj).toT_solo
  · intro j hj1 hjm
    cases j with
    | zero => exact absurd hj1 (Nat.not_succ_le_zero 0)
    | succ k =>
      exact (buildCutState_succ_succ_cfg hsol hreach hidle hm1 hmn hfin
        as0 cut1 hcut1.1 hcut1.2.1 hcut1.2.2.2 hjm).symm
  · intro j hj1 hjm
    cases j with
    | zero => exact absurd hj1 (Nat.not_succ_le_zero 0)
    | succ k =>
      dsimp only [tr]
      rw [dite_eq_left hjm]

/-! ### Cut relations, path concatenation, framing, and collision -/

namespace OrderedValueCuts

variable {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}

/-- Concatenated trace from `C.cut i` to `C.cut j` (empty unless `i < j`). -/
def segment (C : OrderedValueCuts A x m s) (i : Nat) : Nat → List (Label M)
  | 0 => []
  | j + 1 => if i ≤ j then C.segment i j ++ C.stepTrace j else []

/-- Concatenated trace from `s = C.cut 0` to `C.cut j`. -/
def prefixTrace (C : OrderedValueCuts A x m s) (j : Nat) : List (Label M) :=
  C.segment 0 j

theorem segment_self (C : OrderedValueCuts A x m s) (i : Nat) :
    C.segment i i = [] := by
  cases i with
  | zero => rfl
  | succ k => exact ite_eq_right (Nat.not_succ_le_self k)

theorem segment_succ (C : OrderedValueCuts A x m s) {i j : Nat} (hij : i ≤ j) :
    C.segment i (j + 1) = C.segment i j ++ C.stepTrace j :=
  ite_eq_left hij

theorem segment_succ_self (C : OrderedValueCuts A x m s) (i : Nat) :
    C.segment i (i + 1) = C.stepTrace i := by
  rw [C.segment_succ (Nat.le_refl i), C.segment_self, List.nil_append]

theorem segment_append (C : OrderedValueCuts A x m s) {i j k : Nat}
    (hij : i ≤ j) (hjk : j ≤ k) :
    C.segment i j ++ C.segment j k = C.segment i k := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hij hjk)
    subst hj0
    subst hi0
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rw [C.segment_self, List.append_nil]
    · have hjk' : j ≤ k := Nat.le_of_lt_succ hlt
      have hik' : i ≤ k := Nat.le_trans hij hjk'
      rw [C.segment_succ hjk', C.segment_succ hik', ← List.append_assoc, ih hjk']

theorem prefixTrace_zero (C : OrderedValueCuts A x m s) :
    C.prefixTrace 0 = [] := rfl

theorem prefixTrace_succ (C : OrderedValueCuts A x m s) (j : Nat) :
    C.prefixTrace (j + 1) = C.prefixTrace j ++ C.stepTrace j :=
  C.segment_succ (Nat.zero_le j)

theorem prefixTrace_one (C : OrderedValueCuts A x m s) :
    C.prefixTrace 1 = C.stepTrace 0 :=
  C.segment_succ_self 0

theorem prefixTrace_append_segment (C : OrderedValueCuts A x m s) {i j : Nat}
    (hij : i ≤ j) :
    C.prefixTrace i ++ C.segment i j = C.prefixTrace j :=
  C.segment_append (Nat.zero_le i) hij

theorem segment_exec (C : OrderedValueCuts A x m s) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ m) :
    Execution (closed A (cyclic M)) (C.cut i) (C.segment i j) (C.cut j) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact .nil (C.cut 0)
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [C.segment_self]
      exact .nil (C.cut (j + 1))
    · have hij' : i ≤ j := Nat.le_of_lt_succ hlt
      rw [C.segment_succ hij']
      exact appendFiniteExecutions (ih hij' (Nat.le_of_succ_le hj)) (C.step_exec j hj)

theorem prefixTrace_exec (C : OrderedValueCuts A x m s) {j : Nat} (hj : j ≤ m) :
    Execution (closed A (cyclic M)) s (C.prefixTrace j) (C.cut j) := by
  simpa only [C.cut_zero, prefixTrace] using C.segment_exec (Nat.zero_le j) hj

theorem segment_actor_bounds (C : OrderedValueCuts A x m s) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ m) :
    ∀ a ∈ C.segment i j, i ≤ a.1.val ∧ a.1.val < j := by
  induction j with
  | zero =>
    intro a ha
    cases ha
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [C.segment_self]
      intro a ha
      cases ha
    · have hij' : i ≤ j := Nat.le_of_lt_succ hlt
      rw [C.segment_succ hij']
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · have ⟨hlo, hhi⟩ := ih hij' (Nat.le_of_succ_le hj) a h1
        exact ⟨hlo, Nat.lt_trans hhi (Nat.lt_succ_self j)⟩
      · have heq : a.1 = ⟨j, Nat.lt_of_lt_of_le hj C.hmn⟩ := C.step_solo j hj a h2
        rw [heq]
        exact ⟨hij', Nat.lt_succ_self j⟩

theorem segment_prefix (C : OrderedValueCuts A x m s) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ m) :
    PrefixActions j (C.segment i j) :=
  fun a ha => (C.segment_actor_bounds hij hj a ha).2

theorem prefixTrace_prefix (C : OrderedValueCuts A x m s) {j : Nat} (hj : j ≤ m) :
    PrefixActions j (C.prefixTrace j) :=
  C.segment_prefix (Nat.zero_le j) hj

theorem prefixTrace_prefixM (C : OrderedValueCuts A x m s) {j : Nat} (hj : j ≤ m) :
    PrefixActions m (C.prefixTrace j) :=
  (C.prefixTrace_prefix hj).mono hj

theorem prefixTrace_prefixExec (C : OrderedValueCuts A x m s) {j : Nat} (hj : j ≤ m) :
    PrefixExecution A j s (C.prefixTrace j) (C.cut j) :=
  ⟨C.prefixTrace_exec hj, C.prefixTrace_prefix hj⟩

theorem prefixTrace_prefixExecM (C : OrderedValueCuts A x m s) {j : Nat} (hj : j ≤ m) :
    PrefixExecution A m s (C.prefixTrace j) (C.cut j) :=
  ⟨C.prefixTrace_exec hj, C.prefixTrace_prefixM hj⟩

theorem stepTrace_nonempty (C : OrderedValueCuts A x m s) {j : Nat} (hj : j < m) :
    C.stepTrace j ≠ [] := by
  cases j with
  | zero =>
    intro hnil
    have hmem := C.grant_mem
    rw [hnil] at hmem
    cases hmem
  | succ k =>
    rw [← C.series_toT (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hj]
    exact (C.series (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hj).toT_nonempty

theorem stepTrace_noOutput (C : OrderedValueCuts A x m s) {j : Nat}
    (hj1 : 1 ≤ j) (hjm : j < m) :
    NoOutputActions (C.stepTrace j) := by
  rw [← C.series_toT j hj1 hjm]
  exact (C.series j hj1 hjm).toT_noOutput

theorem stepTrace_noGrant (C : OrderedValueCuts A x m s) {j : Nat}
    (hj1 : 1 ≤ j) (hjm : j < m) :
    NoGrantActions (C.stepTrace j) := by
  rw [← C.series_toT j hj1 hjm]
  exact (C.series j hj1 hjm).toT_noGrant

theorem segment_noOutput (C : OrderedValueCuts A x m s) {i j : Nat}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
    NoOutputActions (C.segment i j) := by
  induction j with
  | zero =>
    intro a ha
    cases ha
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [C.segment_self]
      intro a ha
      cases ha
    · have hij' : i ≤ j := Nat.le_of_lt_succ hlt
      rw [C.segment_succ hij']
      intro a ha p b
      rcases List.mem_append.mp ha with h1 | h2
      · exact ih hij' (Nat.le_of_succ_le hj) a h1 p b
      · exact C.stepTrace_noOutput (Nat.le_trans hi1 hij') hj a h2 p b

theorem segment_noGrant (C : OrderedValueCuts A x m s) {i j : Nat}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
    NoGrantActions (C.segment i j) :=
  fun a ha p => C.segment_noOutput hi1 hij hj a ha p .grant

theorem grant_mem_prefixTrace (C : OrderedValueCuts A x m s) {j : Nat} (hj1 : 1 ≤ j) :
    ⟨⟨0, Nat.lt_of_lt_of_le C.hm1 C.hmn⟩, .port .output .grant⟩ ∈ C.prefixTrace j := by
  rw [← C.prefixTrace_append_segment hj1, C.prefixTrace_one]
  exact List.mem_append.mpr (Or.inl C.grant_mem)

/-- Any two cuts `i ≤ j ≤ m` agree on local process and user state for every actor `p.val < i`. -/
theorem cut_agree_of_lt (C : OrderedValueCuts A x m s) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ m) {p : Fin n} (hp : p.val < i) :
    (C.cut j).1.proc p = (C.cut i).1.proc p ∧ (C.cut j).2 p = (C.cut i).2 p := by
  refine exec_frame_other (C.segment_exec hij hj) ?_
  intro a ha heq
  have hge : i ≤ a.1.val := (C.segment_actor_bounds hij hj a ha).1
  rw [heq] at hge
  exact Nat.not_lt.mpr hge hp

theorem cut_regionAt_of_lt (C : OrderedValueCuts A x m s) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ m) {p : Fin n} (hp : p.val < i) :
    regionAt (cyclic M) (C.cut j) p = regionAt (cyclic M) (C.cut i) p :=
  (C.cut_agree_of_lt hij hj hp).2

/-- Actors with `j ≤ p.val` have not yet acted by cut `j` and match `s`. -/
theorem cut_agree_s_of_ge (C : OrderedValueCuts A x m s) {j : Nat}
    (hj : j ≤ m) {p : Fin n} (hp : j ≤ p.val) :
    (C.cut j).1.proc p = s.1.proc p ∧ (C.cut j).2 p = s.2 p :=
  exec_frame_outside_prefix (C.prefixTrace_exec hj) (C.prefixTrace_prefix hj) hp

theorem cut_crit0 (C : OrderedValueCuts A x m s) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ m) :
    regionAt (cyclic M) (C.cut j) ⟨0, Nat.lt_of_lt_of_le C.hm1 C.hmn⟩ = .critical :=
  (C.cut_regionAt_of_lt hj1 hj Nat.zero_lt_one).trans C.cut1_crit0

/-- Every later cut `j ≥ p + 1` preserves waiter `p`'s local process and user state
from its archived parked series `C.series p`. -/
theorem cut_preserves_waiter (C : OrderedValueCuts A x m s) {p j : Nat}
    (hp1 : 1 ≤ p) (hpj : p + 1 ≤ j) (hj : j ≤ m) :
    (C.cut j).1.proc ⟨p, Nat.lt_of_lt_of_le (Nat.le_trans hpj hj) C.hmn⟩ =
      (C.series p hp1 (Nat.le_trans hpj hj)).t.1.proc
        ⟨p, Nat.lt_of_lt_of_le (Nat.le_trans hpj hj) C.hmn⟩ ∧
    (C.cut j).2 ⟨p, Nat.lt_of_lt_of_le (Nat.le_trans hpj hj) C.hmn⟩ =
      (C.series p hp1 (Nat.le_trans hpj hj)).t.2
        ⟨p, Nat.lt_of_lt_of_le (Nat.le_trans hpj hj) C.hmn⟩ := by
  rw [C.series_t p hp1 (Nat.le_trans hpj hj)]
  exact C.cut_agree_of_lt hpj hj (Nat.lt_succ_self p)

theorem cut_waiter_trying (C : OrderedValueCuts A x m s) {p j : Nat}
    (hp1 : 1 ≤ p) (hpj : p + 1 ≤ j) (hj : j ≤ m) :
    regionAt (cyclic M) (C.cut j)
      ⟨p, Nat.lt_of_lt_of_le (Nat.le_trans hpj hj) C.hmn⟩ = .trying :=
  (C.cut_preserves_waiter hp1 hpj hj).2.trans
    (C.series p hp1 (Nat.le_trans hpj hj)).t_trying

theorem cut_heap_mem (C : OrderedValueCuts A x m s) {j : Nat} (hj : j ≤ m) :
    (C.cut j).1.heap x ∈ reachableCellValues A x m s :=
  heap_mem_reachableCellValues_of_exec (C.prefixTrace_exec hj) (C.prefixTrace_prefixM hj)

theorem cut_reachable (C : OrderedValueCuts A x m s)
    (hreach : Reachable A (cyclic M) s) {j : Nat} (hj : j ≤ m) :
    Reachable A (cyclic M) (C.cut j) :=
  reachable_of_exec hreach (C.prefixTrace_exec hj)

end OrderedValueCuts

/-! ### Value collision via finite pigeonhole -/

/-- Threshold `N(k) = k * (k - 1) / 2 + 1` for Lynch §10.9.3, Theorem 10.44. -/
def lockoutN (k : Nat) : Nat :=
  k * (k - 1) / 2 + 1

theorem lockoutN_pos (k : Nat) : 1 ≤ lockoutN k :=
  Nat.succ_le_succ (Nat.zero_le _)

private theorem OrderedValueCuts.exists_collision_via {A : Machine M} {x : M.Var} {m k : Nat}
    {s : Config (cyclic M)} (C : OrderedValueCuts A x m s)
    {β : Type*} [Fintype β] (hcard : Fintype.card β ≤ k) (hm : lockoutN k + k ≤ m)
    (val : β → M.Value x)
    (map : ∀ (j : Nat), j ≤ m → { b : β // val b = (C.cut j).1.heap x }) :
    ∃ i j : Nat, lockoutN k ≤ i ∧ i < j ∧ j ≤ m ∧
      (C.cut i).1.heap x = (C.cut j).1.heap x := by
  let idx : Fin (k + 1) → Nat := fun c => lockoutN k + c.val
  have hidx_le : ∀ c : Fin (k + 1), idx c ≤ m := fun c =>
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ c.isLt) (lockoutN k)) hm
  let f : Fin (k + 1) → β := fun c => (map (idx c) (hidx_le c)).1
  have hlt : Fintype.card β < Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le hcard
  obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval : (C.cut (idx c₁)).1.heap x = (C.cut (idx c₂)).1.heap x :=
    ((map (idx c₁) (hidx_le c₁)).2.symm.trans (congrArg val heq)).trans
      (map (idx c₂) (hidx_le c₂)).2
  rcases Nat.lt_trichotomy c₁.val c₂.val with hlt' | heq' | hgt'
  · exact ⟨idx c₁, idx c₂, Nat.le_add_right _ _, Nat.add_lt_add_left hlt' _, hidx_le c₂, hval⟩
  · exact absurd (Fin.ext heq') hne
  · exact ⟨idx c₂, idx c₁, Nat.le_add_right _ _, Nat.add_lt_add_left hgt' _, hidx_le c₁, hval.symm⟩

/-- Collision among the `k + 1` cuts with indices `N(k) + c` (`c : Fin (k + 1)`)
when `reachableCellValues A x m s` has at most `k` values and `N(k) + k ≤ m`. -/
theorem OrderedValueCuts.exists_collision {A : Machine M} {x : M.Var} {m k : Nat}
    {s : Config (cyclic M)} (C : OrderedValueCuts A x m s)
    [Fintype (reachableCellValues A x m s)]
    (hcard : Fintype.card (reachableCellValues A x m s) ≤ k)
    (hm : lockoutN k + k ≤ m) :
    ∃ i j : Nat, lockoutN k ≤ i ∧ i < j ∧ j ≤ m ∧
      (C.cut i).1.heap x = (C.cut j).1.heap x :=
  C.exists_collision_via hcard hm Subtype.val
    (fun j hj => ⟨⟨(C.cut j).1.heap x, C.cut_heap_mem hj⟩, rfl⟩)

/-- Promote equality at cell `x` to equality of dependent heap functions
when `x` is the unique shared variable (`one : ∀ y : M.Var, y = x`). -/
theorem heap_eq_of_cell_eq_of_unique_var {x : M.Var}
    (one : ∀ y : M.Var, y = x) {s t : Config (cyclic M)}
    (hcell : s.1.heap x = t.1.heap x) :
    s.1.heap = t.1.heap := by
  funext y
  have hy : y = x := one y
  subst hy
  exact hcell

end DistributedAlgorithms.MutualExclusion

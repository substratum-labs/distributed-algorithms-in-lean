import DistributedAlgorithms.MutualExclusion.LockoutValueCuts

namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay RegisterCount

variable {n : Nat} {M : Signature n}

/-- Reachability from `s` to `u` using only actions of processes with index `< m`. -/
def PrefixReachable (A : Machine M) (m : Nat)
    (s u : Config (cyclic M)) : Prop :=
  ∃ as : List (Label M), PrefixExecution A m s as u

/-- Value-visiting ability of the driver cohort `< i` from any `< i`-reachable idle
shadow state to every cell value reachable from `s` under actors `< m`. -/
def ValueVisit (A : Machine M) (x : M.Var) (m i : Nat)
    (s : Config (cyclic M)) : Prop :=
  ∀ shadow : Config (cyclic M),
    PrefixReachable A i s shadow →
    Idle (cyclic M) shadow →
    ∀ v ∈ reachableCellValues A x m s, v ∈ reachableCellValues A x i shadow

/-- Every non-driver action (`i ≤ a.1.val`) in `as` is locally controlled (`Owned`)
by its process; equivalently, only drivers (`< i`) can take input or private user actions. -/
def NonDriverOwned (i : Nat) (as : List (Label M)) : Prop :=
  ∀ a ∈ as, i ≤ a.1.val → Owned a.1 a

/-- No action in `as` emits any port output reply to a non-driver (`i ≤ q.val`). -/
def NonDriverNoOutput (i : Nat) (as : List (Label M)) : Prop :=
  ∀ a ∈ as, ∀ (q : Fin n) (b : Reply), i ≤ q.val → a ≠ ⟨q, .port .output b⟩

/-- No action in `as` emits a `grant` reply to a non-driver (`i ≤ q.val`). -/
def NonDriverNoGrant (i : Nat) (as : List (Label M)) : Prop :=
  ∀ a ∈ as, ∀ q : Fin n, i ≤ q.val → a ≠ ⟨q, .port .output .grant⟩

theorem NonDriverOwned.user_lt_driver {i : Nat} {as : List (Label M)}
    (h : NonDriverOwned i as) :
    ∀ a ∈ as, ¬ Owned a.1 a → a.1.val < i := by
  intro a ha hnot
  by_contra hlt
  exact hnot (h a ha (Nat.not_lt.mp hlt))

theorem NonDriverOwned.of_prefix {i : Nat} {as : List (Label M)}
    (h : PrefixActions i as) : NonDriverOwned i as :=
  fun a ha hge => False.elim (Nat.not_lt.mpr hge (h a ha))

theorem NonDriverOwned.append {i : Nat} {as bs : List (Label M)}
    (ha : NonDriverOwned i as) (hb : NonDriverOwned i bs) :
    NonDriverOwned i (as ++ bs) := by
  intro a hmem hge
  rcases List.mem_append.mp hmem with h | h
  · exact ha a h hge
  · exact hb a h hge

theorem NonDriverNoOutput.of_prefix {i : Nat} {as : List (Label M)}
    (h : PrefixActions i as) : NonDriverNoOutput i as := by
  intro a ha q b hq heq
  have hlt : a.1.val < i := h a ha
  rw [heq] at hlt
  exact Nat.not_lt.mpr hq hlt

theorem NonDriverNoOutput.append {i : Nat} {as bs : List (Label M)}
    (ha : NonDriverNoOutput i as) (hb : NonDriverNoOutput i bs) :
    NonDriverNoOutput i (as ++ bs) := by
  intro a hmem q b hq
  rcases List.mem_append.mp hmem with h | h
  · exact ha a h q b hq
  · exact hb a h q b hq

theorem NonDriverNoGrant.of_noOutput {i : Nat} {as : List (Label M)}
    (h : NonDriverNoOutput i as) : NonDriverNoGrant i as :=
  fun a ha q hq => h a ha q .grant hq

/-- Trace guarantees for the finite initial drain of cut `i` replayed at cut `j`. -/
structure InitialDrainTrace (i j : Nat) (as : List (Label M)) : Prop where
  prefixI : PrefixActions i as
  prefixJ : PrefixActions j as
  nondriver_owned : NonDriverOwned i as
  nondriver_noOutput : NonDriverNoOutput i as
  nondriver_noGrant : NonDriverNoGrant i as

/-- Trace guarantees for one complete splicing round for drivers `< i` and middle
waiters `i ≤ p.val < j`. -/
structure RoundTrace (i j : Nat) (as : List (Label M)) : Prop where
  prefixJ : PrefixActions j as
  driver_try : ∀ d : Fin n, d.val < i → ⟨d, .port .input .tryEntry⟩ ∈ as
  waiter_owned : ∀ p : Fin n, i ≤ p.val → p.val < j → ∃ a ∈ as, Owned p a
  nondriver_owned : NonDriverOwned i as
  nondriver_noOutput : NonDriverNoOutput i as
  nondriver_noGrant : NonDriverNoGrant i as

/-- Sound boundary state invariant maintained across the initial drain, per-driver
try/drain visits, and per-waiter recurrence visits, indexed by each waiter's current
block index `idx p`. -/
structure SpliceState (A : Machine M) (x : M.Var) (m : Nat) (s : Config (cyclic M))
    (C : OrderedValueCuts A x m s) (i j : Nat) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    (idx : Fin n → Nat) (shadow actual : Config (cyclic M)) : Prop where
  shadow_reach : PrefixReachable A i s shadow
  shadow_idle : Idle (cyclic M) shadow
  driver_agree : AgreeOn (cyclic M) (fun p : Fin n => p.val < i) shadow actual
  waiter_agree : ∀ (p : Fin n) (hpi : i ≤ p.val) (hpj : p.val < j),
    actual.1.proc p =
      ((C.series p.val (Nat.le_trans hi1 hpi) (Nat.lt_of_lt_of_le hpj hjm)).boundary (idx p)).1.proc p ∧
    actual.2 p =
      ((C.series p.val (Nat.le_trans hi1 hpi) (Nat.lt_of_lt_of_le hpj hjm)).boundary (idx p)).2 p
  outsider_agree : ∀ p : Fin n, j ≤ p.val →
    actual.1.proc p = s.1.proc p ∧ actual.2 p = s.2 p
  outsider_rem : ∀ p : Fin n, j ≤ p.val →
    regionAt (cyclic M) actual p = .remainder
  actual_from_cut : PrefixReachable A j (C.cut j) actual

/-- Round boundary invariant when every middle waiter is aligned at block index `q`. -/
abbrev RoundBoundary (A : Machine M) (x : M.Var) (m : Nat) (s : Config (cyclic M))
    (C : OrderedValueCuts A x m s) (i j : Nat) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    (q : Nat) (shadow actual : Config (cyclic M)) : Prop :=
  SpliceState A x m s C i j hi1 hij hjm (fun _ => q) shadow actual

theorem SpliceState.driver_rem {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}
    {C : OrderedValueCuts A x m s} {i j : Nat} {hi1 : 1 ≤ i} {hij : i < j} {hjm : j ≤ m}
    {idx : Fin n → Nat} {shadow actual : Config (cyclic M)}
    (h : SpliceState A x m s C i j hi1 hij hjm idx shadow actual)
    {d : Fin n} (hd : d.val < i) :
    regionAt (cyclic M) actual d = .remainder :=
  (h.driver_agree.1 d hd).2.symm.trans (h.shadow_idle d)

theorem SpliceState.waiter_trying {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}
    {C : OrderedValueCuts A x m s} {i j : Nat} {hi1 : 1 ≤ i} {hij : i < j} {hjm : j ≤ m}
    {idx : Fin n → Nat} {shadow actual : Config (cyclic M)}
    (h : SpliceState A x m s C i j hi1 hij hjm idx shadow actual)
    {p : Fin n} (hpi : i ≤ p.val) (hpj : p.val < j) :
    regionAt (cyclic M) actual p = .trying :=
  (h.waiter_agree p hpi hpj).2.trans
    ((C.series p.val (Nat.le_trans hi1 hpi) (Nat.lt_of_lt_of_le hpj hjm)).boundary_trying (idx p))

theorem SpliceState.congr_idx {A : Machine M} {x : M.Var} {m : Nat} {s : Config (cyclic M)}
    {C : OrderedValueCuts A x m s} {i j : Nat} {hi1 : 1 ≤ i} {hij : i < j} {hjm : j ≤ m}
    {idx₁ idx₂ : Fin n → Nat} {shadow actual : Config (cyclic M)}
    (h : SpliceState A x m s C i j hi1 hij hjm idx₁ shadow actual)
    (heq : ∀ p : Fin n, i ≤ p.val → p.val < j → idx₁ p = idx₂ p) :
    SpliceState A x m s C i j hi1 hij hjm idx₂ shadow actual :=
  { h with
    waiter_agree := fun p hpi hpj => by
      rw [← heq p hpi hpj]
      exact h.waiter_agree p hpi hpj }

private theorem reachable_of_exec {A : Machine M} {s t : Config (cyclic M)}
    {as : List (Label M)} (hs : Reachable A (cyclic M) s)
    (exec : Execution (closed A (cyclic M)) s as t) :
    Reachable A (cyclic M) t := by
  obtain ⟨z, pref, hz, run⟩ := hs
  exact ⟨z, pref ++ as, hz, appendFiniteExecutions run exec⟩

private theorem actor_of_owned {p : Fin n} {a : Label M} (h : Owned p a) :
    a.1 = p := h.1

private theorem controlled_to_solo {p : Fin n} {as : List (Label M)}
    (h : ControlledActions p as) : SoloActions p as :=
  fun a ha => actor_of_owned (h a ha)

private def roundIdx (q k : Nat) (p : Fin n) : Nat :=
  if p.val < k then q + 1 else q

/-- Initial finite drain of `C.cut i`, replayed at `C.cut j` when both cuts share the same
cell value on the unique register `x`. Establishes the round-0 boundary with idle drivers
`< i`, middle waiters `i ≤ p.val < j` parked at block 0, and outsiders `≥ j` in remainder. -/
theorem initial_drain {A : Machine M} (sol : Solves A) {x : M.Var}
    (hsingle : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s) (hs_idle : Idle (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat}
    (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    (hheap : (C.cut i).1.heap x = (C.cut j).1.heap x) :
    ∃ (as : List (Label M)) (shadow actual : Config (cyclic M)),
      Execution (closed A (cyclic M)) (C.cut j) as actual ∧
      RoundBoundary A x m s C i j hi1 hij hjm 0 shadow actual ∧
      InitialDrainTrace i j as := by
  have hi_le_j : i ≤ j := Nat.le_of_lt hij
  have him : i ≤ m := Nat.le_trans hi_le_j hjm
  have hCutI : PrefixExecution A i s (C.prefixTrace i) (C.cut i) :=
    ⟨C.prefixTrace_exec him, C.prefixTrace_prefix him⟩
  have hReachI : Reachable A (cyclic M) (C.cut i) :=
    reachable_of_exec hs_reach hCutI.1
  obtain ⟨as, shadow, hDrainExec, hShadowIdle, hDrainActive⟩ := drain_to_idle sol hReachI
  have hPrefI : PrefixActions i as := by
    intro a ha
    by_contra hlt
    have hge : i ≤ a.1.val := Nat.not_lt.mp hlt
    have hreg : regionAt (cyclic M) (C.cut i) a.1 = regionAt (cyclic M) s a.1 :=
      (C.cut_agree_s_of_ge him hge).2
    exact hDrainActive a ha (hreg.trans (hs_idle a.1))
  have hAgreeCut : AgreeOn (cyclic M) (fun p : Fin n => p.val < i) (C.cut i) (C.cut j) := by
    refine ⟨?_, heap_eq_of_cell_eq_of_unique_var hsingle hheap⟩
    intro p hp
    have h := C.cut_agree_of_lt hi_le_j hjm hp
    exact ⟨h.1.symm, h.2.symm⟩
  obtain ⟨actual, hActualExec, hAgree, hFrame⟩ :=
    replay_exec_on hAgreeCut hDrainExec hPrefI
  have hPrefJ : PrefixActions j as := hPrefI.mono hi_le_j
  have hNdOut : NonDriverNoOutput i as := NonDriverNoOutput.of_prefix hPrefI
  refine ⟨as, shadow, actual, hActualExec, ?_,
    ⟨hPrefI, hPrefJ, NonDriverOwned.of_prefix hPrefI, hNdOut,
      NonDriverNoGrant.of_noOutput hNdOut⟩⟩
  refine
    { shadow_reach := ⟨C.prefixTrace i ++ as, hCutI.append ⟨hDrainExec, hPrefI⟩⟩
      shadow_idle := hShadowIdle
      driver_agree := hAgree
      waiter_agree := ?_
      outsider_agree := ?_
      outsider_rem := ?_
      actual_from_cut := ⟨as, hActualExec, hPrefJ⟩ }
  · intro p hpi hpj
    have hfr := hFrame p (Nat.not_lt.mpr hpi)
    have hpw := C.cut_preserves_waiter (Nat.le_trans hi1 hpi) hpj hjm
    rw [(C.series p.val (Nat.le_trans hi1 hpi) (Nat.lt_of_lt_of_le hpj hjm)).boundary_zero]
    exact ⟨hfr.1.trans hpw.1, hfr.2.trans hpw.2⟩
  · intro p hpj
    have hfr := hFrame p (Nat.not_lt.mpr (Nat.le_trans hi_le_j hpj))
    have hcs := C.cut_agree_s_of_ge hjm hpj
    exact ⟨hfr.1.trans hcs.1, hfr.2.trans hcs.2⟩
  · intro p hpj
    have hfr := hFrame p (Nat.not_lt.mpr (Nat.le_trans hi_le_j hpj))
    have hcs := C.cut_agree_s_of_ge hjm hpj
    exact (hfr.2.trans hcs.2).trans (hs_idle p)

/-- Schedule one real `tryEntry` input for driver `d` (`d.val < i`) from an idle shadow
state, drain `d` alone back to idle, and replay the solo driver fragment in `actual`. -/
theorem driver_try_drain {A : Machine M} (sol : Solves A) {x : M.Var} {m : Nat}
    {s : Config (cyclic M)} (hs_reach : Reachable A (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat} (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {idx : Fin n → Nat} {shadow actual : Config (cyclic M)}
    (hinv : SpliceState A x m s C i j hi1 hij hjm idx shadow actual)
    (d : Fin n) (hd : d.val < i) :
    ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
      Execution (closed A (cyclic M)) actual as actual' ∧
      SpliceState A x m s C i j hi1 hij hjm idx shadow' actual' ∧
      PrefixActions i as ∧
      ⟨d, .port .input .tryEntry⟩ ∈ as := by
  obtain ⟨shadow₁, hTryStep, _, hOtherRem, _⟩ := try_step_cyclic A (hinv.shadow_idle d)
  obtain ⟨pref, hPrefExec, hPrefAct⟩ := hinv.shadow_reach
  have hReach₁ : Reachable A (cyclic M) shadow₁ :=
    reachable_of_exec hs_reach (appendFiniteExecutions hPrefExec (.cons hTryStep (.nil shadow₁)))
  obtain ⟨drainAs, shadow₂, hDrainExec, hDrainIdle, hDrainActive⟩ := drain_to_idle sol hReach₁
  have hDrainSolo : SoloActions d drainAs := by
    intro a ha
    by_contra hne
    have hrem : regionAt (cyclic M) shadow₁ a.1 = .remainder :=
      (hOtherRem a.1 hne).trans (hinv.shadow_idle a.1)
    exact hDrainActive a ha hrem
  let as : List (Label M) := ⟨d, .port .input .tryEntry⟩ :: drainAs
  have hExecS : Execution (closed A (cyclic M)) shadow as shadow₂ :=
    .cons hTryStep hDrainExec
  have hSolo : SoloActions d as := by
    intro a ha
    change a ∈ (⟨d, .port .input .tryEntry⟩ : Label M) :: drainAs at ha
    rcases List.mem_cons.mp ha with rfl | h
    · rfl
    · exact hDrainSolo a h
  have hPrefI : PrefixActions i as := PrefixActions.of_solo hSolo hd
  obtain ⟨actual₂, hExecA, hAgree₂, hFrame₂⟩ :=
    replay_exec_on hinv.driver_agree hExecS hPrefI
  refine ⟨as, shadow₂, actual₂, hExecA, ?_, hPrefI, List.mem_cons_self⟩
  refine
    { shadow_reach := ⟨pref ++ as, appendFiniteExecutions hPrefExec hExecS, hPrefAct.append hPrefI⟩
      shadow_idle := hDrainIdle
      driver_agree := hAgree₂
      waiter_agree := ?_
      outsider_agree := ?_
      outsider_rem := ?_
      actual_from_cut := ?_ }
  · intro p hpi hpj
    have hfr := hFrame₂ p (Nat.not_lt.mpr hpi)
    have hwa := hinv.waiter_agree p hpi hpj
    exact ⟨hfr.1.trans hwa.1, hfr.2.trans hwa.2⟩
  · intro p hpj
    have hfr := hFrame₂ p (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt hij) hpj))
    have hoa := hinv.outsider_agree p hpj
    exact ⟨hfr.1.trans hoa.1, hfr.2.trans hoa.2⟩
  · intro p hpj
    have hfr := hFrame₂ p (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt hij) hpj))
    exact hfr.2.trans (hinv.outsider_rem p hpj)
  · obtain ⟨tr, htrExec, htrPref⟩ := hinv.actual_from_cut
    exact ⟨tr ++ as, appendFiniteExecutions htrExec hExecA,
      htrPref.append (hPrefI.mono (Nat.le_of_lt hij))⟩

/-- Finite sweep over all drivers `d.val < i`, giving every driver a real `tryEntry`
input and draining it back to remainder without disturbing non-drivers. -/
theorem driver_sweep {A : Machine M} (sol : Solves A) {x : M.Var} {m : Nat}
    {s : Config (cyclic M)} (hs_reach : Reachable A (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat} (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {idx : Fin n → Nat} {shadow actual : Config (cyclic M)}
    (hinv : SpliceState A x m s C i j hi1 hij hjm idx shadow actual) :
    ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
      Execution (closed A (cyclic M)) actual as actual' ∧
      SpliceState A x m s C i j hi1 hij hjm idx shadow' actual' ∧
      PrefixActions i as ∧
      ∀ d : Fin n, d.val < i → ⟨d, .port .input .tryEntry⟩ ∈ as := by
  have haux : ∀ k, k ≤ i →
      ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
        Execution (closed A (cyclic M)) actual as actual' ∧
        SpliceState A x m s C i j hi1 hij hjm idx shadow' actual' ∧
        PrefixActions i as ∧
        ∀ d : Fin n, d.val < k → ⟨d, .port .input .tryEntry⟩ ∈ as := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], shadow, actual, .nil actual, hinv, PrefixActions.nil i,
        fun d hd => False.elim (Nat.not_lt_zero d.val hd)⟩
    | succ k ih =>
      intro hk1
      obtain ⟨as₁, shadow₁, actual₁, hExec₁, hInv₁, hPref₁, hTry₁⟩ :=
        ih (Nat.le_of_succ_le hk1)
      have hkn : k < n :=
        Nat.lt_of_lt_of_le hk1 (Nat.le_trans (Nat.le_of_lt hij) (Nat.le_trans hjm C.hmn))
      let d₀ : Fin n := ⟨k, hkn⟩
      obtain ⟨as₂, shadow₂, actual₂, hExec₂, hInv₂, hPref₂, hTry₂⟩ :=
        driver_try_drain sol hs_reach C hi1 hij hjm hInv₁ d₀ hk1
      refine ⟨as₁ ++ as₂, shadow₂, actual₂, appendFiniteExecutions hExec₁ hExec₂, hInv₂,
        hPref₁.append hPref₂, ?_⟩
      intro d hd
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | heq
      · exact List.mem_append.mpr (Or.inl (hTry₁ d hlt))
      · have hd0 : d = d₀ := Fin.ext heq
        rw [hd0]
        exact List.mem_append.mpr (Or.inr hTry₂)
  exact haux i (Nat.le_refl i)

/-- One driver-plus-waiter visit for middle actor `p` (`i ≤ p.val < j`): drive the shadow
to `p`'s recurring shared value using `visit`, replay in `actual`, replay `p`'s next
nonempty controlled recurrence block via `replay_solo`, then drain the shadow back to
idle and replay the drain. -/
theorem waiter_visit {A : Machine M} (sol : Solves A) {x : M.Var}
    (hsingle : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat} (visit : ValueVisit A x m i s) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {idx : Fin n → Nat} {shadow actual : Config (cyclic M)}
    (hinv : SpliceState A x m s C i j hi1 hij hjm idx shadow actual)
    (p : Fin n) (hpi : i ≤ p.val) (hpj : p.val < j) :
    ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
      Execution (closed A (cyclic M)) actual as actual' ∧
      SpliceState A x m s C i j hi1 hij hjm
        (Function.update idx p (idx p + 1)) shadow' actual' ∧
      PrefixActions j as ∧
      (∃ a ∈ as, Owned p a) ∧
      NonDriverOwned i as ∧
      NonDriverNoOutput i as ∧
      NonDriverNoGrant i as := by
  have hp1 : 1 ≤ p.val := Nat.le_trans hi1 hpi
  have hpm : p.val < m := Nat.lt_of_lt_of_le hpj hjm
  let w := C.series p.val hp1 hpm
  let r := idx p
  have hv : w.value ∈ reachableCellValues A x i shadow :=
    visit shadow hinv.shadow_reach hinv.shadow_idle w.value w.value_mem
  obtain ⟨toValAs, shadow₁, hToValExec, hToValPref, hToValHeap⟩ := hv
  obtain ⟨actual₁, hActualToVal, hAgree₁, hFrame₁⟩ :=
    replay_exec_on hinv.driver_agree hToValExec hToValPref
  have hSame₁ : SameView (cyclic M) p (w.boundary r) actual₁ := by
    have hfr := hFrame₁ p (Nat.not_lt.mpr hpi)
    have hwa := hinv.waiter_agree p hpi hpj
    have hcell : (w.boundary r).1.heap x = actual₁.1.heap x := by
      calc
        (w.boundary r).1.heap x = w.value := w.boundary_value r
        _ = shadow₁.1.heap x := hToValHeap.symm
        _ = actual₁.1.heap x := congrArg (fun h => h x) hAgree₁.2
    exact ⟨(hfr.1.trans hwa.1).symm, (hfr.2.trans hwa.2).symm,
      heap_eq_of_cell_eq_of_unique_var hsingle hcell⟩
  have hBlockSolo : SoloActions p (w.block r) := controlled_to_solo (w.block_controlled r)
  obtain ⟨actual₂, hActualBlock, hSame₂, hFrame₂⟩ :=
    replay_solo hSame₁ (w.block_exec r) hBlockSolo
  have hAgree₂ : AgreeOn (cyclic M) (fun q : Fin n => q.val < i) shadow₁ actual₂ := by
    refine ⟨?_, ?_⟩
    · intro q hq
      have hne : q ≠ p := by
        intro heq
        rw [heq] at hq
        exact Nat.not_lt.mpr hpi hq
      have hfr := hFrame₂ q hne
      have hag := hAgree₁.1 q hq
      exact ⟨hag.1.trans hfr.1.symm, hag.2.trans hfr.2.symm⟩
    · have hcell : shadow₁.1.heap x = actual₂.1.heap x := by
        calc
          shadow₁.1.heap x = w.value := hToValHeap
          _ = (w.boundary (r + 1)).1.heap x := (w.boundary_value (r + 1)).symm
          _ = actual₂.1.heap x := congrArg (fun h => h x) hSame₂.2.2
      exact heap_eq_of_cell_eq_of_unique_var hsingle hcell
  obtain ⟨pref, hPrefExec, hPrefAct⟩ := hinv.shadow_reach
  have hReach₁ : Reachable A (cyclic M) shadow₁ :=
    reachable_of_exec hs_reach (appendFiniteExecutions hPrefExec hToValExec)
  obtain ⟨drainAs, shadow₂, hDrainExec, hDrainIdle, hDrainActive⟩ := drain_to_idle sol hReach₁
  have hDrainPref : PrefixActions i drainAs := by
    intro a ha
    by_contra hlt
    have hge : i ≤ a.1.val := Nat.not_lt.mp hlt
    have hreg : regionAt (cyclic M) shadow₁ a.1 = regionAt (cyclic M) shadow a.1 :=
      exec_regionAt_outside_prefix hToValExec hToValPref hge
    exact hDrainActive a ha (hreg.trans (hinv.shadow_idle a.1))
  obtain ⟨actual₃, hActualDrain, hAgree₃, hFrame₃⟩ :=
    replay_exec_on hAgree₂ hDrainExec hDrainPref
  let as : List (Label M) := toValAs ++ (w.block r ++ drainAs)
  have hExecA : Execution (closed A (cyclic M)) actual as actual₃ :=
    appendFiniteExecutions hActualToVal (appendFiniteExecutions hActualBlock hActualDrain)
  have hPrefJ : PrefixActions j as :=
    (hToValPref.mono (Nat.le_of_lt hij)).append
      ((PrefixActions.of_solo hBlockSolo hpj).append (hDrainPref.mono (Nat.le_of_lt hij)))
  have hWaiterOwned : ∃ a ∈ as, Owned p a := by
    cases hblk : w.block r with
    | nil => exact False.elim (w.block_nonempty r hblk)
    | cons a rest =>
      have ha : a ∈ w.block r := hblk ▸ List.mem_cons_self
      exact ⟨a, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl ha))),
        w.block_controlled r a ha⟩
  have hBlockNdOwned : NonDriverOwned i (w.block r) := by
    intro a ha _
    have hown : Owned p a := w.block_controlled r a ha
    have hact : a.1 = p := actor_of_owned hown
    rw [hact]
    exact hown
  have hNdOwned : NonDriverOwned i as :=
    (NonDriverOwned.of_prefix hToValPref).append
      (hBlockNdOwned.append (NonDriverOwned.of_prefix hDrainPref))
  have hBlockNdOut : NonDriverNoOutput i (w.block r) :=
    fun a ha q b _ => w.block_noOutput r a ha q b
  have hNdOut : NonDriverNoOutput i as :=
    (NonDriverNoOutput.of_prefix hToValPref).append
      (hBlockNdOut.append (NonDriverNoOutput.of_prefix hDrainPref))
  refine ⟨as, shadow₂, actual₃, hExecA, ?_, hPrefJ, hWaiterOwned, hNdOwned, hNdOut,
    NonDriverNoGrant.of_noOutput hNdOut⟩
  refine
    { shadow_reach :=
        ⟨pref ++ (toValAs ++ drainAs),
          appendFiniteExecutions hPrefExec (appendFiniteExecutions hToValExec hDrainExec),
          hPrefAct.append (hToValPref.append hDrainPref)⟩
      shadow_idle := hDrainIdle
      driver_agree := hAgree₃
      waiter_agree := ?_
      outsider_agree := ?_
      outsider_rem := ?_
      actual_from_cut := ?_ }
  · intro q hqi hqj
    have hfr3 := hFrame₃ q (Nat.not_lt.mpr hqi)
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self]
      exact ⟨hfr3.1.trans hSame₂.1.symm, hfr3.2.trans hSame₂.2.1.symm⟩
    · rw [Function.update_of_ne hqp]
      have hfr2 := hFrame₂ q hqp
      have hfr1 := hFrame₁ q (Nat.not_lt.mpr hqi)
      have hwa := hinv.waiter_agree q hqi hqj
      exact ⟨hfr3.1.trans (hfr2.1.trans (hfr1.1.trans hwa.1)),
        hfr3.2.trans (hfr2.2.trans (hfr1.2.trans hwa.2))⟩
  · intro q hqj
    have hqi : i ≤ q.val := Nat.le_trans (Nat.le_of_lt hij) hqj
    have hqp : q ≠ p := fun heq => Nat.not_lt.mpr hqj (heq ▸ hpj)
    have hfr3 := hFrame₃ q (Nat.not_lt.mpr hqi)
    have hfr2 := hFrame₂ q hqp
    have hfr1 := hFrame₁ q (Nat.not_lt.mpr hqi)
    have hoa := hinv.outsider_agree q hqj
    exact ⟨hfr3.1.trans (hfr2.1.trans (hfr1.1.trans hoa.1)),
      hfr3.2.trans (hfr2.2.trans (hfr1.2.trans hoa.2))⟩
  · intro q hqj
    have hqi : i ≤ q.val := Nat.le_trans (Nat.le_of_lt hij) hqj
    have hqp : q ≠ p := fun heq => Nat.not_lt.mpr hqj (heq ▸ hpj)
    have hfr3 := hFrame₃ q (Nat.not_lt.mpr hqi)
    have hfr2 := hFrame₂ q hqp
    have hfr1 := hFrame₁ q (Nat.not_lt.mpr hqi)
    exact hfr3.2.trans (hfr2.2.trans (hfr1.2.trans (hinv.outsider_rem q hqj)))
  · obtain ⟨tr, htrExec, htrPref⟩ := hinv.actual_from_cut
    exact ⟨tr ++ as, appendFiniteExecutions htrExec hExecA, htrPref.append hPrefJ⟩

/-- Finite fold over all middle waiters `i ≤ p.val < j`, advancing every waiter's
recurrence block index from `q` to `q + 1` with a genuine `Owned` step and no outputs. -/
theorem waiter_sweep {A : Machine M} (sol : Solves A) {x : M.Var}
    (hsingle : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat} (visit : ValueVisit A x m i s) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {q : Nat} {shadow actual : Config (cyclic M)}
    (hinv : RoundBoundary A x m s C i j hi1 hij hjm q shadow actual) :
    ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
      Execution (closed A (cyclic M)) actual as actual' ∧
      RoundBoundary A x m s C i j hi1 hij hjm (q + 1) shadow' actual' ∧
      PrefixActions j as ∧
      (∀ p : Fin n, i ≤ p.val → p.val < j → ∃ a ∈ as, Owned p a) ∧
      NonDriverOwned i as ∧
      NonDriverNoOutput i as ∧
      NonDriverNoGrant i as := by
  have haux : ∀ d, i + d ≤ j →
      ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
        Execution (closed A (cyclic M)) actual as actual' ∧
        SpliceState A x m s C i j hi1 hij hjm (roundIdx q (i + d)) shadow' actual' ∧
        PrefixActions j as ∧
        (∀ p : Fin n, i ≤ p.val → p.val < i + d → ∃ a ∈ as, Owned p a) ∧
        NonDriverOwned i as ∧
        NonDriverNoOutput i as ∧
        NonDriverNoGrant i as := by
    intro d
    induction d with
    | zero =>
      intro _
      have hNdOut := NonDriverNoOutput.of_prefix (PrefixActions.nil (M := M) i)
      refine ⟨[], shadow, actual, .nil actual, ?_, PrefixActions.nil j,
        ?_, NonDriverOwned.of_prefix (PrefixActions.nil i), hNdOut,
        NonDriverNoGrant.of_noOutput hNdOut⟩
      · exact hinv.congr_idx (fun p hpi _ => (ite_eq_right (Nat.not_lt.mpr hpi)).symm)
      · intro p hpi hlt
        exact False.elim (Nat.not_lt.mpr hpi hlt)
    | succ d ih =>
      intro hd1
      have hd : i + d ≤ j := Nat.le_trans (Nat.le_succ (i + d)) hd1
      obtain ⟨as₁, shadow₁, actual₁, hExec₁, hInv₁, hPref₁, hOwned₁, hNdOwned₁, hNdOut₁, _⟩ :=
        ih hd
      have hkn : i + d < n := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hd1 hjm) C.hmn
      let p₀ : Fin n := ⟨i + d, hkn⟩
      obtain ⟨as₂, shadow₂, actual₂, hExec₂, hInv₂, hPref₂, hOwned₂, hNdOwned₂, hNdOut₂, _⟩ :=
        waiter_visit sol hsingle hs_reach C visit hi1 hij hjm hInv₁ p₀ (Nat.le_add_right i d) hd1
      have hInv₂' :
          SpliceState A x m s C i j hi1 hij hjm (roundIdx q (i + (d + 1))) shadow₂ actual₂ := by
        refine hInv₂.congr_idx ?_
        intro p _ _
        by_cases h : p = p₀
        · subst h
          rw [Function.update_self]
          have hr0 : roundIdx q (i + d) p₀ = q := ite_eq_right (Nat.lt_irrefl (i + d))
          rw [hr0]
          exact (ite_eq_left (Nat.lt_succ_self (i + d))).symm
        · rw [Function.update_of_ne h]
          have hne : p.val ≠ i + d := fun hv => h (Fin.ext hv)
          by_cases hlt : p.val < i + d
          · exact (ite_eq_left hlt).trans (ite_eq_left (Nat.lt_succ_of_lt hlt)).symm
          · have hlt' : ¬ (p.val < i + (d + 1)) := by
              intro hlt1
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt1) with h1 | h2
              · exact hlt h1
              · exact hne h2
            exact (ite_eq_right hlt).trans (ite_eq_right hlt').symm
      have hNdOut := hNdOut₁.append hNdOut₂
      refine ⟨as₁ ++ as₂, shadow₂, actual₂, appendFiniteExecutions hExec₁ hExec₂, hInv₂',
        hPref₁.append hPref₂, ?_, hNdOwned₁.append hNdOwned₂, hNdOut,
        NonDriverNoGrant.of_noOutput hNdOut⟩
      intro p hpi hp1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp1) with hlt | heq
      · obtain ⟨a, ha, hown⟩ := hOwned₁ p hpi hlt
        exact ⟨a, List.mem_append.mpr (Or.inl ha), hown⟩
      · have hp0 : p = p₀ := Fin.ext heq
        rw [hp0]
        obtain ⟨a, ha, hown⟩ := hOwned₂
        exact ⟨a, List.mem_append.mpr (Or.inr ha), hown⟩
  have hij_add : i + (j - i) = j := Nat.add_sub_of_le (Nat.le_of_lt hij)
  obtain ⟨as, shadow', actual', hExec, hInv', hPref, hOwned, hNdOwned, hNdOut, hNdGrant⟩ :=
    haux (j - i) (Nat.le_of_eq hij_add)
  refine ⟨as, shadow', actual', hExec, ?_, hPref, ?_, hNdOwned, hNdOut, hNdGrant⟩
  · refine hInv'.congr_idx ?_
    intro p _ hpj
    rw [← hij_add] at hpj
    exact ite_eq_left hpj
  · intro p hpi hpj
    rw [← hij_add] at hpj
    exact hOwned p hpi hpj

/-- One complete finite splicing round for Lynch §10.9.3, Theorem 10.44:
1. Each driver `< i` takes a real `tryEntry` input and drains back to idle.
2. Each middle waiter `i ≤ p.val < j` is visited once via `visit`, takes its next
   nonempty controlled grant-free recurrence block, and the driver shadow drains back to idle.
3. The actual execution advances from round boundary `q` to round boundary `q + 1` with
   full trace witnesses in `RoundTrace i j as`. -/
theorem splice_round {A : Machine M} (sol : Solves A) {x : M.Var}
    (hsingle : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat} (visit : ValueVisit A x m i s) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {q : Nat} {shadow actual : Config (cyclic M)}
    (hinv : RoundBoundary A x m s C i j hi1 hij hjm q shadow actual) :
    ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
      Execution (closed A (cyclic M)) actual as actual' ∧
      RoundBoundary A x m s C i j hi1 hij hjm (q + 1) shadow' actual' ∧
      RoundTrace i j as := by
  obtain ⟨as₁, shadow₁, actual₁, hExec₁, hInv₁, hPref₁, hTry₁⟩ :=
    driver_sweep sol hs_reach C hi1 hij hjm hinv
  obtain ⟨as₂, shadow₂, actual₂, hExec₂, hInv₂, hPref₂, hOwned₂, hNdOwned₂, hNdOut₂, _⟩ :=
    waiter_sweep sol hsingle hs_reach C visit hi1 hij hjm hInv₁
  have hNdOut := (NonDriverNoOutput.of_prefix hPref₁).append hNdOut₂
  refine ⟨as₁ ++ as₂, shadow₂, actual₂, appendFiniteExecutions hExec₁ hExec₂, hInv₂, ?_⟩
  refine
    { prefixJ := (hPref₁.mono (Nat.le_of_lt hij)).append hPref₂
      driver_try := fun d hd => List.mem_append.mpr (Or.inl (hTry₁ d hd))
      waiter_owned := fun p hpi hpj => by
        obtain ⟨a, ha, hown⟩ := hOwned₂ p hpi hpj
        exact ⟨a, List.mem_append.mpr (Or.inr ha), hown⟩
      nondriver_owned := (NonDriverOwned.of_prefix hPref₁).append hNdOwned₂
      nondriver_noOutput := hNdOut
      nondriver_noGrant := NonDriverNoGrant.of_noOutput hNdOut }

end DistributedAlgorithms.MutualExclusion

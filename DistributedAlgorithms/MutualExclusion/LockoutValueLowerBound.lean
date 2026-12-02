import DistributedAlgorithms.IOA.ExecutionBlocks
import DistributedAlgorithms.MutualExclusion.LockoutValueSplice
import DistributedAlgorithms.MutualExclusion.BoundedBypass

namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay RegisterCount

variable {n : Nat} {M : Signature n}

/-! ### Global reachable cell values -/

/-- All values taken by shared cell `x` across configurations reachable in `closed A (cyclic M)`. -/
def globalReachableCellValues (A : Machine M) (x : M.Var) : Set (M.Value x) :=
  { v | ∃ s : Config (cyclic M), Reachable A (cyclic M) s ∧ s.1.heap x = v }

/-! ### Fixed-flag lifting from `cyclic M` into `returning M` -/

/-- Fixed `returning M` flags marking drivers `< i` as active (`true`) and all
non-drivers `≥ i` as retired (`false`). -/
def driverFlags (i : Nat) : Fin n → Bool :=
  fun p => decide (p.val < i)

/-- Any single transition whose non-owned (user) actions belong only to processes with
flag `true` lifts into `returning M` preserving the exact flag assignment. -/
theorem lift_fixed_flags_step {A : Machine M} {U : Collection M} {s t : Config U}
    {a : Label M} {flags : Fin n → Bool}
    (st : (closed A U).step s a t)
    (hflag : ¬ Owned a.1 a → flags a.1 = true) :
    (closed A (returning M)).step (copyState U s flags) a (copyState U t flags) := by
  obtain ⟨p, op⟩ := a
  obtain ⟨sys, usr, away⟩ := st
  have frame : ∀ q, q ≠ p → (copyState U t flags).2 q = (copyState U s flags).2 q := by
    intro q hne
    exact Prod.ext (congrArg U.region (away q hne)) rfl
  cases op with
  | port d b =>
    refine ⟨sys, ?_, frame⟩
    cases d with
    | input =>
      have hsend := U.sends usr
      have htrue : flags p = true := hflag (fun h => Bool.noConfusion h.2)
      exact ⟨hsend.1, hsend.2, fun _ => htrue, id⟩
    | output =>
      exact ⟨U.receives usr, id⟩
  | user _ =>
    have htrue : flags p = true := hflag (fun h => Bool.noConfusion h.2)
    exact ⟨sys, ⟨htrue, U.silent usr⟩, frame⟩
  | _ =>
    exact ⟨sys, Prod.ext (congrArg U.region usr) rfl, frame⟩

/-- A finite execution whose non-owned actions belong only to processes with flag `true`
lifts into `returning M` with the same labels and fixed flags. -/
theorem lift_fixed_flags_exec {A : Machine M} {U : Collection M} {s t : Config U}
    {as : List (Label M)} {flags : Fin n → Bool}
    (run : Execution (closed A U) s as t)
    (hflags : ∀ a ∈ as, ¬ Owned a.1 a → flags a.1 = true) :
    Execution (closed A (returning M)) (copyState U s flags) as (copyState U t flags) := by
  induction run with
  | nil _ => exact .nil _
  | cons st _ ih =>
    refine .cons (lift_fixed_flags_step st (hflags _ (List.Mem.head _))) ?_
    exact ih (fun a ha => hflags a (List.Mem.tail _ ha))

/-! ### List indexing and task-disabling helpers -/

private theorem exists_index_of_mem_map_fst {α β : Type*} {xs : List (α × β)} {a : α}
    (h : a ∈ xs.map Prod.fst) :
    ∃ (idx : Nat) (t : β), idx < xs.length ∧ xs[idx]? = some (a, t) := by
  induction xs with
  | nil => cases h
  | cons p tl ih =>
    rcases p with ⟨a', t'⟩
    cases h with
    | head => exact ⟨0, t', Nat.zero_lt_succ _, rfl⟩
    | tail _ htl =>
      obtain ⟨idx, t, hlt, hget⟩ := ih htl
      exact ⟨idx + 1, t, Nat.succ_lt_succ hlt, hget⟩

private theorem mem_map_fst_of_getElem?_eq_some {α β : Type*} {xs : List (α × β)}
    {idx : Nat} {a : α} {t : β} (h : xs[idx]? = some (a, t)) :
    a ∈ xs.map Prod.fst := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons p tl ih =>
    rcases p with ⟨a', t'⟩
    cases idx with
    | zero =>
      simp at h
      rw [← h.1]
      exact List.Mem.head _
    | succ idx =>
      exact List.Mem.tail _ (ih h)

private theorem not_task_enabled_of_no_step {S Act : Type} {A : Automaton S Act}
    {P : TaskPartition A} {c : P.Task} {s : S}
    (h : ∀ a t, P.member c a → ¬ A.step s a t) :
    ¬ P.Enabled c s := by
  rintro ⟨a, t, hm, hstep⟩
  exact h a t hm hstep

private theorem enabled_of_owned_step {A : Machine M} {U : Collection M}
    {s t : Config U} {p : Fin n} {a : Label M}
    (hown : Owned p a) (hstep : (closed A U).step s a t) :
    Enabled A U s p :=
  ⟨a, t, hown, hstep⟩

private theorem not_task_enabled_process {A : Machine M} {U : Collection M}
    {s : Config U} {p : Fin n}
    (hdis : ¬ Enabled A U s p) :
    ¬ (tasks A U).Enabled (p, true) s :=
  not_task_enabled_of_no_step fun _ _ hmem hstep =>
    hdis (enabled_of_owned_step ((Prod.mk.injEq ..).mp hmem) hstep)

private theorem not_task_enabled_retired_user {A : Machine M}
    {s : Config (returning M)} {p : Fin n}
    (hflag : (s.2 p).2 = false)
    (hncrit : regionAt (returning M) s p ≠ .critical) :
    ¬ (tasks A (returning M)).Enabled (p, false) s := by
  refine not_task_enabled_of_no_step fun a t hmem hstep => ?_
  obtain ⟨q, op⟩ := a
  have hpair : q = p ∧ processOp op = false := (Prod.mk.injEq ..).mp hmem
  rcases hpair with ⟨rfl, hop⟩
  cases op with
  | port d b =>
    cases d with
    | input =>
      cases b with
      | tryEntry => exact Bool.noConfusion (hflag.symm.trans (hstep.2.1.2.2.1 rfl))
      | release => exact hncrit hstep.2.1.1
    | output => exact Bool.noConfusion hop
  | user _ => exact Bool.noConfusion (hflag.symm.trans hstep.2.1.1)
  | _ => exact Bool.noConfusion hop

/-! ### `HoldersReturn` from cofinal non-critical boundaries -/

private theorem critical_step_or_release {A : Machine M} {U : Collection M}
    (sol : Solves A) {r : Path (Config U) (Label M)}
    (run : r.IsExecution (closed A U)) {k : Nat} {p : Fin n}
    (hcrit : At r k p = .critical) :
    (∃ t, r.events.get? k = some (⟨p, .port .input .release⟩, t)) ∨
      At r (k + 1) p = .critical := by
  cases he : r.events.get? k with
  | none =>
    right
    simpa [At, Path.stateAt, he] using hcrit
  | some ev =>
    rcases ev with ⟨⟨q, op⟩, t⟩
    have hstep : (closed A U).step (r.stateAt k) ⟨q, op⟩ t := run.2 k ⟨q, op⟩ t he
    have hstate : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
    by_cases hqp : p = q
    · subst hqp
      cases op with
      | port d b =>
        cases d with
        | input =>
          have hsrc : At r k p = b.source := (U.sends hstep.2.1).1
          cases b with
          | tryEntry =>
            rw [hcrit] at hsrc
            cases hsrc
          | release =>
            exact Or.inl ⟨t, rfl⟩
        | output =>
          have hsrc : At r k p = b.source :=
            sol.wellFormed U (r.stateAt k) (reachable_at run k) p b t hstep
          cases b with
          | grant =>
            rw [hcrit] at hsrc
            cases hsrc
          | done =>
            rw [hcrit] at hsrc
            cases hsrc
      | user _ =>
        right
        rw [At, hstate, regionAt, U.silent hstep.2.1]
        exact hcrit
      | _ =>
        right
        rw [At, hstate, regionAt, hstep.2.1]
        exact hcrit
    · right
      rw [At, hstate, regionAt, hstep.2.2 p hqp]
      exact hcrit

/-- If every process is non-critical unboundedly often along an execution of a correct
mutual exclusion machine, then every critical visit is eventually released. -/
theorem holdersReturn_of_cofinal_noncritical {A : Machine M} {U : Collection M}
    (sol : Solves A) {r : Path (Config U) (Label M)}
    (run : r.IsExecution (closed A U))
    (hcofinal : ∀ p : Fin n, UnboundedlyOften (fun k => At r k p ≠ .critical)) :
    HoldersReturn r := by
  have step_aux : ∀ (s : Nat) (p : Fin n) (d : Nat),
      At r s p = .critical → At r (s + d) p ≠ .critical →
      ∃ l ≥ s, ∃ t, r.events.get? l = some (⟨p, .port .input .release⟩, t) := by
    intro s p d
    induction d with
    | zero =>
      intro hcrit hneq
      exact False.elim (hneq hcrit)
    | succ d ih =>
      intro hcrit hneq
      by_cases hmid : At r (s + d) p = .critical
      · rcases critical_step_or_release sol run hmid with hrel | hnext
        · exact ⟨s + d, Nat.le_add_right s d, hrel⟩
        · exact False.elim (hneq hnext)
      · exact ih hcrit hmid
  intro s p hcrit
  obtain ⟨m, hsm, hneq⟩ := hcofinal p s
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsm
  exact step_aux s p d hcrit hneq

/-! ### Initialized fair starvation witness from colliding cuts -/

private noncomputable def roundStep {A : Machine M} (sol : Solves A) {x : M.Var}
    (one : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat} (visit : ValueVisit A x m i s)
    (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {q : Nat} (prev : { p : Config (cyclic M) × Config (cyclic M) //
      RoundBoundary A x m s C i j hi1 hij hjm q p.1 p.2 }) :
    Σ' (next : { p : Config (cyclic M) × Config (cyclic M) //
          RoundBoundary A x m s C i j hi1 hij hjm (q + 1) p.1 p.2 })
       (as : List (Label M)),
      Execution (closed A (cyclic M)) prev.1.2 as next.1.2 ∧
      RoundTrace i j as :=
  let hex := splice_round sol one hs_reach C visit hi1 hij hjm prev.2
  let as := Classical.choose hex
  let hex1 := Classical.choose_spec hex
  let sh' := Classical.choose hex1
  let hex2 := Classical.choose_spec hex1
  let act' := Classical.choose hex2
  let hspec := Classical.choose_spec hex2
  ⟨⟨(sh', act'), hspec.2.1⟩, as, hspec.1, hspec.2.2⟩

/-- From a colliding pair of ordered value cuts `i < j` with driver value-visiting ability,
construct a genuinely initialized fair execution in `returning M` under `tasks A (returning M)`
in which every critical holder returns (`HoldersReturn`) yet middle waiter `i` starts trying at
`pos` and never receives a `grant` thereafter. -/
theorem exists_fair_starvation_from_cuts {A : Machine M} (sol : Solves A) {x : M.Var}
    (one : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s) (hs_idle : Idle (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat}
    (visit : ValueVisit A x m i s)
    (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    (hheap : (C.cut i).1.heap x = (C.cut j).1.heap x) :
    ∃ (r : Path (Config (returning M)) (Label M)) (pos : Nat),
      r.IsFairExecution (tasks A (returning M)) ∧
      HoldersReturn r ∧
      At r pos ⟨i, Nat.lt_of_lt_of_le hij (Nat.le_trans hjm C.hmn)⟩ = .trying ∧
      ∀ l ≥ pos, ¬ ReplyAt r l ⟨i, Nat.lt_of_lt_of_le hij (Nat.le_trans hjm C.hmn)⟩ .grant := by
  have reachableStart := hs_reach
  obtain ⟨z, initTrace, hz_init, h_z_to_s⟩ := reachableStart
  obtain ⟨drainTrace, shadow0, actual0, h_drain_exec, h_bound0, _⟩ :=
    initial_drain sol one hs_reach hs_idle C hi1 hij hjm hheap
  have h_cyclic_prefix :
      Execution (closed A (cyclic M)) z ((initTrace ++ C.prefixTrace j) ++ drainTrace) actual0 :=
    appendFiniteExecutions (appendFiniteExecutions h_z_to_s (C.prefixTrace_exec hjm)) h_drain_exec
  obtain ⟨priorFlags, h_ret_prefix_exec⟩ := replay_prefix h_cyclic_prefix (driverFlags i)
  have h_ret_init : (closed A (returning M)).initial (copyState (cyclic M) z priorFlags) :=
    ⟨hz_init.1, fun p => (cyclic M).remainder (hz_init.2 p)⟩
  obtain ⟨prefixEvents, _, h_pref_legal, h_pref_end⟩ := Execution.exists_path h_ret_prefix_exec
  let prefixPath : Path (Config (returning M)) (Label M) :=
    Path.ofList (copyState (cyclic M) z priorFlags) prefixEvents
  let seq : (q : Nat) →
      { p : Config (cyclic M) × Config (cyclic M) //
        RoundBoundary A x m s C i j hi1 hij hjm q p.1 p.2 } :=
    Nat.rec ⟨(shadow0, actual0), h_bound0⟩ fun _ prev =>
      (roundStep sol one hs_reach C visit hi1 hij hjm prev).1
  let b : Nat → Config (returning M) :=
    fun q => copyState (cyclic M) (seq q).1.2 (driverFlags i)
  have h_round_ret : ∀ q,
      Execution (closed A (returning M)) (b q)
        (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1
        (b (q + 1)) := fun q =>
    lift_fixed_flags_exec
      (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.1
      (fun a ha hnot =>
        decide_eq_true
          ((roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.2.nondriver_owned.user_lt_driver
            a ha hnot))
  let blockEx := fun q => Execution.exists_path (h_round_ret q)
  let e : Nat → List (Label M × Config (returning M)) := fun q => Classical.choose (blockEx q)
  have he_labels : ∀ q, (e q).map Prod.fst =
      (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1 :=
    fun q => (Classical.choose_spec (blockEx q)).1
  have he_legal : ∀ q, (Path.ofList (b q) (e q)).Legal (closed A (returning M)) :=
    fun q => (Classical.choose_spec (blockEx q)).2.1
  have he_end : ∀ q, (Path.ofList (b q) (e q)).stateAt (e q).length = b (q + 1) :=
    fun q => (Classical.choose_spec (blockEx q)).2.2
  have he_nonempty : ∀ q, e q ≠ [] := by
    intro q hnil
    have h0 : 0 < n := Nat.lt_of_lt_of_le C.hm1 C.hmn
    have htry : ⟨⟨0, h0⟩, .port .input .tryEntry⟩ ∈
        (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1 :=
      (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.2.driver_try ⟨0, h0⟩ hi1
    rw [← he_labels q, hnil] at htry
    cases htry
  obtain ⟨suffix, offset, hsuf_start, hsuf_legal, _, _, hoff_le,
      hsuf_event, hsuf_state_off, _, hsuf_cover⟩ :=
    Path.concatBlocks_exists b e he_nonempty he_legal he_end
  have h_join_boundary : suffix.start = prefixPath.stateAt prefixEvents.length :=
    hsuf_start.trans h_pref_end.symm
  let r : Path (Config (returning M)) (Label M) := prefixPath.join prefixEvents suffix
  have h_r_exec : r.IsExecution (closed A (returning M)) :=
    ⟨h_ret_init, Path.join_legal h_pref_legal rfl h_join_boundary hsuf_legal⟩
  have hb_reach : ∀ q, Reachable A (returning M) (b q) := by
    intro q
    have h1 := reachable_at h_r_exec (prefixEvents.length + offset q)
    rw [Path.join_state_add prefixPath suffix rfl h_join_boundary (offset q), hsuf_state_off q] at h1
    exact h1
  have hsuf_fair : suffix.Fair (tasks A (returning M)) := by
    rintro ⟨p, isProc⟩
    by_cases hpi : p.val < i
    · cases isProc with
      | false =>
        left
        intro N
        have htry : ⟨p, .port .input .tryEntry⟩ ∈
            (roundStep sol one hs_reach C visit hi1 hij hjm (seq N)).2.1 :=
          (roundStep sol one hs_reach C visit hi1 hij hjm (seq N)).2.2.2.driver_try p hpi
        rw [← he_labels N] at htry
        obtain ⟨idx, t, hidx, hget⟩ := exists_index_of_mem_map_fst htry
        refine ⟨offset N + idx, Nat.le_trans (hoff_le N) (Nat.le_add_right _ _),
          ⟨p, .port .input .tryEntry⟩, t, ?_, rfl⟩
        rw [hsuf_event N idx hidx]
        exact hget
      | true =>
        right
        intro N
        refine ⟨offset N, hoff_le N, ?_⟩
        simp only [hsuf_state_off N]
        have hrem : regionAt (returning M) (b N) p = .remainder :=
          (seq N).2.driver_rem hpi
        have hdis : ¬ Enabled A (returning M) (b N) p :=
          sol.quiescent (returning M) (b N) (hb_reach N) p (by rw [hrem]; simp [Active])
        exact not_task_enabled_process hdis
    · have hpi' : i ≤ p.val := Nat.not_lt.mp hpi
      by_cases hpj : p.val < j
      · cases isProc with
        | false =>
          right
          intro N
          refine ⟨offset N, hoff_le N, ?_⟩
          simp only [hsuf_state_off N]
          have htry_reg : regionAt (returning M) (b N) p = .trying :=
            (seq N).2.waiter_trying hpi' hpj
          exact not_task_enabled_retired_user
            (decide_eq_false hpi) (by rw [htry_reg]; intro h; cases h)
        | true =>
          left
          intro N
          obtain ⟨a, ha, hown⟩ :=
            (roundStep sol one hs_reach C visit hi1 hij hjm (seq N)).2.2.2.waiter_owned p hpi' hpj
          rw [← he_labels N] at ha
          obtain ⟨idx, t, hidx, hget⟩ := exists_index_of_mem_map_fst ha
          refine ⟨offset N + idx, Nat.le_trans (hoff_le N) (Nat.le_add_right _ _),
            a, t, ?_, Prod.ext hown.1 hown.2⟩
          rw [hsuf_event N idx hidx]
          exact hget
      · have hpj' : j ≤ p.val := Nat.not_lt.mp hpj
        cases isProc with
        | false =>
          right
          intro N
          refine ⟨offset N, hoff_le N, ?_⟩
          simp only [hsuf_state_off N]
          have hrem : regionAt (returning M) (b N) p = .remainder :=
            (seq N).2.outsider_rem p hpj'
          exact not_task_enabled_retired_user
            (decide_eq_false hpi) (by rw [hrem]; intro h; cases h)
        | true =>
          right
          intro N
          refine ⟨offset N, hoff_le N, ?_⟩
          simp only [hsuf_state_off N]
          have hrem : regionAt (returning M) (b N) p = .remainder :=
            (seq N).2.outsider_rem p hpj'
          have hdis : ¬ Enabled A (returning M) (b N) p :=
            sol.quiescent (returning M) (b N) (hb_reach N) p (by rw [hrem]; simp [Active])
          exact not_task_enabled_process hdis
  have h_r_fair : r.IsFairExecution (tasks A (returning M)) :=
    ⟨h_r_exec, Path.join_fair (tasks A (returning M)) rfl h_join_boundary hsuf_fair⟩
  have h_holders : HoldersReturn r := by
    refine holdersReturn_of_cofinal_noncritical sol h_r_exec ?_
    intro p N
    refine ⟨prefixEvents.length + offset N,
      Nat.le_trans (hoff_le N) (Nat.le_add_left _ _), ?_⟩
    have hstate : r.stateAt (prefixEvents.length + offset N) = b N :=
      (Path.join_state_add prefixPath suffix rfl h_join_boundary (offset N)).trans (hsuf_state_off N)
    change regionAt (returning M) (r.stateAt (prefixEvents.length + offset N)) p ≠ .critical
    rw [hstate]
    change regionAt (cyclic M) (seq N).1.2 p ≠ .critical
    by_cases hpi : p.val < i
    · rw [(seq N).2.driver_rem hpi]
      intro h; cases h
    · by_cases hpj : p.val < j
      · rw [(seq N).2.waiter_trying (Nat.not_lt.mp hpi) hpj]
        intro h; cases h
      · rw [(seq N).2.outsider_rem p (Nat.not_lt.mp hpj)]
        intro h; cases h
  let w : Fin n := ⟨i, Nat.lt_of_lt_of_le hij (Nat.le_trans hjm C.hmn)⟩
  have h_at_trying : At r prefixEvents.length w = .trying := by
    have hstate : r.stateAt prefixEvents.length = b 0 :=
      (Path.join_state_add prefixPath suffix rfl h_join_boundary 0).trans hsuf_start
    unfold At
    rw [hstate]
    exact h_bound0.waiter_trying (Nat.le_refl i) hij
  have h_no_grant : ∀ l ≥ prefixEvents.length, ¬ ReplyAt r l w .grant := by
    rintro l hl ⟨t, hget⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    change (Word.prepend prefixEvents suffix.events).get? (prefixEvents.length + k) = _ at hget
    rw [Word.prepend_get?_add] at hget
    obtain ⟨q, idx, hidx, rfl⟩ := hsuf_cover k
    rw [hsuf_event q idx hidx] at hget
    have hmem : ⟨w, .port .output .grant⟩ ∈
        (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1 := by
      rw [← he_labels q]
      exact mem_map_fst_of_getElem?_eq_some hget
    exact (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.2.nondriver_noGrant
      _ hmem w (Nat.le_refl i) rfl
  exact ⟨r, prefixEvents.length, h_r_fair, h_holders, h_at_trying, h_no_grant⟩

private theorem contradiction_from_cuts {A : Machine M} (sol : Solves A) {x : M.Var}
    (one : ∀ y : M.Var, y = x)
    (lockout : ∀ U (P : TaskPartition (closed A U)), ProcessTasks P → LockoutFree P)
    {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s) (hs_idle : Idle (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat}
    (visit : ValueVisit A x m i s)
    (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    (hheap : (C.cut i).1.heap x = (C.cut j).1.heap x) : False := by
  obtain ⟨r, pos, hfair, hholders, htrying, hnogrant⟩ :=
    exists_fair_starvation_from_cuts sol one hs_reach hs_idle C visit hi1 hij hjm hheap
  have hlock : LockoutFree (tasks A (returning M)) :=
    lockout (returning M) (tasks A (returning M)) (tasks_process A (returning M))
  have hgrant : IndividualService r .grant := (hlock r hfair).1 hholders
  obtain ⟨l, hl, hrep⟩ :=
    hgrant pos ⟨i, Nat.lt_of_lt_of_le hij (Nat.le_trans hjm C.hmn)⟩ htrying
  exact hnogrant l hl hrep

/-! ### Strong induction and Lynch §10.9.3, Theorem 10.44 -/

private theorem lockoutN_succ {k : Nat} (hk : 1 ≤ k) :
    lockoutN (k + 1) = lockoutN k + k := by
  unfold lockoutN
  have h1 : k * (k - 1) + k * 2 = (k + 1) * k := by
    calc
      k * (k - 1) + k * 2 = k * (k - 1 + 2) := (Nat.mul_add k (k - 1) 2).symm
      _ = k * (k + 1) := by congr 1; omega
      _ = (k + 1) * k := Nat.mul_comm k (k + 1)
  have h2 : (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 := by
    rw [Nat.add_sub_cancel, h1]
  rw [h2, Nat.add_mul_div_right _ _ (by decide)]
  omega

/-- Inductive lower bound: for `k ≥ 1` and `N(k) ≤ m ≤ n`, from any globally reachable
idle configuration `s`, the prefix cohort `< m` can reach at least `k` values of cell `x`. -/
theorem reachableCellValues_encard_ge {A : Machine M} (sol : Solves A) {x : M.Var}
    (one : ∀ y : M.Var, y = x)
    (lockout : ∀ U (P : TaskPartition (closed A U)), ProcessTasks P → LockoutFree P) :
    ∀ k : Nat, 1 ≤ k → ∀ {m : Nat} {s : Config (cyclic M)},
      lockoutN k ≤ m → m ≤ n →
      Reachable A (cyclic M) s → Idle (cyclic M) s →
      (k : ENat) ≤ (reachableCellValues A x m s).encard := by
  intro k
  induction k with
  | zero =>
    intro hk
    omega
  | succ k ih =>
    intro _ m s hm hmn hs_reach hs_idle
    cases k with
    | zero =>
      rw [Nat.cast_one, Set.one_le_encard_iff_nonempty]
      exact ⟨s.1.heap x, heap_mem_reachableCellValues_self A x m s⟩
    | succ k' =>
      have hk : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      by_contra hlt
      have upper : (reachableCellValues A x m s).encard ≤ ((k' + 1 : Nat) : ENat) :=
        (ENat.lt_add_one_iff (by simp)).1 (by exact_mod_cast lt_of_not_ge hlt)
      have finite : (reachableCellValues A x m s).Finite :=
        (Set.encard_le_coe_iff.mp upper).1
      let _ : Fintype (reachableCellValues A x m s) := finite.fintype
      have hcard : Fintype.card (reachableCellValues A x m s) ≤ k' + 1 := by
        have hcopy := upper
        rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hcopy
        exact_mod_cast hcopy
      have hm1 : 1 ≤ m := Nat.le_trans (lockoutN_pos (k' + 1 + 1)) hm
      let C := ordered_value_cuts sol hs_reach hs_idle hm1 hmn finite
      have hm_step : lockoutN (k' + 1) + (k' + 1) ≤ m := by
        rw [← lockoutN_succ hk]
        exact hm
      obtain ⟨i, j, hNi, hij, hjm, hheap⟩ := C.exists_collision hcard hm_step
      have hi1 : 1 ≤ i := Nat.le_trans (lockoutN_pos (k' + 1)) hNi
      have visit : ValueVisit A x m i s := by
        intro shadow hpre hshadow_idle v hv
        obtain ⟨as, h_exec, h_pref⟩ := hpre
        obtain ⟨z, ztrace, hz_init, h_z_to_s⟩ := hs_reach
        have hshadow_reach : Reachable A (cyclic M) shadow :=
          ⟨z, ztrace ++ as, hz_init, appendFiniteExecutions h_z_to_s h_exec⟩
        have him : i ≤ m := Nat.le_trans (Nat.le_of_lt hij) hjm
        have hin : i ≤ n := Nat.le_trans him hmn
        have lower : ((k' + 1 : Nat) : ENat) ≤ (reachableCellValues A x i shadow).encard :=
          ih hk hNi hin hshadow_reach hshadow_idle
        have sub : reachableCellValues A x i shadow ⊆ reachableCellValues A x m s :=
          reachableCellValues_mono_exec h_exec (h_pref.mono him) him
        have heq : reachableCellValues A x i shadow = reachableCellValues A x m s :=
          (finite.subset sub).eq_of_subset_of_encard_le sub (upper.trans lower)
        rw [heq]
        exact hv
      exact contradiction_from_cuts sol one lockout hs_reach hs_idle C visit hi1 hij hjm hheap

/-- Lynch §10.9.3, Theorem 10.44: Any lockout-free mutual exclusion algorithm for
`n ≥ k * (k - 1) / 2 + 1` processes (`k ≥ 2`) using a single read-modify-write shared
variable `x` must be able to reach at least `k` distinct values of `x`. -/
theorem theorem_10_44 {A : Machine M} (sol : Solves A) {x : M.Var}
    (one : ∀ y : M.Var, y = x)
    (lockout : ∀ U (P : TaskPartition (closed A U)), ProcessTasks P → LockoutFree P)
    {k : Nat} (hk : 2 ≤ k) (hn : k * (k - 1) / 2 + 1 ≤ n) :
    (k : ENat) ≤ (globalReachableCellValues A x).encard := by
  obtain ⟨s, hs_init⟩ := (closed A (cyclic M)).initialized
  have hs_reach : Reachable A (cyclic M) s := ⟨s, [], hs_init, .nil s⟩
  have hs_idle : Idle (cyclic M) s := fun p => (cyclic M).remainder (hs_init.2 p)
  have hsub : reachableCellValues A x n s ⊆ globalReachableCellValues A x := by
    rintro v ⟨as, u, hexec, -, rfl⟩
    exact ⟨u, ⟨s, as, hs_init, hexec⟩, rfl⟩
  exact (reachableCellValues_encard_ge sol one lockout k (Nat.le_trans (Nat.le_succ 1) hk)
    hn (Nat.le_refl n) hs_reach hs_idle).trans (Set.encard_le_encard hsub)

end DistributedAlgorithms.MutualExclusion

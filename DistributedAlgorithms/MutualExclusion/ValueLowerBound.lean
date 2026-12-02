import DistributedAlgorithms.MutualExclusion.BoundedBypass
import DistributedAlgorithms.MutualExclusion.RegisterCount

/-! Lynch, *Distributed Algorithms* (1996), §10.9.2, Theorem 10.41, pp. 314–315.
Lower bound on the number of values of a single read-modify-write shared variable
needed to solve mutual exclusion with bounded bypass. -/
namespace DistributedAlgorithms.MutualExclusion.ValueLowerBound

open IOA
open SharedMemory.LocalReplay (Signature)
open DistributedAlgorithms.MutualExclusion.RegisterCount

variable {n : Nat} {M : Signature n}

/-! ### Finite execution and path helpers -/

private theorem exec_append {S Act : Type} {B : Automaton S Act} {s t u : S} {as bs : List Act}
    (e1 : Execution B s as t) (e2 : Execution B t bs u) :
    Execution B s (as ++ bs) u := by
  induction e1 with
  | nil => exact e2
  | cons st _ ih => exact .cons st (ih e2)

private theorem reachable_of_exec {A : Machine M} {U : Collection M} {s t : Config U}
    {as : List (Label M)} (hreach : Reachable A U s) (exec : Execution (closed A U) s as t) :
    Reachable A U t := by
  obtain ⟨z, pref, hinit, hpref⟩ := hreach
  exact ⟨z, pref ++ as, hinit, exec_append hpref exec⟩

private theorem word_ofList_get?_append_left {α : Type} (xs ys : List α) {m : Nat}
    (hm : m < xs.length) :
    (Word.ofList (xs ++ ys)).get? m = (Word.ofList xs).get? m := by
  induction xs generalizing m with
  | nil => cases hm
  | cons x xs ih =>
    cases m with
    | zero => simp [Word.ofList]
    | succ m =>
      simpa [Word.ofList] using ih (Nat.lt_of_succ_lt_succ hm)

private theorem word_ofList_get?_append_right {α : Type} (xs ys : List α) (d : Nat) :
    (Word.ofList (xs ++ ys)).get? (xs.length + d) = (Word.ofList ys).get? d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : (x :: xs).length + d = (xs.length + d) + 1 := by simp; omega
    rw [h]
    simpa [Word.ofList] using ih

private theorem exists_ofList_get?_of_mem {α : Type} {a : α} {xs : List α} (h : a ∈ xs) :
    ∃ k : Nat, (Word.ofList xs).get? k = some a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨0, by simp [Word.ofList]⟩
    · obtain ⟨k, hk⟩ := ih h'
      exact ⟨k + 1, by simpa [Word.ofList] using hk⟩

private theorem lt_length_of_ofList_get?_eq_some {α : Type} {xs : List α} {k : Nat} {a : α}
    (h : (Word.ofList xs).get? k = some a) : k < xs.length := by
  induction xs generalizing k with
  | nil => simp [Word.ofList] at h
  | cons x xs ih =>
    cases k with
    | zero => exact Nat.zero_lt_succ _
    | succ k =>
      have hk : (Word.ofList xs).get? k = some a := by simpa [Word.ofList] using h
      exact Nat.succ_lt_succ (ih hk)

private theorem mem_of_ofList_get?_eq_some {α : Type} {xs : List α} {k : Nat} {a : α}
    (h : (Word.ofList xs).get? k = some a) : a ∈ xs := by
  induction xs generalizing k with
  | nil => simp [Word.ofList] at h
  | cons x xs ih =>
    cases k with
    | zero =>
      have h' : x = a := by simpa [Word.ofList] using h
      subst h'
      exact List.mem_cons_self
    | succ k =>
      exact List.mem_cons_of_mem _ (ih (by simpa [Word.ofList] using h))

private theorem ofList_get?_of_map_fst {α β : Type} {xs : List (α × β)}
    {as : List α} (hmap : xs.map Prod.fst = as) {k : Nat} {a : α}
    (hget : (Word.ofList as).get? k = some a) :
    ∃ b : β, (Word.ofList xs).get? k = some (a, b) := by
  induction xs generalizing as k with
  | nil =>
    subst hmap
    simp [Word.ofList] at hget
  | cons x xs ih =>
    cases as with
    | nil => cases hmap
    | cons a' as' =>
      cases hmap
      cases k with
      | zero =>
        have h' : x.1 = a := by simpa [Word.ofList] using hget
        refine ⟨x.2, ?_⟩
        have hx : x = (a, x.2) := Prod.ext h' rfl
        rw [hx]
        simp [Word.ofList]
      | succ k =>
        have hk : (Word.ofList (xs.map Prod.fst)).get? k = some a := by
          simpa [Word.ofList] using hget
        obtain ⟨b, hb⟩ := ih rfl hk
        exact ⟨b, by simpa [Word.ofList] using hb⟩

private theorem path_ofList_events_append_left {S Act : Type} (s : S)
    (xs ys : List (Act × S)) {m : Nat} (hm : m < xs.length) :
    (Path.ofList s (xs ++ ys)).events.get? m = (Path.ofList s xs).events.get? m :=
  word_ofList_get?_append_left xs ys hm

private theorem path_ofList_events_append_right {S Act : Type} (s t : S)
    (xs ys : List (Act × S)) (d : Nat) :
    (Path.ofList s (xs ++ ys)).events.get? (xs.length + d) = (Path.ofList t ys).events.get? d :=
  word_ofList_get?_append_right xs ys d

private theorem path_ofList_stateAt_append_left {S Act : Type} (s : S)
    (xs ys : List (Act × S)) {m : Nat} (hm : m ≤ xs.length) :
    (Path.ofList s (xs ++ ys)).stateAt m = (Path.ofList s xs).stateAt m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : m < xs.length := Nat.lt_of_succ_le hm
    have hev : (Path.ofList s (xs ++ ys)).events.get? m = (Path.ofList s xs).events.get? m :=
      path_ofList_events_append_left s xs ys hlt
    cases h : (Path.ofList s xs).events.get? m with
    | none =>
      have h' : (Path.ofList s (xs ++ ys)).events.get? m = none := hev.trans h
      simp only [Path.stateAt, h, h']
      exact ih (Nat.le_of_lt hlt)
    | some e =>
      obtain ⟨a, t⟩ := e
      have h' : (Path.ofList s (xs ++ ys)).events.get? m = some (a, t) := hev.trans h
      simp only [Path.stateAt, h, h']

private theorem path_ofList_stateAt_append_right {S Act : Type} (s t : S)
    (xs ys : List (Act × S)) (hlast : (Path.ofList s xs).stateAt xs.length = t) (d : Nat) :
    (Path.ofList s (xs ++ ys)).stateAt (xs.length + d) = (Path.ofList t ys).stateAt d := by
  induction d with
  | zero =>
    exact (path_ofList_stateAt_append_left s xs ys (Nat.le_refl _)).trans hlast
  | succ d ih =>
    have hev : (Path.ofList s (xs ++ ys)).events.get? (xs.length + d) =
        (Path.ofList t ys).events.get? d :=
      path_ofList_events_append_right s t xs ys d
    cases h : (Path.ofList t ys).events.get? d with
    | none =>
      have h' : (Path.ofList s (xs ++ ys)).events.get? (xs.length + d) = none := hev.trans h
      change (Path.ofList s (xs ++ ys)).stateAt ((xs.length + d) + 1) =
        (Path.ofList t ys).stateAt (d + 1)
      simp only [Path.stateAt, h, h']
      exact ih
    | some e =>
      obtain ⟨a, u⟩ := e
      have h' : (Path.ofList s (xs ++ ys)).events.get? (xs.length + d) = some (a, u) :=
        hev.trans h
      change (Path.ofList s (xs ++ ys)).stateAt ((xs.length + d) + 1) =
        (Path.ofList t ys).stateAt (d + 1)
      simp only [Path.stateAt, h, h']

private theorem path_ofList_append_legal {S Act : Type} {B : Automaton S Act} {s t : S}
    {xs ys : List (Act × S)}
    (hlegal₁ : (Path.ofList s xs).Legal B)
    (hlast₁ : (Path.ofList s xs).stateAt xs.length = t)
    (hlegal₂ : (Path.ofList t ys).Legal B) :
    (Path.ofList s (xs ++ ys)).Legal B := by
  intro m a u he
  by_cases hlt : m < xs.length
  · rw [path_ofList_events_append_left s xs ys hlt] at he
    rw [path_ofList_stateAt_append_left s xs ys (Nat.le_of_lt hlt)]
    exact hlegal₁ m a u he
  · let d := m - xs.length
    have hd : m = xs.length + d := by omega
    rw [hd] at he ⊢
    rw [path_ofList_events_append_right s t xs ys d] at he
    rw [path_ofList_stateAt_append_right s t xs ys hlast₁ d]
    exact hlegal₂ d a u he

private theorem path_ofList_single_legal {S Act : Type} {B : Automaton S Act} {s t : S}
    {a : Act} (st : B.step s a t) :
    (Path.ofList s [(a, t)]).Legal B := by
  intro m b u he
  cases m with
  | zero =>
    cases Option.some.inj he
    exact st
  | succ m =>
    simp [Path.ofList, Word.ofList] at he

private theorem path_ofList_single_last {S Act : Type} (s t : S) (a : Act) :
    (Path.ofList s [(a, t)]).stateAt 1 = t := by
  have h : (Path.ofList s [(a, t)]).events.get? 0 = some (a, t) := by
    simp [Path.ofList, Word.ofList]
  simp only [Path.stateAt, h]

private theorem path_stays_trying_of_avoiding {A : Machine M} {U : Collection M}
    {s : Config U} {xs : List (Label M × Config U)} {j : Fin n}
    (hlegal : (Path.ofList s xs).Legal (closed A U))
    (htry : regionAt U s j = .trying)
    (havoid : ∀ e ∈ xs, e.1.1 ≠ j) (d : Nat) :
    regionAt U ((Path.ofList s xs).stateAt d) j = .trying := by
  induction d with
  | zero => exact htry
  | succ d ih =>
    cases he : (Path.ofList s xs).events.get? d with
    | none =>
      simp only [Path.stateAt, he]
      exact ih
    | some e =>
      obtain ⟨a, u⟩ := e
      simp only [Path.stateAt, he]
      have hst : (closed A U).step ((Path.ofList s xs).stateAt d) a u := hlegal d a u he
      have hmem : (a, u) ∈ xs := mem_of_ofList_get?_eq_some he
      have hne : a.1 ≠ j := havoid (a, u) hmem
      change U.region (u.2 j) = .trying
      rw [(step_frame_other hst hne).2]
      exact ih

/-! ### Prefix construction with frozen critical process 0 -/

private theorem controlled_step_keeps_trying {A : Machine M} (sol : Solves A)
    {mid next : Config (cyclic M)} {j p0 : Fin n} {a : Label M}
    (hreachMid : Reachable A (cyclic M) mid)
    (hMidTrying : regionAt (cyclic M) mid j = .trying)
    (hCrit0 : regionAt (cyclic M) mid p0 = .critical)
    (hne : p0 ≠ j)
    (hown : Owned j a)
    (st : (closed A (cyclic M)).step mid a next) :
    regionAt (cyclic M) next j = .trying := by
  have hreachNext : Reachable A (cyclic M) next :=
    reachable_of_exec hreachMid (.cons st (.nil next))
  have hCritNext : regionAt (cyclic M) next p0 = .critical := by
    have hne' : a.1 ≠ p0 := by rw [hown.1]; exact hne.symm
    change (cyclic M).region (next.2 p0) = .critical
    rw [(step_frame_other st hne').2]
    exact hCrit0
  rcases a with ⟨j', op⟩
  have hj' : j' = j := hown.1
  subst j'
  have hop : processOp op = true := hown.2
  cases op with
  | port d b =>
    cases d with
    | input => cases hop
    | output =>
      change Reply at b
      cases b with
      | grant =>
        have hCritJ : regionAt (cyclic M) next j = .critical :=
          (cyclic M).receives st.2.1
        have hEq : j = p0 := sol.mutex (cyclic M) next hreachNext j p0 hCritJ hCritNext
        exact (hne hEq.symm).elim
      | done =>
        have hExitJ : regionAt (cyclic M) mid j = .exit :=
          sol.wellFormed (cyclic M) mid hreachMid j .done next st
        cases hMidTrying.symm.trans hExitJ
  | internal _ =>
    have hEq : next.2 j = mid.2 j := st.2.1
    change (cyclic M).region (next.2 j) = .trying
    rw [hEq]
    exact hMidTrying
  | access _ _ =>
    have hEq : next.2 j = mid.2 j := st.2.1
    change (cyclic M).region (next.2 j) = .trying
    rw [hEq]
    exact hMidTrying
  | user _ => cases hop

private def CutStep (A : Machine M) (s₀ : Config (cyclic M)) (j : Fin n)
    (cfg : Config (cyclic M)) : Prop :=
  ∃ (mid : Config (cyclic M)) (prefMid : List (Label M)) (act : Label M),
    Execution (closed A (cyclic M)) s₀ prefMid mid ∧
    regionAt (cyclic M) mid j = .trying ∧
    Owned j act ∧
    (closed A (cyclic M)).step mid act cfg ∧
    regionAt (cyclic M) cfg j = .trying

private structure ValidPrefix (A : Machine M) (s₀ : Config (cyclic M))
    (m : Nat) (hm : m < n) (f : (r : Nat) → r ≤ m → Config (cyclic M)) : Prop where
  execAt : ∀ r (hr : r ≤ m), ∃ pref, Execution (closed A (cyclic M)) s₀ pref (f r hr)
  crit0 : regionAt (cyclic M) (f m (Nat.le_refl m))
    ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩ = .critical
  remAfter : ∀ r (hr : r ≤ m) (q : Fin n),
    r < q.val → regionAt (cyclic M) (f r hr) q = .remainder
  agree : ∀ r₁ (hr₁ : r₁ ≤ m) r₂ (hr₂ : r₂ ≤ m), r₁ ≤ r₂ → ∀ q : Fin n, q.val ≤ r₁ →
    (f r₁ hr₁).1.proc q = (f r₂ hr₂).1.proc q ∧ (f r₁ hr₁).2 q = (f r₂ hr₂).2 q
  cutStep : ∀ r (hr : r ≤ m), 0 < r →
    CutStep A s₀ ⟨r, Nat.lt_of_le_of_lt hr hm⟩ (f r hr)

private theorem exists_valid_prefix {A : Machine M} (sol : Solves A)
    {s₀ : Config (cyclic M)} (hinit₀ : (closed A (cyclic M)).initial s₀)
    (m : Nat) (hm : m < n) :
    ∃ f : (r : Nat) → r ≤ m → Config (cyclic M), ValidPrefix A s₀ m hm f := by
  induction m with
  | zero =>
    let p0 : Fin n := ⟨0, hm⟩
    have hreach₀ : Reachable A (cyclic M) s₀ := ⟨s₀, [], hinit₀, .nil s₀⟩
    have hidle₀ : Idle (cyclic M) s₀ := fun q => (cyclic M).remainder (hinit₀.2 q)
    obtain ⟨as₀, c₀, exec₀, actors₀, _, hcrit₀⟩ := lemma_10_29 sol hreach₀ hidle₀ p0
    refine ⟨fun _ _ => c₀, ?_, hcrit₀, ?_, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩,
      fun r hr hpos => by omega⟩
    · intro _ _
      exact ⟨as₀, exec₀⟩
    · intro r hr q hq
      have hne : p0 ≠ q := fun heq => by
        have : 0 = q.val := congrArg Fin.val heq
        omega
      have hno : ∀ a ∈ as₀, a.1 ≠ q := fun a ha => by rw [actors₀ a ha]; exact hne
      change (cyclic M).region (c₀.2 q) = .remainder
      rw [(exec_frame_other exec₀ hno).2]
      exact hidle₀ q
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    obtain ⟨f, hf⟩ := ih hm'
    let prev : Config (cyclic M) := f m (Nat.le_refl m)
    let j : Fin n := ⟨m + 1, hm⟩
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le (m + 1)) hm
    let p0 : Fin n := ⟨0, h0⟩
    have hp0ne : p0 ≠ j := fun heq => by
      have : 0 = m + 1 := congrArg Fin.val heq
      omega
    obtain ⟨prefPrev, execPrev⟩ := hf.execAt m (Nat.le_refl m)
    have hremJ : regionAt (cyclic M) prev j = .remainder :=
      hf.remAfter m (Nat.le_refl m) j (Nat.lt_succ_self m)
    obtain ⟨mid, stTry, hMidTrying, hMidOther, _⟩ := try_step_cyclic A hremJ
    let prefMid : List (Label M) := prefPrev ++ [⟨j, .port .input .tryEntry⟩]
    have execMid : Execution (closed A (cyclic M)) s₀ prefMid mid :=
      exec_append execPrev (.cons stTry (.nil mid))
    have hreachMid : Reachable A (cyclic M) mid := ⟨s₀, prefMid, hinit₀, execMid⟩
    obtain ⟨aJ, nextCfg, hOwnJ, stCtrl⟩ := enabled_of_active sol hreachMid (Or.inl hMidTrying)
    let prefNext : List (Label M) := prefMid ++ [aJ]
    have execNext : Execution (closed A (cyclic M)) s₀ prefNext nextCfg :=
      exec_append execMid (.cons stCtrl (.nil nextCfg))
    have hFrame : ∀ q : Fin n, q ≠ j →
        nextCfg.1.proc q = prev.1.proc q ∧ nextCfg.2 q = prev.2 q := by
      intro q hne
      have h1 := step_frame_other stTry (j := q) hne.symm
      have h2 := step_frame_other stCtrl (j := q) (by rw [hOwnJ.1]; exact hne.symm)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    have hCritMid : regionAt (cyclic M) mid p0 = .critical :=
      (hMidOther p0 hp0ne).trans hf.crit0
    have hCritNext : regionAt (cyclic M) nextCfg p0 = .critical := by
      change (cyclic M).region (nextCfg.2 p0) = .critical
      rw [(hFrame p0 hp0ne).2]
      exact hf.crit0
    have hNextTrying : regionAt (cyclic M) nextCfg j = .trying :=
      controlled_step_keeps_trying sol hreachMid hMidTrying hCritMid hp0ne hOwnJ stCtrl
    let f' : (r : Nat) → r ≤ m + 1 → Config (cyclic M) := fun r hr =>
      if h : r ≤ m then f r h else nextCfg
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases h : r ≤ m
      · simp only [f', dite_eq_left h]
        exact hf.execAt r h
      · simp only [f', dite_eq_right h]
        exact ⟨prefNext, execNext⟩
    · simp only [f', dite_eq_right (Nat.not_succ_le_self m)]
      exact hCritNext
    · intro r hr q hq
      by_cases h : r ≤ m
      · simp only [f', dite_eq_left h]
        exact hf.remAfter r h q hq
      · simp only [f', dite_eq_right h]
        have hqne : q ≠ j := fun heq => by
          have : q.val = m + 1 := congrArg Fin.val heq
          omega
        have hmq : m < q.val := by omega
        change (cyclic M).region (nextCfg.2 q) = .remainder
        rw [(hFrame q hqne).2]
        exact hf.remAfter m (Nat.le_refl m) q hmq
    · intro r₁ hr₁ r₂ hr₂ hle q hq
      by_cases h1 : r₁ ≤ m <;> by_cases h2 : r₂ ≤ m
      · simp only [f', dite_eq_left h1, dite_eq_left h2]
        exact hf.agree r₁ h1 r₂ h2 hle q hq
      · simp only [f', dite_eq_left h1, dite_eq_right h2]
        have hqne : q ≠ j := fun heq => by
          have : q.val = m + 1 := congrArg Fin.val heq
          omega
        have hprev := hf.agree r₁ h1 m (Nat.le_refl m) h1 q hq
        have hnext := hFrame q hqne
        exact ⟨hprev.1.trans hnext.1.symm, hprev.2.trans hnext.2.symm⟩
      · omega
      · simp [f', dite_eq_right h1, dite_eq_right h2]
    · intro r hr hpos
      by_cases h : r ≤ m
      · simp only [f', dite_eq_left h]
        exact hf.cutStep r h hpos
      · have hrEq : r = m + 1 := by omega
        subst hrEq
        simp only [f', dite_eq_right (Nat.not_succ_le_self m)]
        exact ⟨mid, prefMid, aJ, execMid, hMidTrying, hOwnJ, stCtrl, hNextTrying⟩

/-! ### Repeated solo entry-and-drain cycles -/

private theorem solo_cycle {A : Machine M} (sol : Solves A) {u : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) u) (hidle : Idle (cyclic M) u) (p : Fin n) :
    ∃ (as : List (Label M)) (v : Config (cyclic M)),
      Execution (closed A (cyclic M)) u as v ∧
      Idle (cyclic M) v ∧
      (∀ a ∈ as, a.1 = p) ∧
      ⟨p, .port .output .grant⟩ ∈ as := by
  obtain ⟨as₁, u₁, exec₁, actors₁, hgrant, _⟩ := lemma_10_29 sol hreach hidle p
  have hreach₁ : Reachable A (cyclic M) u₁ := reachable_of_exec hreach exec₁
  obtain ⟨as₂, v, exec₂, hidle₂, actors₂⟩ := drain_to_idle sol hreach₁
  refine ⟨as₁ ++ as₂, v, exec_append exec₁ exec₂, hidle₂, ?_,
    List.mem_append_left as₂ hgrant⟩
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact actors₁ a h1
  · by_contra hne
    have hno : ∀ b ∈ as₁, b.1 ≠ a.1 := fun b hb => by rw [actors₁ b hb]; exact Ne.symm hne
    have hrem : regionAt (cyclic M) u₁ a.1 = .remainder := by
      change (cyclic M).region (u₁.2 a.1) = .remainder
      rw [(exec_frame_other exec₁ hno).2]
      exact hidle a.1
    exact actors₂ a h2 hrem

private theorem solo_cycles {A : Machine M} (sol : Solves A) {u : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) u) (hidle : Idle (cyclic M) u) (p : Fin n) (m : Nat) :
    ∃ (bs : List (Label M)) (v : Config (cyclic M)) (pos : Fin m → Nat),
      Execution (closed A (cyclic M)) u bs v ∧
      Idle (cyclic M) v ∧
      (∀ a ∈ bs, a.1 = p) ∧
      Function.Injective pos ∧
      ∀ r : Fin m, (Word.ofList bs).get? (pos r) = some ⟨p, .port .output .grant⟩ := by
  induction m with
  | zero =>
    refine ⟨[], u, Fin.elim0, .nil u, hidle, ?_, ?_, ?_⟩
    · simp
    · exact fun r => r.elim0
    · exact fun r => r.elim0
  | succ m ih =>
    obtain ⟨bs₁, v₁, pos₁, exec₁, hidle₁, actors₁, hinj₁, hget₁⟩ := ih
    have hreach₁ : Reachable A (cyclic M) v₁ := reachable_of_exec hreach exec₁
    obtain ⟨cyc, v₂, exec₂, hidle₂, actors₂, hmem⟩ := solo_cycle sol hreach₁ hidle₁ p
    obtain ⟨idx, hidx⟩ := exists_ofList_get?_of_mem hmem
    let pos : Fin (m + 1) → Nat := fun r =>
      if h : r.val < m then pos₁ ⟨r.val, h⟩ else bs₁.length + idx
    refine ⟨bs₁ ++ cyc, v₂, pos, exec_append exec₁ exec₂, hidle₂, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact actors₁ a h1
      · exact actors₂ a h2
    · intro r₁ r₂ heq
      by_cases h1 : r₁.val < m <;> by_cases h2 : r₂.val < m
      · simp only [pos, dite_eq_left h1, dite_eq_left h2] at heq
        have same : (⟨r₁.val, h1⟩ : Fin m) = ⟨r₂.val, h2⟩ := hinj₁ heq
        exact Fin.ext (congrArg (fun t : Fin m => t.val) same)
      · simp only [pos, dite_eq_left h1, dite_eq_right h2] at heq
        have hlt := lt_length_of_ofList_get?_eq_some (hget₁ ⟨r₁.val, h1⟩)
        omega
      · simp only [pos, dite_eq_right h1, dite_eq_left h2] at heq
        have hlt := lt_length_of_ofList_get?_eq_some (hget₁ ⟨r₂.val, h2⟩)
        omega
      · have := r₁.isLt
        have := r₂.isLt
        exact Fin.ext (by omega)
    · intro r
      by_cases hr : r.val < m
      · simp only [pos, dite_eq_left hr]
        have hlt := lt_length_of_ofList_get?_eq_some (hget₁ ⟨r.val, hr⟩)
        rw [word_ofList_get?_append_left bs₁ cyc hlt]
        exact hget₁ ⟨r.val, hr⟩
      · simp only [pos, dite_eq_right hr]
        rw [word_ofList_get?_append_right bs₁ cyc idx]
        exact hidx

/-! ### Replay contradiction against bounded bypass -/

private theorem contradict_bounded_bypass {A : Machine M} {k : Nat}
    (sol : Solves A) (bound : BoundedBypass A (cyclic M) k)
    {s₀ ci cj : Config (cyclic M)} (hinit₀ : (closed A (cyclic M)).initial s₀)
    {i j : Fin n} (hij : i.val < j.val)
    (hreach_i : Reachable A (cyclic M) ci)
    (hrem_i : ∀ q : Fin n, i.val < q.val → regionAt (cyclic M) ci q = .remainder)
    (hcut_j : CutStep A s₀ j cj)
    (hagree_procs : ∀ q : Fin n, q.val ≤ i.val →
      ci.1.proc q = cj.1.proc q ∧ ci.2 q = cj.2 q)
    (hheap : ci.1.heap = cj.1.heap) : False := by
  let P : Fin n → Prop := fun q => q.val ≤ i.val
  have hnotPj : ¬ P j := by dsimp only [P]; omega
  have hpos : 0 < n := by have := j.isLt; omega
  let p0 : Fin n := ⟨0, hpos⟩
  have hPp0 : P p0 := Nat.zero_le _
  have hp0ne : p0 ≠ j := fun h => by
    have : 0 = j.val := congrArg Fin.val h
    omega
  -- Drain cut `i` using only actors `≤ i`, then run `k + 1` solo cycles of process 0.
  obtain ⟨ds, idle₀, execDrain, hIdle₀, hActorsDrain⟩ := drain_to_idle sol hreach_i
  have hreach_idle : Reachable A (cyclic M) idle₀ := reachable_of_exec hreach_i execDrain
  obtain ⟨bs, vEnd, pos, execCycles, _, hActorsCycles, hPosInj, hPosGet⟩ :=
    solo_cycles sol hreach_idle hIdle₀ p0 (k + 1)
  let suffix : List (Label M) := ds ++ bs
  have execSuffix : Execution (closed A (cyclic M)) ci suffix vEnd :=
    exec_append execDrain execCycles
  have hActorsSuffix : ∀ a ∈ suffix, P a.1 := by
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · by_contra hnot
      have hgt : i.val < a.1.val := by dsimp only [P] at hnot; omega
      exact hActorsDrain a h1 (hrem_i a.1 hgt)
    · rw [hActorsCycles a h2]
      exact hPp0
  -- Replay the exact action list from cut `j`.
  have hAgree : AgreeOn (cyclic M) P ci cj := ⟨hagree_procs, hheap⟩
  obtain ⟨vReplay, execReplay, _, _⟩ := replay_exec_on hAgree execSuffix hActorsSuffix
  -- Assemble an initialized finite `Path.ofList` passing through `mid → cj → vReplay`.
  obtain ⟨mid, _, aJ, execMid, hMidTrying, hOwnJ, stCtrl, hCutTrying⟩ := hcut_j
  obtain ⟨xs₁, _, hlegal₁, hlast₁⟩ := execMid.exists_path
  obtain ⟨xs₂, hmap₂, hlegal₂, _⟩ := execReplay.exists_path
  let xsMid : List (Label M × Config (cyclic M)) := xs₁ ++ [(aJ, cj)]
  have hlegalMid : (Path.ofList s₀ xsMid).Legal (closed A (cyclic M)) :=
    path_ofList_append_legal hlegal₁ hlast₁ (path_ofList_single_legal stCtrl)
  have hlastMid : (Path.ofList s₀ xsMid).stateAt xsMid.length = cj := by
    have hlen : xsMid.length = xs₁.length + 1 := by simp [xsMid]
    rw [hlen]
    exact (path_ofList_stateAt_append_right s₀ mid xs₁ [(aJ, cj)] hlast₁ 1).trans
      (path_ofList_single_last mid cj aJ)
  let r : Path (Config (cyclic M)) (Label M) := Path.ofList s₀ (xsMid ++ xs₂)
  have hrExec : r.IsExecution (closed A (cyclic M)) :=
    ⟨hinit₀, path_ofList_append_legal hlegalMid hlastMid hlegal₂⟩
  let sIdx : Nat := xs₁.length
  have hsIdx_lt : sIdx < xsMid.length := by simp [sIdx, xsMid]
  have hTryingStep : TryingStep r sIdx j := by
    constructor
    · change regionAt (cyclic M) (r.stateAt sIdx) j = .trying
      have hst1 : r.stateAt sIdx = (Path.ofList s₀ xsMid).stateAt sIdx :=
        path_ofList_stateAt_append_left s₀ xsMid xs₂ (Nat.le_of_lt hsIdx_lt)
      have hst2 : (Path.ofList s₀ xsMid).stateAt sIdx = mid :=
        (path_ofList_stateAt_append_left s₀ xs₁ [(aJ, cj)] (Nat.le_refl _)).trans hlast₁
      rw [hst1, hst2]
      exact hMidTrying
    · refine ⟨aJ, cj, ?_, hOwnJ⟩
      have hev1 : r.events.get? sIdx = (Path.ofList s₀ xsMid).events.get? sIdx :=
        path_ofList_events_append_left s₀ xsMid xs₂ hsIdx_lt
      have hev2 : (Path.ofList s₀ xsMid).events.get? sIdx = some (aJ, cj) :=
        (path_ofList_events_append_right s₀ mid xs₁ [(aJ, cj)] 0).trans
          (by simp [Path.ofList, Word.ofList])
      exact hev1.trans hev2
  -- Every replayed step avoids `j`, so `j` stays in trying strictly after `sIdx`.
  have havoid : ∀ e ∈ xs₂, e.1.1 ≠ j := by
    intro e he heq
    have hmem : e.1 ∈ suffix := hmap₂ ▸ List.mem_map.mpr ⟨e, he, rfl⟩
    exact hnotPj (heq ▸ hActorsSuffix e.1 hmem)
  have hStayTrying : ∀ m, sIdx < m → At r m j = .trying := by
    intro m hm
    have hlen : xsMid.length = sIdx + 1 := by simp [sIdx, xsMid]
    let d := m - xsMid.length
    have hd : m = xsMid.length + d := by omega
    rw [hd]
    change regionAt (cyclic M) (r.stateAt (xsMid.length + d)) j = .trying
    rw [path_ofList_stateAt_append_right s₀ cj xsMid xs₂ hlastMid d]
    exact path_stays_trying_of_avoiding hlegal₂ hCutTrying havoid d
  -- Inject `Fin (k + 1)` into `bypasses r sIdx j p0`.
  let fPos : Fin (k + 1) → Nat := fun q => xsMid.length + (ds.length + pos q)
  have hfPosInj : Function.Injective fPos := by
    intro q₁ q₂ heq
    dsimp only [fPos] at heq
    exact hPosInj (by omega)
  have hfPosMem : ∀ q : Fin (k + 1), fPos q ∈ bypasses r sIdx j p0 := by
    intro q
    refine ⟨?_, fun m hm _ => hStayTrying m hm, ?_⟩
    · have hlen : xsMid.length = sIdx + 1 := by simp [sIdx, xsMid]
      dsimp only [fPos]
      omega
    · have hgetSuf : (Word.ofList suffix).get? (ds.length + pos q) =
          some ⟨p0, .port .output .grant⟩ := by
        rw [word_ofList_get?_append_right ds bs (pos q)]
        exact hPosGet q
      obtain ⟨t, ht⟩ := ofList_get?_of_map_fst hmap₂ hgetSuf
      refine ⟨t, ?_⟩
      exact (path_ofList_events_append_right s₀ cj xsMid xs₂ (ds.length + pos q)).trans ht
  -- Contradict `BoundedBypass` via finite `Set.encard`.
  have hbound : (bypasses r sIdx j p0).encard ≤ k :=
    bound r hrExec sIdx j hTryingStep p0 hp0ne
  let T : Finset Nat := Finset.univ.image fPos
  have hsub : (T : Set Nat) ⊆ bypasses r sIdx j p0 := by
    intro l hl
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl)
    exact hfPosMem q
  have hTcard : T.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hfPosInj, Finset.card_univ, Fintype.card_fin]
  have henc : ∀ s : Finset Nat, (s : Set Nat).encard = s.card := by
    intro s
    simp
  have hle : ((k + 1 : Nat) : ENat) ≤ (k : ENat) := by
    calc
      ((k + 1 : Nat) : ENat) = (T.card : ENat) := by rw [hTcard]
      _ = (T : Set Nat).encard := (henc T).symm
      _ ≤ (bypasses r sIdx j p0).encard := Set.encard_le_encard hsub
      _ ≤ k := hbound
  have hnat : k + 1 ≤ k := Nat.cast_le.mp hle
  omega

/-! ### Main results -/

/-- Stronger snapshot form of Theorem 10.41: there are `n` reachable cyclic configurations
whose values in the sole shared variable `x` are pairwise distinct. -/
theorem exists_injective_reachable_snapshots {A : Machine M} {k : Nat} (x : M.Var)
    (hsingle : ∀ y : M.Var, y = x) (sol : Solves A) (bound : BoundedBypass A (cyclic M) k) :
    ∃ cut : Fin n → Config (cyclic M),
      (∀ i, Reachable A (cyclic M) (cut i)) ∧
      Function.Injective (fun i => (cut i).1.heap x) := by
  cases n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ N =>
    obtain ⟨s₀, hinit₀⟩ := (closed A (cyclic M)).initialized
    obtain ⟨f, hf⟩ := exists_valid_prefix sol hinit₀ N (Nat.lt_succ_self N)
    let cut : Fin (N + 1) → Config (cyclic M) := fun i => f i.val (Nat.le_of_lt_succ i.isLt)
    refine ⟨cut, ?_, ?_⟩
    · intro i
      obtain ⟨pref, exec⟩ := hf.execAt i.val (Nat.le_of_lt_succ i.isLt)
      exact ⟨s₀, pref, hinit₀, exec⟩
    · intro i j heq
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      have hheap_of_eq : ∀ {a b : Fin (N + 1)},
          (cut a).1.heap x = (cut b).1.heap x → (cut a).1.heap = (cut b).1.heap := by
        intro a b hab
        funext y
        cases hsingle y
        exact hab
      by_cases hij : i.val < j.val
      · have hreach_i : Reachable A (cyclic M) (cut i) := by
          obtain ⟨pref, exec⟩ := hf.execAt i.val (Nat.le_of_lt_succ i.isLt)
          exact ⟨s₀, pref, hinit₀, exec⟩
        have hjpos : 0 < j.val := by omega
        exact contradict_bounded_bypass sol bound hinit₀ hij hreach_i
          (hf.remAfter i.val (Nat.le_of_lt_succ i.isLt))
          (hf.cutStep j.val (Nat.le_of_lt_succ j.isLt) hjpos)
          (hf.agree i.val (Nat.le_of_lt_succ i.isLt) j.val (Nat.le_of_lt_succ j.isLt)
            (Nat.le_of_lt hij))
          (hheap_of_eq heq)
      · have hji : j.val < i.val := by omega
        have hreach_j : Reachable A (cyclic M) (cut j) := by
          obtain ⟨pref, exec⟩ := hf.execAt j.val (Nat.le_of_lt_succ j.isLt)
          exact ⟨s₀, pref, hinit₀, exec⟩
        have hipos : 0 < i.val := by omega
        exact contradict_bounded_bypass sol bound hinit₀ hji hreach_j
          (hf.remAfter j.val (Nat.le_of_lt_succ j.isLt))
          (hf.cutStep i.val (Nat.le_of_lt_succ i.isLt) hipos)
          (hf.agree j.val (Nat.le_of_lt_succ j.isLt) i.val (Nat.le_of_lt_succ i.isLt)
            (Nat.le_of_lt hji))
          (hheap_of_eq heq.symm)

/-- Lynch, *Distributed Algorithms* (1996), §10.9.2, Theorem 10.41 (pp. 314–315):
any mutual exclusion algorithm with bounded bypass using a single shared
read-modify-write variable requires at least `n` distinct values. -/
theorem theorem_10_41 {A : Machine M} {k : Nat} (x : M.Var)
    (hsingle : ∀ y : M.Var, y = x) [Fintype (M.Value x)]
    (sol : Solves A) (bound : BoundedBypass A (cyclic M) k) :
    n ≤ Fintype.card (M.Value x) := by
  obtain ⟨cut, _, hinj⟩ := exists_injective_reachable_snapshots x hsingle sol bound
  let value (i : Fin n) : M.Value x := (cut i).1.heap x
  simpa using Fintype.card_le_of_injective value hinj

end DistributedAlgorithms.MutualExclusion.ValueLowerBound

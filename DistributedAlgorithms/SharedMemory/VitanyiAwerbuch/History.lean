import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.Model

namespace DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

open AtomicHistory RegisterPrecedence

/-- An order-preserving indexing of the original positions that survive
filtering, with both directions of event coverage. -/
structure Projection {α β : Type} (emit : α → Option β) (source : List α) where
  index : Fin (source.filterMap emit).length → Fin source.length
  mono : StrictMono index
  event : ∀ j, emit (source.get (index j)) = some ((source.filterMap emit).get j)
  covers : ∀ i e, emit (source.get i) = some e → ∃ j, index j = i

theorem projection_exists {α β : Type} (emit : α → Option β) (source : List α) :
    Nonempty (Projection emit source) := by
  induction source with
  | nil =>
    exact ⟨⟨Fin.elim0, fun a => Fin.elim0 a, (fun j => Fin.elim0 j), fun i => Fin.elim0 i⟩⟩
  | cons x xs ih =>
    obtain ⟨older⟩ := ih
    cases visible : emit x with
    | none =>
      have eq : (x :: xs).filterMap emit = xs.filterMap emit := by simp [visible]
      let down (j : Fin ((x :: xs).filterMap emit).length) : Fin (xs.filterMap emit).length :=
        j.cast (congrArg List.length eq)
      let up (j : Fin (xs.filterMap emit).length) : Fin ((x :: xs).filterMap emit).length :=
        j.cast (congrArg List.length eq.symm)
      refine ⟨⟨fun j => (older.index (down j)).succ, ?_, ?_, ?_⟩⟩
      · intro a b lt
        exact Nat.succ_lt_succ (older.mono (show down a < down b from lt))
      · intro j
        have event := older.event (down j)
        simpa [down, eq] using event
      · intro i e found
        refine Fin.cases ?_ (fun j => ?_) i found
        · intro found
          change emit x = some e at found
          rw [visible] at found
          cases found
        · intro found
          obtain ⟨k, same⟩ := older.covers j e found
          exact ⟨up k, congrArg Fin.succ same⟩
    | some y =>
      have eq : (x :: xs).filterMap emit = y :: xs.filterMap emit := by simp [visible]
      let down (j : Fin ((x :: xs).filterMap emit).length) :
          Fin ((xs.filterMap emit).length + 1) := j.cast (congrArg List.length eq)
      let up (j : Fin ((xs.filterMap emit).length + 1)) :
          Fin ((x :: xs).filterMap emit).length := j.cast (congrArg List.length eq.symm)
      let index (j : Fin ((x :: xs).filterMap emit).length) : Fin (xs.length + 1) :=
        Fin.cases 0 (fun k => (older.index k).succ) (down j)
      refine ⟨⟨index, ?_, ?_, ?_⟩⟩
      · intro a b lt
        have smaller : down a < down b := lt
        change index a < index b
        unfold index
        rcases Fin.eq_zero_or_eq_succ (down a) with ha | ⟨ia, ha⟩ <;>
          rcases Fin.eq_zero_or_eq_succ (down b) with hb | ⟨ib, hb⟩
        · rw [ha, hb] at smaller
          exact (Nat.lt_irrefl 0 smaller).elim
        · rw [ha,hb]
          simp
        · rw [hb] at smaller
          exact (Nat.not_lt_zero _ smaller).elim
        · rw [ha,hb] at smaller ⊢
          simp only [Fin.cases_succ, Fin.succ_lt_succ_iff]
          exact older.mono (Nat.lt_of_succ_lt_succ smaller)
      · intro j
        have shifted : ((x :: xs).filterMap emit).get j =
            (y :: xs.filterMap emit).get (down j) := by simp [down, eq]
        rw [shifted]
        unfold index
        generalize down j = jj
        refine Fin.cases ?_ (fun k => ?_) jj
        · exact visible
        · exact older.event k
      · intro i e found
        refine Fin.cases ?_ (fun j => ?_) i found
        · intro _
          exact ⟨up 0, rfl⟩
        · intro found
          obtain ⟨k, same⟩ := older.covers j e found
          refine ⟨up k.succ, ?_⟩
          simpa only [index, down, up, Fin.cast_cast, Fin.cast_eq_self, Fin.cases_succ] using
            congrArg Fin.succ same

def Access.visible : Access n Val → Option (Event (Input Val) (Output Val))
  | .external event => some event
  | _ => none

def visibleHistory (word : List (Label n Val)) : History (Input Val) (Output Val) :=
  word.filterMap (fun label => label.2.visible)

theorem visible_event_iff {word : List (Label n Val)} (i : Fin word.length)
    {event : Event (Input Val) (Output Val)} :
    (word.get i).2.visible = some event ↔ (word.get i).2 = .external event := by
  cases h : (word.get i).2 <;> simp [Access.visible]

/-! ### Observable Event Projection -/

/-- The observable invocation/response projection of a physical word. -/
abbrev observe (word : List (Label n Val)) := visibleHistory word

theorem observe_nil {n : Nat} {Val : Type} :
    observe ([] : List (Label n Val)) = [] := rfl

theorem observe_cons_external {n : Nat} {Val : Type}
    (p : Fin n) (e : Event (Input Val) (Output Val)) (rest : List (Label n Val)) :
    observe ((p, .external e) :: rest) = e :: observe rest := rfl

theorem observe_cons_load {n : Nat} {Val : Type}
    (p i j : Fin n) (item : Record Val) (rest : List (Label n Val)) :
    observe ((p, .load i j item) :: rest) = observe rest := rfl

theorem observe_cons_store {n : Nat} {Val : Type}
    (p i j : Fin n) (item : Record Val) (rest : List (Label n Val)) :
    observe ((p, .store i j item) :: rest) = observe rest := rfl

theorem observe_append {n : Nat} {Val : Type}
    (w₁ w₂ : List (Label n Val)) :
    observe (w₁ ++ w₂) = observe w₁ ++ observe w₂ := by
  induction w₁ with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨p, a⟩
    cases a with
    | external e =>
      change e :: observe (rest ++ w₂) = e :: (observe rest ++ observe w₂)
      rw [ih]
    | load i j item => exact ih
    | store i j item => exact ih

theorem observe_snoc_external {n : Nat} {Val : Type}
    (w : List (Label n Val)) (p : Fin n) (e : Event (Input Val) (Output Val)) :
    observe (w ++ [(p, .external e)]) = observe w ++ [e] := by
  rw [observe_append]
  rfl

theorem observe_snoc_load {n : Nat} {Val : Type}
    (w : List (Label n Val)) (p i j : Fin n) (item : Record Val) :
    observe (w ++ [(p, .load i j item)]) = observe w := by
  rw [observe_append]
  simp [visibleHistory, Access.visible]

theorem observe_snoc_store {n : Nat} {Val : Type}
    (w : List (Label n Val)) (p i j : Fin n) (item : Record Val) :
    observe (w ++ [(p, .store i j item)]) = observe w := by
  rw [observe_append]
  simp [visibleHistory, Access.visible]

/-! ### Forward Run Induction -/

theorem Run.fold {m readers : Nat} {Val : Type}
    {s t : State m readers Val} {pref suf : List (Label (m + readers) Val)}
    {P : List (Label (m + readers) Val) → State m readers Val → Prop}
    (step : ∀ {word mid next q a},
      P word mid → Move q mid a next → P (word ++ [(q, a)]) next)
    (acc : P pref s) (rest : Run s suf t) :
    P (pref ++ suf) t := by
  induction rest generalizing pref with
  | nil _ => simpa using acc
  | cons move tail ih =>
    have h := ih (step acc move)
    simpa [List.append_assoc] using h

theorem Run.induction_snoc {m readers : Nat} {Val : Type}
    {s t : State m readers Val} {word : List (Label (m + readers) Val)}
    {P : List (Label (m + readers) Val) → State m readers Val → Prop}
    (base : P [] s)
    (step : ∀ {w mid next q a},
      P w mid → Move q mid a next → P (w ++ [(q, a)]) next)
    (run : Run s word t) :
    P word t :=
  Run.fold (P := P) (pref := []) step base run

/-! ### Local Serial and Phase Status Mechanics -/

def Phase.active : Phase n Val → Bool
  | .idle => false
  | _ => true

theorem Phase.active_eq_false_iff {phase : Phase n Val} :
    phase.active = false ↔ phase = .idle := by
  cases phase <;> simp [Phase.active]

theorem Phase.active_eq_true_iff {phase : Phase n Val} :
    phase.active = true ↔ phase ≠ .idle := by
  cases phase <;> simp [Phase.active]

theorem State.afterLoad_ne_idle {m readers : Nat} {Val : Type}
    (s : State m readers Val) (p : Fin (m + readers))
    (input : Input Val) (j : Fin (m + readers)) (best : Record Val) :
    s.afterLoad p input j best ≠ .idle := by
  unfold State.afterLoad
  split <;> simp

theorem State.afterStore_ne_idle {n : Nat} {Val : Type}
    (input : Input Val) (i : Fin n) (item : Record Val) :
    State.afterStore input i item ≠ .idle := by
  unfold State.afterStore
  split <;> simp

theorem Move.load_active {m readers : Nat} {Val : Type}
    {s t : State m readers Val} {p i j : Fin (m + readers)} {item}
    (step : Move p s (.load i j item) t) (q : Fin (m + readers)) :
    (t.phase q).active = (s.phase q).active := by
  by_cases hq : q = p
  · subst hq
    cases step with
    | load ready =>
      simp only [Function.update_self, ready]
      exact Phase.active_eq_true_iff.mpr fun bad => State.afterLoad_ne_idle _ _ _ _ _ bad
  · rw [step.other_phase hq]

theorem Move.store_active {m readers : Nat} {Val : Type}
    {s t : State m readers Val} {p i j : Fin (m + readers)} {item}
    (step : Move p s (.store i j item) t) (q : Fin (m + readers)) :
    (t.phase q).active = (s.phase q).active := by
  by_cases hq : q = p
  · subst hq
    cases step with
    | store ready =>
      simp only [Function.update_self, ready]
      exact Phase.active_eq_true_iff.mpr fun bad => State.afterStore_ne_idle _ _ _ bad
  · rw [step.other_phase hq]

private theorem length_snoc {α : Type} (l : List α) (x : α) :
    (l ++ [x]).length = l.length + 1 := by
  simp

private def castOld {α : Type} {l : List α} {x : α} (i : Fin l.length) :
    Fin (l ++ [x]).length :=
  ⟨i.val, by rw [length_snoc]; exact Nat.lt_succ_of_lt i.isLt⟩

private def lastIdx {α : Type} (l : List α) (x : α) :
    Fin (l ++ [x]).length :=
  ⟨l.length, by rw [length_snoc]; exact Nat.lt_succ_self l.length⟩

private theorem get_castOld {α : Type} (l : List α) (x : α) (i : Fin l.length) :
    (l ++ [x]).get (castOld i) = l.get i := by
  induction l with
  | nil => exact (Nat.not_lt_zero i.val i.isLt).elim
  | cons a rest ih =>
    cases i with
    | mk n hn =>
      cases n with
      | zero => rfl
      | succ k => exact ih ⟨k, Nat.lt_of_succ_lt_succ hn⟩

private theorem get_lastIdx {α : Type} (l : List α) (x : α) :
    (l ++ [x]).get (lastIdx l x) = x := by
  induction l with
  | nil => rfl
  | cons a rest ih => exact ih

private theorem snoc_cases {α : Type} (l : List α) (x : α) (j : Fin (l ++ [x]).length) :
    (∃ i : Fin l.length, j = castOld i) ∨ j = lastIdx l x := by
  have hlt : j.val < l.length + 1 := by
    rw [← length_snoc l x]
    exact j.isLt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
  · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext h)

private theorem castOld_lt_castOld {α : Type} {l : List α} {x : α} {i j : Fin l.length} :
    castOld (x := x) i < castOld (x := x) j ↔ i < j :=
  Iff.rfl

private theorem castOld_lt_lastIdx {α : Type} {l : List α} {x : α} (i : Fin l.length) :
    castOld (x := x) i < lastIdx l x :=
  i.isLt

private theorem observedResponse_castOld {Input Output : Type}
    {h : History Input Output} {e : Event Input Output} {k : Key} {r : Fin h.length}
    (obs : ObservedResponse h k r) :
    ObservedResponse (h ++ [e]) k (castOld r) := by
  unfold ObservedResponse at obs ⊢
  rw [get_castOld]
  exact obs

/-! ### Well-Formedness and Completion from Run Moves -/

/-- The serial counter distinguishes earlier calls from the one, if any,
that is still pending at this port. -/
private structure PortInv {m readers : Nat} {Val : Type}
    (h : History (Input Val) (Output Val)) (s : State m readers Val)
    (p : Fin (m + readers)) : Prop where
  resp_lt : ∀ r : Fin h.length,
    (h.get r).key.process = p.val → (h.get r).isInvocation = false →
    (h.get r).key.id < s.serial p
  inv_lt_of_idle : s.phase p = .idle → ∀ i : Fin h.length,
    (h.get i).key.process = p.val → (h.get i).isInvocation = true →
    (h.get i).key.id < s.serial p
  inv_le_of_busy : s.phase p ≠ .idle → ∀ i : Fin h.length,
    (h.get i).key.process = p.val → (h.get i).isInvocation = true →
    (h.get i).key.id ≤ s.serial p
  active_inv : s.phase p ≠ .idle →
    ∃ i : Fin h.length, (h.get i).key = s.key p ∧ (h.get i).isInvocation = true
  completed_before_serial : ∀ i : Fin h.length,
    (h.get i).key.process = p.val → (h.get i).isInvocation = true →
    (h.get i).key.id < s.serial p →
    ∃ r : Fin h.length, i < r ∧ ObservedResponse h (h.get i).key r

private structure HistoryInv {m readers : Nat} {Val : Type}
    (h : History (Input Val) (Output Val)) (s : State m readers Val) : Prop where
  wellFormed : WellFormed h
  procBound : ∀ i : Fin h.length, (h.get i).key.process < m + readers
  port : ∀ p : Fin (m + readers), PortInv h s p

private theorem historyInv_start {m readers : Nat} {Val : Type} (initial : Val) :
    HistoryInv ([] : History (Input Val) (Output Val))
      (State.start (m := m) (readers := readers) initial) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i; exact (Nat.not_lt_zero i.val i.isLt).elim
    · intro r; exact (Nat.not_lt_zero r.val r.isLt).elim
    · intro i; exact (Nat.not_lt_zero i.val i.isLt).elim
  · intro i; exact (Nat.not_lt_zero i.val i.isLt).elim
  · intro p
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r; exact (Nat.not_lt_zero r.val r.isLt).elim
    · intro _ i; exact (Nat.not_lt_zero i.val i.isLt).elim
    · intro _ i; exact (Nat.not_lt_zero i.val i.isLt).elim
    · intro hbusy; exact (hbusy rfl).elim
    · intro i; exact (Nat.not_lt_zero i.val i.isLt).elim

private theorem portInv_of_same_status {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {s t : State m readers Val} {p : Fin (m + readers)}
    (hp : PortInv h s p)
    (hser : t.serial p = s.serial p)
    (hact : (t.phase p).active = (s.phase p).active) :
    PortInv h t p := by
  have hidle : t.phase p = .idle ↔ s.phase p = .idle := by
    rw [← Phase.active_eq_false_iff, ← Phase.active_eq_false_iff, hact]
  have hkey : t.key p = s.key p := by
    simp [State.key, hser]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hproc hresp
    rw [hser]
    exact hp.resp_lt r hproc hresp
  · intro hti i hproc hinv
    rw [hser]
    exact hp.inv_lt_of_idle (hidle.mp hti) i hproc hinv
  · intro htb i hproc hinv
    rw [hser]
    exact hp.inv_le_of_busy (fun hsi => htb (hidle.mpr hsi)) i hproc hinv
  · intro htb
    rw [hkey]
    exact hp.active_inv (fun hsi => htb (hidle.mpr hsi))
  · intro i hproc hinv hlt
    rw [hser] at hlt
    exact hp.completed_before_serial i hproc hinv hlt

private theorem historyInv_of_internal {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {s t : State m readers Val}
    (inv : HistoryInv h s)
    (hser : ∀ p, t.serial p = s.serial p)
    (hact : ∀ p, (t.phase p).active = (s.phase p).active) :
    HistoryInv h t :=
  ⟨inv.wellFormed, inv.procBound,
    fun p => portInv_of_same_status (inv.port p) (hser p) (hact p)⟩

private theorem portInv_snoc_other {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {s t : State m readers Val}
    {q : Fin (m + readers)} {e : Event (Input Val) (Output Val)}
    (hq : PortInv h s q)
    (hne : e.key.process ≠ q.val)
    (hser : t.serial q = s.serial q)
    (hphase : t.phase q = s.phase q) :
    PortInv (h ++ [e]) t q := by
  have hkey : t.key q = s.key q := by simp [State.key, hser]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hproc hresp
    rcases snoc_cases h e r with ⟨r0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hresp ⊢
      rw [hser]
      exact hq.resp_lt r0 hproc hresp
    · rw [get_lastIdx] at hproc
      exact (hne hproc).elim
  · intro hti i hproc hinv
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hinv ⊢
      rw [hser]
      exact hq.inv_lt_of_idle (hphase.symm.trans hti) i0 hproc hinv
    · rw [get_lastIdx] at hproc
      exact (hne hproc).elim
  · intro htb i hproc hinv
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hinv ⊢
      rw [hser]
      exact hq.inv_le_of_busy (fun hs => htb (hphase.trans hs)) i0 hproc hinv
    · rw [get_lastIdx] at hproc
      exact (hne hproc).elim
  · intro htb
    obtain ⟨i0, hki, hinv⟩ := hq.active_inv (fun hs => htb (hphase.trans hs))
    refine ⟨castOld i0, ?_, ?_⟩
    · rw [get_castOld, hkey]; exact hki
    · rw [get_castOld]; exact hinv
  · intro i hproc hinv hlt
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hinv hlt ⊢
      rw [hser] at hlt
      obtain ⟨r0, h1, hobs⟩ := hq.completed_before_serial i0 hproc hinv hlt
      exact ⟨castOld r0, castOld_lt_castOld.mpr h1, observedResponse_castOld hobs⟩
    · rw [get_lastIdx] at hproc
      exact (hne hproc).elim

private theorem wellFormed_snoc_invoke {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {s : State m readers Val}
    {p : Fin (m + readers)} {inp : Input Val}
    (wf : WellFormed h) (hp : PortInv h s p) (idle : s.phase p = .idle) :
    WellFormed (h ++ [.invoke (s.key p) inp]) := by
  set e : Event (Input Val) (Output Val) := .invoke (s.key p) inp
  rcases wf with ⟨huniq, hmatch, hbetween⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hkey his
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rcases snoc_cases h e j with ⟨j0, rfl⟩ | rfl
      · rw [get_castOld, get_castOld] at hkey his
        exact congrArg castOld (huniq i0 j0 hkey his)
      · rw [get_castOld, get_lastIdx] at hkey his
        have hproc : (h.get i0).key.process = p.val := congrArg Key.process hkey
        have hid : (h.get i0).key.id = s.serial p := congrArg Key.id hkey
        have hlt := hp.inv_lt_of_idle idle i0 hproc his
        rw [hid] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
    · rcases snoc_cases h e j with ⟨j0, rfl⟩ | rfl
      · rw [get_lastIdx, get_castOld] at hkey his
        have hproc : (h.get j0).key.process = p.val := congrArg Key.process hkey.symm
        have hid : (h.get j0).key.id = s.serial p := congrArg Key.id hkey.symm
        have hlt := hp.inv_lt_of_idle idle j0 hproc his.symm
        rw [hid] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
      · rfl
  · intro r hresp
    rcases snoc_cases h e r with ⟨r0, rfl⟩ | rfl
    · rw [get_castOld] at hresp ⊢
      obtain ⟨i0, hlt, hkey, hinv⟩ := hmatch r0 hresp
      refine ⟨castOld i0, castOld_lt_castOld.mpr hlt, ?_, ?_⟩
      · rw [get_castOld]; exact hkey
      · rw [get_castOld]; exact hinv
    · rw [get_lastIdx] at hresp
      simp [e, Event.isInvocation] at hresp
  · intro i j ⟨hlt, hinvI, hinvJ, hproc⟩
    rcases snoc_cases h e j with ⟨j0, rfl⟩ | rfl
    · rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
      · simp only [get_castOld] at hinvI hinvJ hproc
        obtain ⟨r0, h1, h2, hobs⟩ :=
          hbetween i0 j0 ⟨castOld_lt_castOld.mp hlt, hinvI, hinvJ, hproc⟩
        refine ⟨castOld r0, castOld_lt_castOld.mpr h1, castOld_lt_castOld.mpr h2, ?_⟩
        rw [get_castOld]
        exact observedResponse_castOld hobs
      · exact (Nat.lt_asymm j0.isLt hlt).elim
    · rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
      · simp only [get_castOld, get_lastIdx] at hinvI hproc
        have hprocI : (h.get i0).key.process = p.val := hproc
        have hltSer := hp.inv_lt_of_idle idle i0 hprocI hinvI
        obtain ⟨r0, h1, hobs⟩ := hp.completed_before_serial i0 hprocI hinvI hltSer
        refine ⟨castOld r0, castOld_lt_castOld.mpr h1, castOld_lt_lastIdx r0, ?_⟩
        rw [get_castOld]
        exact observedResponse_castOld hobs
      · exact (Nat.lt_irrefl _ hlt).elim

private theorem portInv_snoc_invoke_self {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {s t : State m readers Val}
    {p : Fin (m + readers)} {inp : Input Val}
    (hp : PortInv h s p) (idle : s.phase p = .idle)
    (hser : t.serial p = s.serial p) (hbusy : t.phase p ≠ .idle) :
    PortInv (h ++ [.invoke (s.key p) inp]) t p := by
  set e : Event (Input Val) (Output Val) := .invoke (s.key p) inp
  have hkey : t.key p = s.key p := by simp [State.key, hser]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hproc hresp
    rcases snoc_cases h e r with ⟨r0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hresp ⊢
      rw [hser]
      exact hp.resp_lt r0 hproc hresp
    · rw [get_lastIdx] at hresp
      simp [e, Event.isInvocation] at hresp
  · intro hti
    exact (hbusy hti).elim
  · intro _ i hproc hinv
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hinv ⊢
      rw [hser]
      exact Nat.le_of_lt (hp.inv_lt_of_idle idle i0 hproc hinv)
    · rw [get_lastIdx, hser]
      exact Nat.le_refl _
  · intro _
    refine ⟨lastIdx h e, ?_, ?_⟩
    · rw [get_lastIdx, hkey]; rfl
    · rw [get_lastIdx]; rfl
  · intro i hproc hinv hlt
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hinv hlt ⊢
      rw [hser] at hlt
      obtain ⟨r0, h1, hobs⟩ := hp.completed_before_serial i0 hproc hinv hlt
      exact ⟨castOld r0, castOld_lt_castOld.mpr h1, observedResponse_castOld hobs⟩
    · rw [get_lastIdx, hser] at hlt
      exact (Nat.lt_irrefl _ hlt).elim

private theorem wellFormed_snoc_reply {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {s : State m readers Val}
    {p : Fin (m + readers)} {out : Output Val}
    (wf : WellFormed h) (hp : PortInv h s p) (busy : s.phase p ≠ .idle) :
    WellFormed (h ++ [.respond (s.key p) out]) := by
  set e : Event (Input Val) (Output Val) := .respond (s.key p) out
  rcases wf with ⟨huniq, hmatch, hbetween⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hkey his
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rcases snoc_cases h e j with ⟨j0, rfl⟩ | rfl
      · rw [get_castOld, get_castOld] at hkey his
        exact congrArg castOld (huniq i0 j0 hkey his)
      · rw [get_castOld, get_lastIdx] at hkey his
        have hproc : (h.get i0).key.process = p.val := congrArg Key.process hkey
        have hid : (h.get i0).key.id = s.serial p := congrArg Key.id hkey
        have hlt := hp.resp_lt i0 hproc his
        rw [hid] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
    · rcases snoc_cases h e j with ⟨j0, rfl⟩ | rfl
      · rw [get_lastIdx, get_castOld] at hkey his
        have hproc : (h.get j0).key.process = p.val := congrArg Key.process hkey.symm
        have hid : (h.get j0).key.id = s.serial p := congrArg Key.id hkey.symm
        have hlt := hp.resp_lt j0 hproc his.symm
        rw [hid] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
      · rfl
  · intro r hresp
    rcases snoc_cases h e r with ⟨r0, rfl⟩ | rfl
    · rw [get_castOld] at hresp ⊢
      obtain ⟨i0, hlt, hkey, hinv⟩ := hmatch r0 hresp
      refine ⟨castOld i0, castOld_lt_castOld.mpr hlt, ?_, ?_⟩
      · rw [get_castOld]; exact hkey
      · rw [get_castOld]; exact hinv
    · obtain ⟨i0, hkey, hinv⟩ := hp.active_inv busy
      refine ⟨castOld i0, castOld_lt_lastIdx i0, ?_, ?_⟩
      · rw [get_castOld, get_lastIdx]; exact hkey
      · rw [get_castOld]; exact hinv
  · intro i j ⟨hlt, hinvI, hinvJ, hproc⟩
    rcases snoc_cases h e j with ⟨j0, rfl⟩ | rfl
    · rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
      · simp only [get_castOld] at hinvI hinvJ hproc
        obtain ⟨r0, h1, h2, hobs⟩ :=
          hbetween i0 j0 ⟨castOld_lt_castOld.mp hlt, hinvI, hinvJ, hproc⟩
        refine ⟨castOld r0, castOld_lt_castOld.mpr h1, castOld_lt_castOld.mpr h2, ?_⟩
        rw [get_castOld]
        exact observedResponse_castOld hobs
      · rw [get_lastIdx] at hinvI
        simp [e, Event.isInvocation] at hinvI
    · rw [get_lastIdx] at hinvJ
      simp [e, Event.isInvocation] at hinvJ

private theorem portInv_snoc_reply_self {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {s t : State m readers Val}
    {p : Fin (m + readers)} {out : Output Val}
    (hp : PortInv h s p) (busy : s.phase p ≠ .idle)
    (hser : t.serial p = s.serial p + 1) (hidle : t.phase p = .idle) :
    PortInv (h ++ [.respond (s.key p) out]) t p := by
  set e : Event (Input Val) (Output Val) := .respond (s.key p) out
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hproc hresp
    rcases snoc_cases h e r with ⟨r0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hresp ⊢
      rw [hser]
      exact Nat.lt_succ_of_lt (hp.resp_lt r0 hproc hresp)
    · rw [get_lastIdx, hser]
      exact Nat.lt_succ_self _
  · intro _ i hproc hinv
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hinv ⊢
      rw [hser]
      exact Nat.lt_succ_of_le (hp.inv_le_of_busy busy i0 hproc hinv)
    · rw [get_lastIdx] at hinv
      simp [e, Event.isInvocation] at hinv
  · intro htb
    exact (htb hidle).elim
  · intro htb
    exact (htb hidle).elim
  · intro i hproc hinv hlt
    rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
    · rw [get_castOld] at hproc hinv hlt ⊢
      rw [hser] at hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt0 | heq0
      · obtain ⟨r0, h1, hobs⟩ := hp.completed_before_serial i0 hproc hinv hlt0
        exact ⟨castOld r0, castOld_lt_castOld.mpr h1, observedResponse_castOld hobs⟩
      · refine ⟨lastIdx h e, castOld_lt_lastIdx i0, ?_⟩
        unfold ObservedResponse
        rw [get_lastIdx]
        refine ⟨?_, rfl⟩
        change s.key p = (h.get i0).key
        cases hk : (h.get i0).key with
        | mk proc id =>
          rw [hk] at hproc heq0
          exact congrArg₂ Key.mk hproc.symm heq0.symm
    · rw [get_lastIdx] at hinv
      simp [e, Event.isInvocation] at hinv

private theorem procBound_snoc {m readers : Nat} {Val : Type}
    {h : History (Input Val) (Output Val)} {e : Event (Input Val) (Output Val)}
    (hb : ∀ i : Fin h.length, (h.get i).key.process < m + readers)
    (he : e.key.process < m + readers) :
    ∀ i : Fin (h ++ [e]).length, ((h ++ [e]).get i).key.process < m + readers := by
  intro i
  rcases snoc_cases h e i with ⟨i0, rfl⟩ | rfl
  · rw [get_castOld]; exact hb i0
  · rw [get_lastIdx]; exact he

private theorem Move.historyInv {m readers : Nat} {Val : Type}
    {s t : State m readers Val} {p : Fin (m + readers)} {a}
    {word : List (Label (m + readers) Val)}
    (inv : HistoryInv (observe word) s) (step : Move p s a t) :
    HistoryInv (observe (word ++ [(p, a)])) t := by
  cases step with
  | invoke idle _ =>
    rw [observe_snoc_external]
    refine ⟨wellFormed_snoc_invoke inv.wellFormed (inv.port p) idle,
      procBound_snoc inv.procBound p.isLt, ?_⟩
    intro q
    by_cases hq : q = p
    · subst hq
      exact portInv_snoc_invoke_self (inv.port q) idle rfl (by simp [Function.update_self])
    · refine portInv_snoc_other (inv.port q) ?_ rfl (by simp [Function.update_of_ne hq])
      intro heq
      exact hq (Fin.ext heq.symm)
  | load ready =>
    rw [observe_snoc_load]
    exact historyInv_of_internal inv (fun _ => rfl) (Move.load_active (Move.load ready))
  | store ready =>
    rw [observe_snoc_store]
    exact historyInv_of_internal inv (fun _ => rfl) (Move.store_active (Move.store ready))
  | reply ready =>
    rw [observe_snoc_external]
    have hbusy : s.phase p ≠ .idle := by rw [ready]; simp
    refine ⟨wellFormed_snoc_reply inv.wellFormed (inv.port p) hbusy,
      procBound_snoc inv.procBound p.isLt, ?_⟩
    intro q
    by_cases hq : q = p
    · subst hq
      exact portInv_snoc_reply_self (inv.port q) hbusy
        (by simp [Function.update_self]) (by simp [Function.update_self])
    · refine portInv_snoc_other (inv.port q) ?_
        (by simp [Function.update_of_ne hq]) (by simp [Function.update_of_ne hq])
      intro heq
      exact hq (Fin.ext heq.symm)

private theorem Run.historyInv {m readers : Nat} {Val : Type} {initial : Val}
    {word : List (Label (m + readers) Val)} {t : State m readers Val}
    (run : Run (State.start initial) word t) :
    HistoryInv (observe word) t :=
  run.induction_snoc (P := fun w st => HistoryInv (observe w) st)
    (historyInv_start initial)
    (fun ih step => step.historyInv ih)

/-- Every initialized run projects to a well-formed observable history,
even when operations are still outstanding. -/
theorem Run.wellFormed {m readers : Nat} {Val : Type} {initial : Val}
    {word : List (Label (m + readers) Val)} {t : State m readers Val}
    (run : Run (State.start initial) word t) :
    WellFormed (observe word) :=
  run.historyInv.wellFormed

/-- Every initialized run ending with all phases idle projects to a
history in which every invocation has a matching later response. -/
theorem Run.allCompleted {m readers : Nat} {Val : Type} {initial : Val}
    {word : List (Label (m + readers) Val)} {t : State m readers Val}
    (run : Run (State.start initial) word t)
    (allIdle : ∀ p : Fin (m + readers), t.phase p = .idle) :
    AllCompleted (observe word) := by
  have inv := run.historyInv
  intro i hinv
  let p : Fin (m + readers) := ⟨((observe word).get i).key.process, inv.procBound i⟩
  have hp := inv.port p
  have hlt := hp.inv_lt_of_idle (allIdle p) i rfl hinv
  obtain ⟨r, _, observed⟩ := hp.completed_before_serial i rfl hinv hlt
  exact ⟨r, observed⟩

abbrev ReplyIndex (h : History In Out) := {r : Fin h.length // (h.get r).isInvocation = false}

private noncomputable def matchingInvocation {h : History In Out} (wf : WellFormed h)
    (r : ReplyIndex h) : Fin h.length :=
  Classical.choose (wf.2.1 r.val r.property)

private theorem matchingInvocation_spec {h : History In Out} (wf : WellFormed h)
    (r : ReplyIndex h) :
    let i := matchingInvocation wf r
    i < r.val ∧ (h.get i).key = (h.get r.val).key ∧ (h.get i).isInvocation = true :=
  Classical.choose_spec (wf.2.1 r.val r.property)

private theorem invocation_payload {e : Event In Out} (kind : e.isInvocation = true) :
    ∃ input, e = .invoke e.key input := by
  cases e with
  | invoke k input => exact ⟨input, rfl⟩
  | respond k out => cases kind

private theorem response_payload {e : Event In Out} (kind : e.isInvocation = false) :
    ∃ out, e = .respond e.key out := by
  cases e with
  | invoke k input => cases kind
  | respond k out => exact ⟨out, rfl⟩

noncomputable def callOfReply {h : History In Out} (wf : WellFormed h) (r : ReplyIndex h) :
    Chosen h where
  key := (h.get r.val).key
  input := Classical.choose (invocation_payload (matchingInvocation_spec wf r).2.2)
  output := Classical.choose (response_payload r.property)
  invocation := matchingInvocation wf r
  response := some r.val

theorem callOfReply_valid {h : History In Out} (wf : WellFormed h) (r : ReplyIndex h) :
    (callOfReply wf r).Valid := by
  have spec := matchingInvocation_spec wf r
  refine ⟨?_, spec.1, Classical.choose_spec (response_payload r.property)⟩
  have hasInput := Classical.choose_spec (invocation_payload spec.2.2)
  exact hasInput.trans (congrArg (fun key => Event.invoke (Output := Out) key _) spec.2.1)

theorem callOfReply_injective_invocation {h : History In Out} (wf : WellFormed h) :
    Function.Injective fun r : ReplyIndex h => (callOfReply wf r).invocation := by
  intro r q equal
  have rSpec := matchingInvocation_spec wf r
  have qSpec := matchingInvocation_spec wf q
  change matchingInvocation wf r = matchingInvocation wf q at equal
  dsimp only at rSpec qSpec
  rw [equal] at rSpec
  exact Subtype.ext (wf.1 r.val q.val (rSpec.2.1.symm.trans qSpec.2.1) (r.property.trans q.property.symm))

noncomputable def callsOfReplies {h : History In Out} (wf : WellFormed h) : List (Chosen h) :=
  ((Finset.univ : Finset (ReplyIndex h)).toList).map (callOfReply wf)

theorem callsOfReplies_selection {h : History In Out} (wf : WellFormed h) :
    Selection h (callsOfReplies wf) := by
  refine ⟨wf, ?_, ?_, ?_⟩
  · intro a member
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp member
    exact callOfReply_valid wf r
  · unfold callsOfReplies
    rw [List.map_map]
    exact List.Nodup.map (callOfReply_injective_invocation wf) (Finset.nodup_toList _)
  · intro r responded
    unfold callsOfReplies
    rw [List.map_map]
    exact List.mem_map.mpr ⟨⟨r, responded⟩, by simp, rfl⟩

theorem callsOfReplies_response {h : History In Out} (wf : WellFormed h)
    (a : Chosen h) (member : a ∈ callsOfReplies wf) : ∃ r, a.response = some r := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp member
  exact ⟨r.val, rfl⟩

theorem callsOfReplies_cover {h : History In Out} (wf : WellFormed h) (complete : AllCompleted h)
    (i : Fin h.length) (invoked : (h.get i).isInvocation = true) :
    ∃ a ∈ callsOfReplies wf, a.invocation = i := by
  obtain ⟨r, observed⟩ := complete i invoked
  let idx : ReplyIndex h := ⟨r, observed.2⟩
  have specs := matchingInvocation_spec wf idx
  refine ⟨callOfReply wf idx, List.mem_map.mpr ⟨idx, by simp, rfl⟩, ?_⟩
  exact wf.1 _ _ (specs.2.1.trans observed.1) (specs.2.2.trans invoked.symm)

end DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

import Std

/-! Finite histories, cut relocation, and replay in an instantaneous shared-memory system. -/

namespace DistributedAlgorithms.SharedMemory.AtomicSubstitution

/-! ## Event Model -/

/-- Events in the concrete (implementation) finite trace. -/
inductive ImplEvent (P U S Inv Resp H : Type) where
  | user (p : P) (u : U)
  | stop (p : P) (s : S)
  | inv (p : P) (i : Inv)
  | resp (p : P) (r : Resp)
  | house (h : H)
  deriving Repr, DecidableEq

/-- A validated instantaneous access at a port. -/
structure Access (P Acc : Type) where
  port : P
  op : Acc
  deriving Repr, DecidableEq

/-- Events in the contracted (abstract/atomic) finite trace. -/
inductive SpecEvent (P U S Acc : Type) where
  | user (p : P) (u : U)
  | stop (p : P) (s : S)
  | access (p : P) (a : Acc)
  deriving Repr, DecidableEq

/-- Externally visible (`user` or `stop`) events preserved by contraction. -/
inductive ExternEvent (P U S : Type) where
  | user (p : P) (u : U)
  | stop (p : P) (s : S)
  deriving Repr, DecidableEq

def SpecEvent.ofAccess {P U S Acc : Type} (a : Access P Acc) : SpecEvent P U S Acc :=
  .access a.port a.op

def SpecEvent.port {P U S Acc : Type} : SpecEvent P U S Acc → P
  | .user p _   => p
  | .stop p _   => p
  | .access p _ => p

def ImplEvent.toSpecList {P U S Inv Resp H Acc : Type} :
    ImplEvent P U S Inv Resp H → List (SpecEvent P U S Acc)
  | .user p u => [.user p u]
  | .stop p s => [.stop p s]
  | .inv _ _  => []
  | .resp _ _ => []
  | .house _  => []

def ImplEvent.toExtern {P U S Inv Resp H : Type} :
    ImplEvent P U S Inv Resp H → Option (ExternEvent P U S)
  | .user p u => some (.user p u)
  | .stop p s => some (.stop p s)
  | .inv _ _  => none
  | .resp _ _ => none
  | .house _  => none

def SpecEvent.toExtern {P U S Acc : Type} :
    SpecEvent P U S Acc → Option (ExternEvent P U S)
  | .user p u   => some (.user p u)
  | .stop p s   => some (.stop p s)
  | .access _ _ => none

def ExternEvent.toUser {P U S : Type} : ExternEvent P U S → Option (P × U)
  | .user p u => some (p, u)
  | .stop _ _ => none

def ExternEvent.toStop {P U S : Type} : ExternEvent P U S → Option (P × S)
  | .user _ _ => none
  | .stop p s => some (p, s)

def ImplEvent.toUser {P U S Inv Resp H : Type} :
    ImplEvent P U S Inv Resp H → Option (P × U)
  | .user p u => some (p, u)
  | _         => none

def SpecEvent.toUser {P U S Acc : Type} :
    SpecEvent P U S Acc → Option (P × U)
  | .user p u => some (p, u)
  | _         => none

def ImplEvent.toStop {P U S Inv Resp H : Type} :
    ImplEvent P U S Inv Resp H → Option (P × S)
  | .stop p s => some (p, s)
  | _         => none

def SpecEvent.toStop {P U S Acc : Type} :
    SpecEvent P U S Acc → Option (P × S)
  | .stop p s => some (p, s)
  | _         => none

def ImplEvent.portOf {P U S Inv Resp H : Type} :
    ImplEvent P U S Inv Resp H → Option P
  | .user p _ => some p
  | .stop p _ => some p
  | .inv p _  => some p
  | .resp p _ => some p
  | .house _  => none

/-- Concrete events that survive contraction and belong to port `p`. -/
def ImplEvent.isRelevantAt {P U S Inv Resp H : Type} (p : P) :
    ImplEvent P U S Inv Resp H → Prop
  | .user q _ => q = p
  | .stop q _ => q = p
  | .inv _ _  => False
  | .resp _ _ => False
  | .house _  => False

/-! ## Cut-Driven Contraction -/

/-- One list of injected instantaneous accesses per cut `0, 1, ..., tr.length`
    (where `tr.length` is the terminal cut). -/
abbrev CutSchedule (P Acc : Type) := Nat → List (Access P Acc)

/-- Half-open contraction of a trace segment starting at event index `idx`:
    before event `idx + k`, injects `cuts (idx + k)` and projects the event. -/
def contractSegment {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) :
    Nat → List (ImplEvent P U S Inv Resp H) → List (SpecEvent P U S Acc)
  | _, [] => []
  | idx, e :: es =>
      (cuts idx).map SpecEvent.ofAccess ++
      e.toSpecList ++
      contractSegment cuts (idx + 1) es

/-- Cut-driven contraction of a finite trace, including the terminal cut at `tr.length`. -/
def contract {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H)) :
    List (SpecEvent P U S Acc) :=
  contractSegment cuts 0 tr ++ (cuts tr.length).map SpecEvent.ofAccess

theorem contractSegment_append {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (idx : Nat)
    (xs ys : List (ImplEvent P U S Inv Resp H)) :
    contractSegment cuts idx (xs ++ ys) =
      contractSegment cuts idx xs ++ contractSegment cuts (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [contractSegment]
  | cons e es ih =>
      simp only [List.cons_append, contractSegment, List.length_cons, ih (idx + 1),
        List.append_assoc]
      have hidx : idx + 1 + es.length = idx + (es.length + 1) := by omega
      rw [hidx]

private theorem contractSegment_congr {P U S Inv Resp H Acc : Type}
    (cuts₁ cuts₂ : CutSchedule P Acc) (idx : Nat)
    (xs : List (ImplEvent P U S Inv Resp H))
    (h : ∀ k, idx ≤ k → k < idx + xs.length → cuts₁ k = cuts₂ k) :
    contractSegment cuts₁ idx xs = contractSegment cuts₂ idx xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons e es ih =>
      have h0 : cuts₁ idx = cuts₂ idx := h idx (Nat.le_refl idx) (by simp)
      have hrest : ∀ k, idx + 1 ≤ k → k < idx + 1 + es.length → cuts₁ k = cuts₂ k := by
        intro k hk1 hk2
        exact h k (by omega) (by simp; omega)
      simp only [contractSegment, h0, ih (idx + 1) hrest]

/-! ## User and Stop Projection Equality -/

def implExternProj {P U S Inv Resp H : Type} (tr : List (ImplEvent P U S Inv Resp H)) :
    List (ExternEvent P U S) :=
  tr.filterMap ImplEvent.toExtern

def specExternProj {P U S Acc : Type} (tr : List (SpecEvent P U S Acc)) :
    List (ExternEvent P U S) :=
  tr.filterMap SpecEvent.toExtern

def implUserProj {P U S Inv Resp H : Type} (tr : List (ImplEvent P U S Inv Resp H)) :
    List (P × U) :=
  tr.filterMap ImplEvent.toUser

def specUserProj {P U S Acc : Type} (tr : List (SpecEvent P U S Acc)) :
    List (P × U) :=
  tr.filterMap SpecEvent.toUser

def implStopProj {P U S Inv Resp H : Type} (tr : List (ImplEvent P U S Inv Resp H)) :
    List (P × S) :=
  tr.filterMap ImplEvent.toStop

def specStopProj {P U S Acc : Type} (tr : List (SpecEvent P U S Acc)) :
    List (P × S) :=
  tr.filterMap SpecEvent.toStop

theorem filterMap_toExtern_ofAccess {P U S Acc : Type} (xs : List (Access P Acc)) :
    (xs.map (SpecEvent.ofAccess (U := U) (S := S))).filterMap SpecEvent.toExtern = [] := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [SpecEvent.ofAccess, SpecEvent.toExtern]

private theorem filterMap_filterMap {α β γ : Type} (f : α → Option β) (g : β → Option γ)
    (xs : List α) :
    (xs.filterMap f).filterMap g = xs.filterMap (fun x => (f x).bind g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hf : f x with
      | none => simp [hf, ih]
      | some b => cases hg : g b <;> simp [hf, hg, ih]

theorem specExternProj_contractSegment {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (idx : Nat) (tr : List (ImplEvent P U S Inv Resp H)) :
    specExternProj (contractSegment cuts idx tr) = implExternProj tr := by
  induction tr generalizing idx with
  | nil => rfl
  | cons e es ih =>
      unfold specExternProj implExternProj at ih ⊢
      simp only [contractSegment, List.filterMap_append, filterMap_toExtern_ofAccess,
        List.nil_append, ih (idx + 1)]
      cases e <;> simp [List.filterMap_cons, ImplEvent.toSpecList, ImplEvent.toExtern, SpecEvent.toExtern]

/-- Contraction preserves all user and stop events in exact order and multiplicity
    (including their relative interleaving). -/
theorem specExternProj_contract {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H)) :
    specExternProj (contract cuts tr) = implExternProj tr := by
  unfold contract specExternProj
  rw [List.filterMap_append, filterMap_toExtern_ofAccess, List.append_nil]
  exact specExternProj_contractSegment cuts 0 tr

/-- Contraction preserves the user-event projection (order and multiplicity). -/
theorem specUserProj_contract {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H)) :
    specUserProj (contract cuts tr) = implUserProj tr := by
  have h1 : specUserProj (contract cuts tr) =
      (specExternProj (contract cuts tr)).filterMap ExternEvent.toUser := by
    unfold specUserProj specExternProj
    rw [filterMap_filterMap]
    have hf : (fun e : SpecEvent P U S Acc => (SpecEvent.toExtern e).bind ExternEvent.toUser) =
        SpecEvent.toUser := by
      funext e; cases e <;> rfl
    rw [hf]
  have h2 : implUserProj tr =
      (implExternProj tr).filterMap ExternEvent.toUser := by
    unfold implUserProj implExternProj
    rw [filterMap_filterMap]
    have hf : (fun e : ImplEvent P U S Inv Resp H => (ImplEvent.toExtern e).bind ExternEvent.toUser) =
        ImplEvent.toUser := by
      funext e; cases e <;> rfl
    rw [hf]
  rw [h1, h2, specExternProj_contract]

/-- Contraction preserves the stop-event projection (order and multiplicity),
    including stop events for callers with pending requests. -/
theorem specStopProj_contract {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H)) :
    specStopProj (contract cuts tr) = implStopProj tr := by
  have h1 : specStopProj (contract cuts tr) =
      (specExternProj (contract cuts tr)).filterMap ExternEvent.toStop := by
    unfold specStopProj specExternProj
    rw [filterMap_filterMap]
    have hf : (fun e : SpecEvent P U S Acc => (SpecEvent.toExtern e).bind ExternEvent.toStop) =
        SpecEvent.toStop := by
      funext e; cases e <;> rfl
    rw [hf]
  have h2 : implStopProj tr =
      (implExternProj tr).filterMap ExternEvent.toStop := by
    unfold implStopProj implExternProj
    rw [filterMap_filterMap]
    have hf : (fun e : ImplEvent P U S Inv Resp H => (ImplEvent.toExtern e).bind ExternEvent.toStop) =
        ImplEvent.toStop := by
      funext e; cases e <;> rfl
    rw [hf]
  rw [h1, h2, specExternProj_contract]

/-! ## Per-Port Order Lemma -/

/-- Per-port projection of an abstract trace, preserving order and multiplicity. -/
def portProj {P U S Acc : Type} [DecidableEq P] (p : P)
    (tr : List (SpecEvent P U S Acc)) : List (SpecEvent P U S Acc) :=
  tr.filter (fun e => decide (e.port = p))

/-- Insert an instantaneous access at cut `c`. -/
def addAccessAt {P Acc : Type} (cuts : CutSchedule P Acc) (c : Nat) (a : Access P Acc) :
    CutSchedule P Acc :=
  fun k => if k = c then a :: cuts k else cuts k

/-- Boundary of a call invoked by port `p` at trace index `i`:
    - `completed`: matched by a response at port `p` at index `b > i`;
    - `stopped`: pending call bounded by a stop event at port `p` at index `b > i`;
    - `terminal`: pending call reaching the end of the finite trace (`b = tr.length`). -/
inductive CallBoundary {P U S Inv Resp H : Type}
    (tr : List (ImplEvent P U S Inv Resp H)) (p : P) (i : Nat) : Nat → Prop where
  | completed (b : Nat) (hb : b < tr.length) (hib : i < b) (r : Resp)
      (hresp : tr[b]'hb = .resp p r) : CallBoundary tr p i b
  | stopped (b : Nat) (hb : b < tr.length) (hib : i < b) (s : S)
      (hstop : tr[b]'hb = .stop p s) : CallBoundary tr p i b
  | terminal (hi : i < tr.length) : CallBoundary tr p i tr.length

theorem CallBoundary.lt {P U S Inv Resp H : Type}
    {tr : List (ImplEvent P U S Inv Resp H)} {p : P} {i b : Nat}
    (h : CallBoundary tr p i b) : i < b := by
  cases h with
  | completed _ _ hib _ _ => exact hib
  | stopped _ _ hib _ _ => exact hib
  | terminal hi => exact hi

theorem CallBoundary.le_length {P U S Inv Resp H : Type}
    {tr : List (ImplEvent P U S Inv Resp H)} {p : P} {i b : Nat}
    (h : CallBoundary tr p i b) : b ≤ tr.length := by
  cases h with
  | completed _ hb _ _ _ => exact Nat.le_of_lt hb
  | stopped _ hb _ _ _ => exact Nat.le_of_lt hb
  | terminal _ => exact Nat.le_refl _

/-- Client-blocking hypothesis on port `p` for a call interval `(i, b]`:
    - strictly between `i` and `b`, `tr` contains no relevant (user or stop) event at `p`;
    - at cuts in `(i, b]`, the ambient schedule injects no other access at `p`. -/
structure ClientBlocking {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i b : Nat) : Prop where
  no_relevant_between : ∀ k (hk : k < tr.length), i < k → k < b → ¬ (tr[k]'hk).isRelevantAt p
  no_other_access : ∀ k, i < k → k ≤ b → ∀ a ∈ cuts k, a.port ≠ p

/-- Strict client-blocking (no event of any kind at port `p` strictly between `i` and `b`)
    implies `ClientBlocking`. -/
theorem ClientBlocking.of_no_port_event {P U S Inv Resp H Acc : Type}
    {cuts : CutSchedule P Acc} {tr : List (ImplEvent P U S Inv Resp H)} {p : P} {i b : Nat}
    (htr : ∀ k (hk : k < tr.length), i < k → k < b → (tr[k]'hk).portOf ≠ some p)
    (hcuts : ∀ k, i < k → k ≤ b → ∀ a ∈ cuts k, a.port ≠ p) :
    ClientBlocking cuts tr p i b where
  no_relevant_between := by
    intro k hk h1 h2 hrel
    have hne := htr k hk h1 h2
    cases he : tr[k]'hk with
    | user q u =>
        simp [he, ImplEvent.isRelevantAt] at hrel
        simp [he, ImplEvent.portOf, hrel] at hne
    | stop q s =>
        simp [he, ImplEvent.isRelevantAt] at hrel
        simp [he, ImplEvent.portOf, hrel] at hne
    | inv _ _ | resp _ _ | house _ =>
        simp [he, ImplEvent.isRelevantAt] at hrel
  no_other_access := hcuts

private theorem portProj_nil {P U S Acc : Type} [DecidableEq P] (p : P) :
    portProj p ([] : List (SpecEvent P U S Acc)) = [] := rfl

theorem portProj_append {P U S Acc : Type} [DecidableEq P] (p : P)
    (xs ys : List (SpecEvent P U S Acc)) :
    portProj p (xs ++ ys) = portProj p xs ++ portProj p ys := by
  simp [portProj]

private theorem portProj_ofAccess_eq_nil {P U S Acc : Type} [DecidableEq P] (p : P)
    (xs : List (Access P Acc)) (h : ∀ a ∈ xs, a.port ≠ p) :
    portProj p (xs.map (SpecEvent.ofAccess (U := U) (S := S))) = [] := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      have ha : a.port ≠ p := h a (by simp)
      have has : ∀ b ∈ as, b.port ≠ p := fun b hb => h b (by simp [hb])
      unfold portProj at ih ⊢
      rw [List.map_cons, List.filter_cons]
      have head : decide ((SpecEvent.ofAccess (U := U) (S := S) a).port = p) = false :=
        decide_eq_false_iff_not.mpr ha
      rw [head]
      exact ih has

theorem portProj_toSpecList_eq_nil {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (p : P) (e : ImplEvent P U S Inv Resp H) (h : ¬ e.isRelevantAt p) :
    portProj p (e.toSpecList (Acc := Acc)) = [] := by
  cases e with
  | user q u =>
      have hne : q ≠ p := h
      simp [portProj, ImplEvent.toSpecList, SpecEvent.port, hne]
  | stop q s =>
      have hne : q ≠ p := h
      simp [portProj, ImplEvent.toSpecList, SpecEvent.port, hne]
  | inv _ _ => rfl
  | resp _ _ => rfl
  | house _ => rfl

private theorem list_drop_eq_cons {α : Type} (xs : List α) (c : Nat) (hc : c < xs.length) :
    xs.drop c = xs[c]'hc :: xs.drop (c + 1) := by
  induction xs generalizing c with
  | nil => simp at hc
  | cons x xs ih =>
      cases c with
      | zero => rfl
      | succ c' =>
          simp only [List.drop_succ_cons, List.getElem_cons_succ]
          exact ih c' (by simp at hc; omega)

private theorem list_take_split {α : Type} (xs : List α) (m n : Nat) (hmn : m ≤ n) :
    xs.take n = xs.take m ++ (xs.drop m).take (n - m) := by
  induction xs generalizing m n with
  | nil => simp
  | cons x xs ih =>
      cases m with
      | zero => simp
      | succ m' =>
          cases n with
          | zero => omega
          | succ n' =>
              simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
                Nat.succ_sub_succ_eq_sub]
              exact congrArg (x :: ·) (ih m' n' (by omega))

private theorem list_drop_split {α : Type} (xs : List α) (m n : Nat) (hmn : m ≤ n) :
    xs.drop m = (xs.drop m).take (n - m) ++ xs.drop n := by
  induction xs generalizing m n with
  | nil => simp
  | cons x xs ih =>
      cases m with
      | zero =>
          simp only [List.drop_zero, Nat.sub_zero]
          exact (List.take_append_drop n (x :: xs)).symm
      | succ m' =>
          cases n with
          | zero => omega
          | succ n' =>
              simp only [List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
              exact ih m' n' (by omega)

/-- Inserting an access at any cut `c ≤ tr.length` splits the contracted trace at `c`. -/
theorem contract_addAccessAt {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (c : Nat) (hc : c ≤ tr.length) (a : Access P Acc) :
    contract (addAccessAt cuts c a) tr =
      contractSegment cuts 0 (tr.take c) ++
      [SpecEvent.ofAccess a] ++
      contractSegment cuts c (tr.drop c) ++
      (cuts tr.length).map SpecEvent.ofAccess := by
  unfold contract
  by_cases hlt : c < tr.length
  · have htake_len : (tr.take c).length = c := List.length_take_of_le hc
    have hpre :
        contractSegment (addAccessAt cuts c a) 0 (tr.take c) =
          contractSegment cuts 0 (tr.take c) := by
      apply contractSegment_congr
      intro k _ hk
      have hne : k ≠ c := by omega
      simp [addAccessAt, hne]
    have hpost :
        contractSegment (addAccessAt cuts c a) (c + 1) (tr.drop (c + 1)) =
          contractSegment cuts (c + 1) (tr.drop (c + 1)) := by
      apply contractSegment_congr
      intro k hk _
      have hne : k ≠ c := by omega
      simp [addAccessAt, hne]
    have hterm : addAccessAt cuts c a tr.length = cuts tr.length := by
      have hne : tr.length ≠ c := by omega
      simp [addAccessAt, hne]
    have hseg :
        contractSegment (addAccessAt cuts c a) 0 tr =
          contractSegment cuts 0 (tr.take c) ++
          [SpecEvent.ofAccess a] ++
          contractSegment cuts c (tr.drop c) := by
      calc
        contractSegment (addAccessAt cuts c a) 0 tr
            = contractSegment (addAccessAt cuts c a) 0 (tr.take c ++ tr.drop c) := by
                rw [List.take_append_drop]
        _ = contractSegment (addAccessAt cuts c a) 0 (tr.take c) ++
            contractSegment (addAccessAt cuts c a) c (tr.drop c) := by
                rw [contractSegment_append, Nat.zero_add, htake_len]
        _ = contractSegment cuts 0 (tr.take c) ++
            contractSegment (addAccessAt cuts c a) c (tr[c]'hlt :: tr.drop (c + 1)) := by
                rw [hpre, list_drop_eq_cons tr c hlt]
        _ = contractSegment cuts 0 (tr.take c) ++
            [SpecEvent.ofAccess a] ++
            contractSegment cuts c (tr[c]'hlt :: tr.drop (c + 1)) := by
                simp only [contractSegment, addAccessAt, ite_true, List.map_cons, hpost,
                  List.cons_append, List.nil_append, List.append_assoc]
        _ = contractSegment cuts 0 (tr.take c) ++
            [SpecEvent.ofAccess a] ++
            contractSegment cuts c (tr.drop c) := by
                rw [← list_drop_eq_cons tr c hlt]
    rw [hseg, hterm]
  · have heq : c = tr.length := by omega
    subst heq
    have hpre :
        contractSegment (addAccessAt cuts tr.length a) 0 tr =
          contractSegment cuts 0 tr := by
      apply contractSegment_congr
      intro k _ hk
      have hne : k ≠ tr.length := by omega
      simp [addAccessAt, hne]
    rw [hpre, List.take_length, List.drop_length]
    simp only [contractSegment, addAccessAt, ite_true, List.map_cons,
      List.cons_append, List.nil_append, List.append_nil, List.append_assoc]

private theorem portProj_contractSegment_eq_nil {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (p : P) (idx : Nat) (xs : List (ImplEvent P U S Inv Resp H))
    (hcuts : ∀ k, idx ≤ k → k < idx + xs.length → ∀ a ∈ cuts k, a.port ≠ p)
    (hevs : ∀ j (hj : j < xs.length), ¬ (xs[j]'hj).isRelevantAt p) :
    portProj p (contractSegment cuts idx xs) = [] := by
  induction xs generalizing idx with
  | nil => rfl
  | cons e es ih =>
      have hc0 : ∀ a ∈ cuts idx, a.port ≠ p := hcuts idx (Nat.le_refl idx) (by simp)
      have he0 : ¬ e.isRelevantAt p := hevs 0 (by simp)
      have hcrest : ∀ k, idx + 1 ≤ k → k < idx + 1 + es.length → ∀ a ∈ cuts k, a.port ≠ p := by
        intro k hk1 hk2
        exact hcuts k (by omega) (by simp; omega)
      have herest : ∀ j (hj : j < es.length), ¬ (es[j]'hj).isRelevantAt p := by
        intro j hj
        exact hevs (j + 1) (by simp; omega)
      simp only [contractSegment, portProj_append, portProj_ofAccess_eq_nil p _ hc0,
        portProj_toSpecList_eq_nil p e he0, ih (idx + 1) hcrest herest, List.nil_append]

private theorem portProj_contractSegment_slice_eq_nil {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i b m n : Nat)
    (him : i < m) (hmn : m ≤ n) (hnb : n ≤ b) (hb : b ≤ tr.length)
    (hblk : ClientBlocking cuts tr p i b) :
    portProj p (contractSegment cuts m ((tr.drop m).take (n - m))) = [] := by
  have hlen : ((tr.drop m).take (n - m)).length = n - m := by
    simp [List.length_take, List.length_drop]
    omega
  apply portProj_contractSegment_eq_nil
  · intro k hk1 hk2
    exact hblk.no_other_access k (by omega) (by omega)
  · intro j hj
    have hmj : m + j < tr.length := by omega
    have heq : ((tr.drop m).take (n - m))[j]'hj = tr[m + j]'hmj := by
      simp [List.getElem_take, List.getElem_drop]
    rw [heq]
    exact hblk.no_relevant_between (m + j) hmj (by omega) (by omega)

/-- Under client-blocking on `(i, b]`, the port-`p` projection of inserting `a` at any cut
    `c ∈ (i, b]` is independent of the choice of `c`. -/
theorem portProj_contract_addAccessAt_in_interval {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i b c : Nat)
    (hb : b ≤ tr.length) (hic : i < c) (hcb : c ≤ b)
    (hblk : ClientBlocking cuts tr p i b)
    (a : Access P Acc) (ha : a.port = p) :
    portProj p (contract (addAccessAt cuts c a) tr) =
      portProj p (contractSegment cuts 0 (tr.take (i + 1))) ++
      [SpecEvent.ofAccess a] ++
      portProj p (contractSegment cuts b (tr.drop b)) ++
      portProj p ((cuts tr.length).map SpecEvent.ofAccess) := by
  have hc_le : c ≤ tr.length := Nat.le_trans hcb hb
  rw [contract_addAccessAt cuts tr c hc_le a]
  simp only [portProj_append]
  have hmid : portProj p ([SpecEvent.ofAccess a] : List (SpecEvent P U S Acc)) =
      [SpecEvent.ofAccess a] := by
    simp [portProj, SpecEvent.ofAccess, SpecEvent.port, ha]
  have hleft :
      portProj p (contractSegment cuts 0 (tr.take c)) =
        portProj p (contractSegment cuts 0 (tr.take (i + 1))) := by
    rw [list_take_split tr (i + 1) c (by omega), contractSegment_append, Nat.zero_add,
      List.length_take_of_le (by omega), portProj_append,
      portProj_contractSegment_slice_eq_nil cuts tr p i b (i + 1) c
        (by omega) (by omega) hcb hb hblk,
      List.append_nil]
  have hright :
      portProj p (contractSegment cuts c (tr.drop c)) =
        portProj p (contractSegment cuts b (tr.drop b)) := by
    have hlen : ((tr.drop c).take (b - c)).length = b - c := by
      simp [List.length_take, List.length_drop]
      omega
    have hcb_add : c + (b - c) = b := by omega
    rw [list_drop_split tr c b hcb, contractSegment_append, hlen, hcb_add, portProj_append,
      portProj_contractSegment_slice_eq_nil cuts tr p i b c b
        hic hcb (Nat.le_refl b) hb hblk,
      List.nil_append]
  rw [hmid, hleft, hright]

/-- Per-port order lemma: for a call at port `p` invoked at index `i` with boundary `b`
    (response, stop, or terminal) and client-blocking on `(i, b]`, moving the call's
    instantaneous access between any two cuts `c₁, c₂ ∈ (i, b]` preserves the port-`p`
    event sequence identically. -/
theorem portProj_move_access {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i b c₁ c₂ : Nat)
    (req : Inv) (hi : i < tr.length) (_hinv : tr[i]'hi = .inv p req)
    (hbd : CallBoundary tr p i b)
    (hc₁ : i < c₁ ∧ c₁ ≤ b) (hc₂ : i < c₂ ∧ c₂ ≤ b)
    (hblk : ClientBlocking cuts tr p i b)
    (a : Access P Acc) (ha : a.port = p) :
    portProj p (contract (addAccessAt cuts c₁ a) tr) =
      portProj p (contract (addAccessAt cuts c₂ a) tr) := by
  rw [portProj_contract_addAccessAt_in_interval cuts tr p i b c₁ hbd.le_length hc₁.1 hc₁.2 hblk a ha,
      portProj_contract_addAccessAt_in_interval cuts tr p i b c₂ hbd.le_length hc₂.1 hc₂.2 hblk a ha]

/-- Moving an access from the immediate post-invocation cut `i + 1` to its selected cut `c`
    in `(i, b]` preserves the port-`p` event order. -/
theorem portProj_move_from_inv_to_cut {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i b c : Nat)
    (req : Inv) (hi : i < tr.length) (hinv : tr[i]'hi = .inv p req)
    (hbd : CallBoundary tr p i b)
    (hc : i < c ∧ c ≤ b)
    (hblk : ClientBlocking cuts tr p i b)
    (a : Access P Acc) (ha : a.port = p) :
    portProj p (contract (addAccessAt cuts c a) tr) =
      portProj p (contract (addAccessAt cuts (i + 1) a) tr) :=
  portProj_move_access cuts tr p i b c (i + 1) req hi hinv hbd hc ⟨by omega, hbd.lt⟩ hblk a ha

/-- Boundary corollary for a completed call (`tr[b] = .resp p r`):
    the response disappears and the access sits cleanly between the prefix and suffix. -/
theorem portProj_completed_call {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i b c : Nat)
    (req : Inv) (hi : i < tr.length) (_hinv : tr[i]'hi = .inv p req)
    (hb : b < tr.length) (hib : i < b) (r : Resp) (hresp : tr[b]'hb = .resp p r)
    (hc : i < c ∧ c ≤ b)
    (hblk : ClientBlocking cuts tr p i b)
    (a : Access P Acc) (ha : a.port = p) :
    portProj p (contract (addAccessAt cuts c a) tr) =
      portProj p (contractSegment cuts 0 (tr.take (i + 1))) ++
      [SpecEvent.ofAccess a] ++
      portProj p (contractSegment cuts (b + 1) (tr.drop (b + 1))) ++
      portProj p ((cuts tr.length).map SpecEvent.ofAccess) := by
  rw [portProj_contract_addAccessAt_in_interval cuts tr p i b c (Nat.le_of_lt hb) hc.1 hc.2 hblk a ha]
  have hdrop : portProj p (contractSegment cuts b (tr.drop b)) =
      portProj p (contractSegment cuts (b + 1) (tr.drop (b + 1))) := by
    rw [list_drop_eq_cons tr b hb]
    have hcb : ∀ x ∈ cuts b, x.port ≠ p := hblk.no_other_access b hib (Nat.le_refl b)
    simp only [contractSegment, hresp, ImplEvent.toSpecList, portProj_append,
      portProj_ofAccess_eq_nil p _ hcb, portProj_nil, List.nil_append]
  rw [hdrop]

/-- Boundary corollary for a pending call bounded by a stop event (`tr[b] = .stop p s`):
    the access is placed before the stop event, and the stop event is preserved. -/
theorem portProj_stopped_pending_call {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i b c : Nat)
    (req : Inv) (hi : i < tr.length) (_hinv : tr[i]'hi = .inv p req)
    (hb : b < tr.length) (hib : i < b) (s : S) (hstop : tr[b]'hb = .stop p s)
    (hc : i < c ∧ c ≤ b)
    (hblk : ClientBlocking cuts tr p i b)
    (a : Access P Acc) (ha : a.port = p) :
    portProj p (contract (addAccessAt cuts c a) tr) =
      portProj p (contractSegment cuts 0 (tr.take (i + 1))) ++
      [SpecEvent.ofAccess a, SpecEvent.stop p s] ++
      portProj p (contractSegment cuts (b + 1) (tr.drop (b + 1))) ++
      portProj p ((cuts tr.length).map SpecEvent.ofAccess) := by
  rw [portProj_contract_addAccessAt_in_interval cuts tr p i b c (Nat.le_of_lt hb) hc.1 hc.2 hblk a ha]
  have hdrop : portProj p (contractSegment cuts b (tr.drop b)) =
      [SpecEvent.stop p s] ++ portProj p (contractSegment cuts (b + 1) (tr.drop (b + 1))) := by
    rw [list_drop_eq_cons tr b hb]
    have hcb : ∀ x ∈ cuts b, x.port ≠ p := hblk.no_other_access b hib (Nat.le_refl b)
    have hst : portProj p ([SpecEvent.stop p s] : List (SpecEvent P U S Acc)) =
        [SpecEvent.stop p s] := by
      simp [portProj, SpecEvent.port]
    simp only [contractSegment, hstop, ImplEvent.toSpecList, portProj_append,
      portProj_ofAccess_eq_nil p _ hcb, hst, List.nil_append]
  rw [hdrop]
  simp [List.append_assoc]

/-- Boundary corollary for a pending call reaching the terminal boundary (`b = tr.length`):
    the access (including at the terminal cut `c = tr.length`) is appended to the port's history. -/
theorem portProj_terminal_pending_call {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (cuts : CutSchedule P Acc) (tr : List (ImplEvent P U S Inv Resp H))
    (p : P) (i c : Nat)
    (req : Inv) (hi : i < tr.length) (_hinv : tr[i]'hi = .inv p req)
    (hc : i < c ∧ c ≤ tr.length)
    (hblk : ClientBlocking cuts tr p i tr.length)
    (a : Access P Acc) (ha : a.port = p) :
    portProj p (contract (addAccessAt cuts c a) tr) =
      portProj p (contractSegment cuts 0 (tr.take (i + 1))) ++
      [SpecEvent.ofAccess a] := by
  rw [portProj_contract_addAccessAt_in_interval cuts tr p i tr.length c (Nat.le_refl _) hc.1 hc.2 hblk a ha]
  have hterm : ∀ x ∈ cuts tr.length, x.port ≠ p :=
    hblk.no_other_access tr.length hi (Nat.le_refl _)
  rw [List.drop_length, portProj_ofAccess_eq_nil p _ hterm]
  simp only [contractSegment, portProj_nil, List.append_nil]

section ConcreteReplay

variable {Slot Event : Type} {State : Slot → Type}

/-- A trace of transitions, without fixing its last state. -/
def Replays {St Ev : Type} (step : St → Ev → St → Prop) :
    St → List Ev → Prop
  | _, [] => True
  | s, a :: as => ∃ t, step s a t ∧ Replays step t as

/-- An action updates each participating coordinate according to its local
rule and leaves all other coordinates alone. -/
def jointStep (active : Event → Slot → Bool)
    (step : (i : Slot) → State i → Event → State i → Prop)
    (s : (i : Slot) → State i) (a : Event) (t : (i : Slot) → State i) : Prop :=
  ∀ i, if active a i then step i (s i) a (t i) else t i = s i

/-- Pasting local sequential executions gives an actual replay of the joint
transition system. Unlike a single-owner product, one access can update its
caller and the addressed cell together. -/
theorem replay_of_coordinate_replays
    (active : Event → Slot → Bool)
    (step : (i : Slot) → State i → Event → State i → Prop)
    {s : (i : Slot) → State i} {xs : List Event}
    (localReplay : ∀ i, Replays (step i) (s i) (xs.filter fun a => active a i)) :
    Replays (jointStep active step) s xs := by
  classical
  induction xs generalizing s with
  | nil => trivial
  | cons a tail ih =>
    have witnesses (i : Slot) : ∃ t,
        (if active a i then step i (s i) a t else t = s i) ∧
        Replays (step i) t (tail.filter fun b => active b i) := by
      have run := localReplay i
      cases hit : active a i with
      | false =>
        have rest : Replays (step i) (s i) (tail.filter fun b => active b i) := by
          simpa [hit] using run
        exact ⟨s i, by simp, rest⟩
      | true =>
        have withHead : Replays (step i) (s i) (a :: tail.filter fun b => active b i) := by
          simpa [hit] using run
        obtain ⟨t, head, rest⟩ := withHead
        exact ⟨t, by simpa using head, rest⟩
    let next := fun i => (witnesses i).choose
    exact ⟨next, fun i => (witnesses i).choose_spec.1,
      ih (fun i => (witnesses i).choose_spec.2)⟩

end ConcreteReplay

section SharedVariables

variable {P X U S Acc : Type} [DecidableEq P] [DecidableEq X]
variable {Client : P → Type} {Cell : X → Type}

/-- Components of the original instantaneous shared-memory system. -/
def Coordinate (Client : P → Type) (Cell : X → Type) : P ⊕ X → Type
  | .inl p => Client p
  | .inr x => Cell x

/-- Visible events reach one port. An instantaneous access reaches the
requesting port and the addressed variable together. -/
def participates (address : Acc → X) (e : SpecEvent P U S Acc) : P ⊕ X → Bool
  | .inl p => decide (e.port = p)
  | .inr x =>
    match e with
    | .access _ a => decide (address a = x)
    | .user .. | .stop .. => false

def cellProj (address : Acc → X) (x : X) (xs : List (SpecEvent P U S Acc)) :
    List (SpecEvent P U S Acc) :=
  xs.filter (fun e => participates address e (.inr x))

def coordinateStep
    (clientStep : (p : P) → Client p → SpecEvent P U S Acc → Client p → Prop)
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop) :
    (i : P ⊕ X) → Coordinate Client Cell i → SpecEvent P U S Acc →
      Coordinate Client Cell i → Prop
  | .inl p => clientStep p
  | .inr x => cellStep x

/-- Once each client and each variable has a legal local projection, the
contracted trace is realized by the original instantaneous transition system.
The visible trace preserves user actions and stop events together. -/
theorem legal_contraction_of_local_replays
    {Inv Resp H : Type}
    (address : Acc → X) (cuts : CutSchedule P Acc)
    (tr : List (ImplEvent P U S Inv Resp H))
    (clientStep : (p : P) → Client p → SpecEvent P U S Acc → Client p → Prop)
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (initial : (i : P ⊕ X) → Coordinate Client Cell i)
    (ports : ∀ p, Replays (clientStep p) (initial (.inl p))
      (portProj p (contract cuts tr)))
    (cells : ∀ x, Replays (cellStep x) (initial (.inr x))
      (cellProj address x (contract cuts tr))) :
    Replays (jointStep (participates address) (coordinateStep clientStep cellStep))
      initial (contract cuts tr) ∧
    specExternProj (contract cuts tr) = implExternProj tr := by
  refine ⟨replay_of_coordinate_replays _ _ ?_, specExternProj_contract cuts tr⟩
  intro i
  cases i with
  | inl p => exact ports p
  | inr x => exact cells x

end SharedVariables

/-- One access together with the invocation index and the response, stop,
or terminal boundary that bounds its serialization interval. -/
structure Call (P Acc : Type) where
  access : Access P Acc
  invocation : Nat
  boundary : Nat

section Relocation

variable {P Acc : Type}

def Call.Separate (a b : Call P Acc) : Prop :=
  a.access.port = b.access.port →
    a.boundary ≤ b.invocation ∨ b.boundary ≤ a.invocation

/-- The ordering of the list breaks ties between accesses at one cut. -/
def schedule (cut : Call P Acc → Nat) : List (Call P Acc) → CutSchedule P Acc
  | [] => fun _ => []
  | a :: tail => addAccessAt (schedule cut tail) (cut a) a.access

theorem mem_schedule {cut : Call P Acc → Nat} {calls : List (Call P Acc)}
    {k : Nat} {op : Access P Acc} (member : op ∈ schedule cut calls k) :
    ∃ a ∈ calls, cut a = k ∧ a.access = op := by
  induction calls with
  | nil => cases member
  | cons a tail ih =>
    unfold schedule addAccessAt at member
    split at member
    next eq =>
      rcases List.mem_cons.mp member with head | rest
      · exact ⟨a, by simp, eq.symm, head.symm⟩
      · obtain ⟨b, hb, hk, hop⟩ := ih rest
        exact ⟨b, List.mem_cons_of_mem _ hb, hk, hop⟩
    next =>
      obtain ⟨b, hb, hk, hop⟩ := ih member
      exact ⟨b, List.mem_cons_of_mem _ hb, hk, hop⟩

private theorem portProj_add_at_other
    {P U S Inv Resp H Acc : Type} [DecidableEq P]
    {p : P} {a : Access P Acc} {k : Nat} (other : a.port ≠ p)
    (tr : List (ImplEvent P U S Inv Resp H)) (bound : k ≤ tr.length)
    (cuts : CutSchedule P Acc) :
    portProj p (contract (addAccessAt cuts k a) tr) = portProj p (contract cuts tr) := by
  have original : contract cuts tr =
      contractSegment cuts 0 (tr.take k) ++ contractSegment cuts k (tr.drop k) ++
        (cuts tr.length).map SpecEvent.ofAccess := by
    unfold contract
    rw [← List.take_append_drop k tr, contractSegment_append,
      List.length_take_of_le bound, Nat.zero_add, List.take_append_drop]
  rw [contract_addAccessAt cuts tr k bound, original]
  have vanish : portProj p ([SpecEvent.ofAccess a] : List (SpecEvent P U S Acc)) = [] :=
    portProj_ofAccess_eq_nil p [a] (by simpa using other)
  simp only [portProj_append, vanish, List.append_nil]

/-- Port projection of the inserted accesses at one cut. -/
def accessProj [DecidableEq P] (p : P) (xs : List (Access P Acc)) :
    List (Access P Acc) :=
  xs.filter (fun a => decide (a.port = p))

theorem portProj_mapAccess {P U S Acc : Type} [DecidableEq P]
    (p : P) (xs : List (Access P Acc)) :
    portProj p (xs.map (SpecEvent.ofAccess (U := U) (S := S))) =
      (accessProj p xs).map SpecEvent.ofAccess := by
  rw [portProj, List.filter_map]
  rfl

/-- At a port, only the local access list at each cut contributes to the
contracted event sequence. The order of other ports' accesses can vary. -/
theorem portProj_contract_congr
    {P U S Inv Resp H Acc : Type} [DecidableEq P] (p : P)
    (tr : List (ImplEvent P U S Inv Resp H)) {left right : CutSchedule P Acc}
    (same : ∀ k, accessProj p (left k) = accessProj p (right k)) :
    portProj p (contract left tr) = portProj p (contract right tr) := by
  have segment (idx : Nat) :
      portProj p (contractSegment left idx tr) =
        portProj p (contractSegment right idx tr) := by
    induction tr generalizing idx with
    | nil => rfl
    | cons e es ih =>
      simp only [contractSegment, portProj_append, portProj_mapAccess, same idx, ih]
  simp only [contract, portProj_append, segment, portProj_mapAccess, same tr.length]

/-- A cut cannot contain two accesses by the same port if that port's
invocation intervals have disjoint admissible cuts. -/
theorem accessProj_schedule_pairwise_false [DecidableEq P]
    (p : P) (k : Nat) (cut : Call P Acc → Nat) (calls : List (Call P Acc))
    (separate : calls.Pairwise Call.Separate)
    (legal : ∀ a ∈ calls, a.invocation < cut a ∧ cut a ≤ a.boundary) :
    (accessProj p (schedule cut calls k)).Pairwise (fun _ _ => False) := by
  induction calls with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp separate
    have validTail : ∀ b ∈ as, b.invocation < cut b ∧ cut b ≤ b.boundary :=
      fun b hb => legal b (List.mem_cons_of_mem _ hb)
    by_cases idx : k = cut a
    · by_cases own : a.access.port = p
      · have form : accessProj p (schedule cut (a :: as) k) =
            a.access :: accessProj p (schedule cut as k) := by
          simp [accessProj, schedule, addAccessAt, idx, own]
        rw [form, List.pairwise_cons]
        refine ⟨?_, ih tail validTail⟩
        intro b hb
        have obs := List.mem_filter.mp hb
        obtain ⟨c, hc, cutC, rfl⟩ := mem_schedule obs.1
        have same : a.access.port = c.access.port :=
          own.trans (of_decide_eq_true obs.2).symm
        have sep := head c hc same
        have validHead := legal a (by simp)
        have validOther := validTail c hc
        omega
      · simpa [accessProj, schedule, addAccessAt, idx, own] using ih tail validTail
    · simpa [schedule, addAccessAt, idx] using ih tail validTail

theorem schedule_append (cut : Call P Acc → Nat) (xs ys : List (Call P Acc))
    (k : Nat) : schedule cut (xs ++ ys) k = schedule cut xs k ++ schedule cut ys k := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : k = cut a
    · subst k; simp [schedule, addAccessAt, ih]
    · simp [schedule, addAccessAt, eq, ih]

private theorem separate_symm {a b : Call P Acc} (h : a.Separate b) :
    b.Separate a := fun eq => (h eq.symm).symm

theorem accessProj_nil_of_other [DecidableEq P]
    (p : P) (xs : List (Access P Acc)) (h : ∀ x ∈ xs, x.port ≠ p) :
    accessProj p xs = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simp [h x hx]

private theorem portProj_rotate_access
    {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (p : P) (tr : List (ImplEvent P U S Inv Resp H))
    (before after : CutSchedule P Acc) (k : Nat) (a : Access P Acc)
    (free : ∀ x ∈ before k, x.port ≠ a.port) :
    portProj p (contract (fun j => before j ++ addAccessAt after k a j) tr) =
      portProj p (contract (addAccessAt (fun j => before j ++ after j) k a) tr) := by
  apply portProj_contract_congr
  intro j
  by_cases atCut : j = k
  · subst j
    by_cases same : a.port = p
    · have empty := accessProj_nil_of_other p (before k) (fun x hx => same ▸ free x hx)
      unfold addAccessAt
      simp only [ite_true, accessProj, List.filter_append, List.filter_cons,
        same, decide_true] at empty ⊢
      simp [empty]
    · simp [accessProj, addAccessAt, List.filter_append, same]
  · simp [addAccessAt, atCut]

/-- All calls of a blocking client can be moved to their serialization cuts.
The proof maintains an already relocated prefix, and commutes each next
access through its own interval without disturbing any port projection. -/
theorem portProj_relocate_all
    {P U S Inv Resp H Acc : Type} [DecidableEq P]
    (tr : List (ImplEvent P U S Inv Resp H)) (calls : List (Call P Acc))
    (p : P) (cut₁ cut₂ : Call P Acc → Nat)
    (separate : calls.Pairwise Call.Separate)
    (bounds : ∀ a ∈ calls, a.boundary ≤ tr.length)
    (blocked : ∀ a ∈ calls, ∀ k (hk : k < tr.length),
      a.invocation < k → k < a.boundary → ¬ (tr[k]'hk).isRelevantAt a.access.port)
    (legal₁ : ∀ a ∈ calls, a.invocation < cut₁ a ∧ cut₁ a ≤ a.boundary)
    (legal₂ : ∀ a ∈ calls, a.invocation < cut₂ a ∧ cut₂ a ≤ a.boundary) :
    portProj p (contract (schedule cut₁ calls) tr) =
      portProj p (contract (schedule cut₂ calls) tr) := by
  have move (done todo : List (Call P Acc))
      (sep : (done ++ todo).Pairwise Call.Separate)
      (bound : ∀ a ∈ done ++ todo, a.boundary ≤ tr.length)
      (block : ∀ a ∈ done ++ todo, ∀ k (hk : k < tr.length),
        a.invocation < k → k < a.boundary → ¬ (tr[k]'hk).isRelevantAt a.access.port)
      (valid₁ : ∀ a ∈ done ++ todo, a.invocation < cut₁ a ∧ cut₁ a ≤ a.boundary)
      (valid₂ : ∀ a ∈ done ++ todo, a.invocation < cut₂ a ∧ cut₂ a ≤ a.boundary) :
      portProj p (contract (fun k => schedule cut₂ done k ++ schedule cut₁ todo k) tr) =
        portProj p (contract (schedule cut₂ (done ++ todo)) tr) := by
    induction todo generalizing done with
    | nil => simp [schedule]
    | cons a tail ih =>
      have ma : a ∈ done ++ a :: tail := List.mem_append_right _ (by simp)
      obtain ⟨_, tailSep, cross⟩ := List.pairwise_append.mp sep
      have sepTail := (List.pairwise_cons.mp tailSep).1
      let before := schedule cut₂ done
      let after := schedule cut₁ tail
      let rest : CutSchedule P Acc := fun k => before k ++ after k
      have excludesBefore (k : Nat) (lo : a.invocation < k) (hi : k ≤ a.boundary) :
          ∀ op ∈ before k, op.port ≠ a.access.port := by
        intro op member eq
        obtain ⟨b, hb, atCut, rfl⟩ := mem_schedule member
        have disjoint := cross b hb a (by simp) eq
        have bounds := valid₂ b (List.mem_append_left _ hb)
        omega
      have excludesAfter (k : Nat) (lo : a.invocation < k) (hi : k ≤ a.boundary) :
          ∀ op ∈ after k, op.port ≠ a.access.port := by
        intro op member eq
        obtain ⟨b, hb, atCut, rfl⟩ := mem_schedule member
        have disjoint := sepTail b hb eq.symm
        have bounds := valid₁ b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
        omega
      have blocking : ClientBlocking rest tr a.access.port a.invocation a.boundary := by
        refine ⟨block a ma, ?_⟩
        intro k lo hi op member
        rcases List.mem_append.mp member with hb | hb
        · exact excludesBefore k lo hi op hb
        · exact excludesAfter k lo hi op hb
      have at₁ := valid₁ a ma
      have at₂ := valid₂ a ma
      have moved :
          portProj p (contract (addAccessAt rest (cut₁ a) a.access) tr) =
            portProj p (contract (addAccessAt rest (cut₂ a) a.access) tr) := by
        by_cases owner : a.access.port = p
        · subst p
          rw [portProj_contract_addAccessAt_in_interval rest tr _ _ _ _ (bound a ma)
              at₁.1 at₁.2 blocking _ rfl,
            portProj_contract_addAccessAt_in_interval rest tr _ _ _ _ (bound a ma)
              at₂.1 at₂.2 blocking _ rfl]
        · rw [portProj_add_at_other owner tr (Nat.le_trans at₁.2 (bound a ma)),
            portProj_add_at_other owner tr (Nat.le_trans at₂.2 (bound a ma))]
      have rotated₁ := portProj_rotate_access p tr before after (cut₁ a) a.access
        (excludesBefore _ at₁.1 at₁.2)
      have rotated₂ := portProj_rotate_access p tr before after (cut₂ a) a.access
        (excludesBefore _ at₂.1 at₂.2)
      have next : (done ++ [a]) ++ tail = done ++ a :: tail := by
        simp [List.append_assoc]
      have advance := ih (done ++ [a]) (next ▸ sep)
        (fun b hb => bound b (next ▸ hb)) (fun b hb => block b (next ▸ hb))
        (fun b hb => valid₁ b (next ▸ hb)) (fun b hb => valid₂ b (next ▸ hb))
      have newSchedule :
          (fun k => schedule cut₂ (done ++ [a]) k ++ schedule cut₁ tail k) =
            (fun k => before k ++ addAccessAt after (cut₂ a) a.access k) := by
        funext k
        by_cases same : k = cut₂ a <;>
          simp [before, after, schedule_append, schedule, addAccessAt, same, List.append_assoc]
      rw [newSchedule, next] at advance
      exact rotated₁.trans (moved.trans (rotated₂.symm.trans advance))
  simpa [schedule] using move [] calls separate bounds blocked legal₁ legal₂

end Relocation

/-- A finite substitution whose clients can replay the immediate-access
interpretation and whose variable specifications can replay the chosen
serialization order has an execution in the original instantaneous system.
Both user and stop observations are preserved together. -/
theorem finite_substitution
    {P X U S Acc Inv Resp H : Type} [DecidableEq P] [DecidableEq X]
    {Client : P → Type} {Cell : X → Type}
    (tr : List (ImplEvent P U S Inv Resp H)) (calls : List (Call P Acc))
    (address : Acc → X) (cut : Call P Acc → Nat)
    (clientStep : (p : P) → Client p → SpecEvent P U S Acc → Client p → Prop)
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (initial : (i : P ⊕ X) → Coordinate Client Cell i)
    (separate : calls.Pairwise Call.Separate)
    (boundary : ∀ a ∈ calls, CallBoundary tr a.access.port a.invocation a.boundary)
    (blocked : ∀ a ∈ calls, ∀ k (hk : k < tr.length),
      a.invocation < k → k < a.boundary → ¬ (tr[k]'hk).isRelevantAt a.access.port)
    (placed : ∀ a ∈ calls, a.invocation < cut a ∧ cut a ≤ a.boundary)
    (ports : ∀ p, Replays (clientStep p) (initial (.inl p))
      (portProj p (contract (schedule (fun a => a.invocation + 1) calls) tr)))
    (cells : ∀ x, Replays (cellStep x) (initial (.inr x))
      (cellProj address x (contract (schedule cut calls) tr))) :
    Replays (jointStep (participates address) (coordinateStep clientStep cellStep))
      initial (contract (schedule cut calls) tr) ∧
    specExternProj (contract (schedule cut calls) tr) = implExternProj tr := by
  apply legal_contraction_of_local_replays address _ tr clientStep cellStep initial _ cells
  intro p
  rw [← portProj_relocate_all tr calls p (fun a => a.invocation + 1) cut separate
    (fun a ha => (boundary a ha).le_length) blocked
    (fun a ha => ⟨Nat.lt_succ_self _, (boundary a ha).lt⟩) placed]
  exact ports p

end DistributedAlgorithms.SharedMemory.AtomicSubstitution

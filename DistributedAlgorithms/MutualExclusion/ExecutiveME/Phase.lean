import DistributedAlgorithms.MutualExclusion.ExecutiveME.Accounting

/-!
# Distributed `ExecutiveME`: Ownership, Receiver, and Ordinary-Exchange Phase Invariant

Lynch, *Distributed Algorithms* (1996), §10.9.3, Theorem 10.43.

Establishes the structural phase invariant over `LocalStep` / `LocalSteps` starting from
`initLocalConfig n`, without assuming executive uniqueness (so downstream cardinal
no-second-wrap and progress proofs can consume this phase invariant without circularity):

* Exclusive ownership (`PC.isOwner`) and designated handoff receiver (`PC.isReceiver`);
* Ordinary control-message uniqueness (`ActiveTag`): an ordinary tag (`m ≠ .sleep`) lives
  in at most one location — the shared cell, a unique `.restore m` process, or a unique
  `.execWaitStop` process with `held = some m` — while `STOP` (`.msg .sleep`) is a
  physical-only message that may coexist with a privately held ordinary tag;
* Exact per-mode phase shapes (`Phase`, `OwnerShape`) for `idle`, `owned o` (including
  `.execOwnFree` displaying `STOP`/count until drained), and `handoff r`;
* Reachable consequences: at-most-one `inCrit`, idle-cell emptiness (no owner, no receiver,
  no ordinary carrier), uniqueness of owner/receiver/carrier, and per-mode projections.
-/

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

/-! ### Role and Ordinary-Tag Classification -/

/-- Control modes holding exclusive ownership of the shared cell / critical-section baton.
Note that `.emitRem` is not an owner: after free release or handoff publication, an
exiting process may remain in `.emitRem` while a new controller proceeds. -/
def PC.isOwner : PC → Bool
  | .execOwnFree | .emitCrit | .inCrit | .supCheck | .supDrain
  | .supWaitAckWake | .supWaitAckMain | .supWaitAckCrit
  | .supSend | .supWaitAckXfer => true
  | _ => false

/-- Control mode of the designated next-owner receiver during supervisor handoff. -/
def PC.isReceiver : PC → Bool
  | .recvState => true
  | _ => false

/-- Private ordinary control tag carried by a process (in `.restore m` or `.execWaitStop.held`). -/
def ProcState.carrierTag (p : ProcState) : Option Msg :=
  match p.pc with
  | .restore m => some m
  | .execWaitStop => p.held
  | _ => none

/-- Ordinary control tag currently displayed in the shared cell (`STOP` is excluded). -/
def CellVal.ordTag {n : Nat} : CellVal n → Option Msg
  | .msg m => if m = .sleep then none else some m
  | _ => none

/-- Physical non-idle cell values that carry no ordinary tag: arrival counts and `STOP`. -/
def CellVal.isCountOrSleep {n : Nat} : CellVal n → Prop
  | .count _ => True
  | .msg .sleep => True
  | _ => False

theorem CellVal.not_isCountOrSleep_msg {n : Nat} {m : Msg} (hm : m ≠ .sleep) :
    ¬ (CellVal.msg m : CellVal n).isCountOrSleep := by
  cases m
  all_goals first | exact absurd rfl hm | exact id

/-- No process is in an owner control mode. -/
def NoOwner {n : Nat} (s : LocalConfig n) : Prop :=
  ∀ j : Fin n, (s.proc j).pc.isOwner = false

/-- Process `o` is the unique owner in configuration `s`. -/
def UniqueOwner {n : Nat} (s : LocalConfig n) (o : Fin n) : Prop :=
  (s.proc o).pc.isOwner = true ∧ ∀ j : Fin n, j ≠ o → (s.proc j).pc.isOwner = false

/-- No process is in the receiver control mode (`.recvState`). -/
def NoReceiver {n : Nat} (s : LocalConfig n) : Prop :=
  ∀ j : Fin n, (s.proc j).pc.isReceiver = false

/-- Process `r` is the unique receiver (`.recvState`) in configuration `s`. -/
def UniqueReceiver {n : Nat} (s : LocalConfig n) (r : Fin n) : Prop :=
  (s.proc r).pc = .recvState ∧ ∀ j : Fin n, j ≠ r → (s.proc j).pc.isReceiver = false

/-- Active (non-idle) ordinary-tag state of a configuration:
* `none`: cell holds a count or `STOP`, and no process carries an ordinary tag;
* `some m`: `m ≠ .sleep`, and either the cell displays `.msg m` with no carrier process,
  or the cell holds a count or `STOP` with a unique carrier process holding `m`. -/
def ActiveTag {n : Nat} (s : LocalConfig n) : Option Msg → Prop
  | none =>
      s.cell.isCountOrSleep ∧ ∀ j : Fin n, (s.proc j).carrierTag = none
  | some m =>
      m ≠ .sleep ∧
      ((s.cell = .msg m ∧ ∀ j : Fin n, (s.proc j).carrierTag = none) ∨
       (s.cell.isCountOrSleep ∧
         ∃ k : Fin n, (s.proc k).carrierTag = some m ∧
           ∀ j : Fin n, j ≠ k → (s.proc j).carrierTag = none))

/-- Exact ordinary-tag and receiver shape required for the unique owner `o`,
indexed by `o`'s current control mode. -/
def OwnerShape {n : Nat} (s : LocalConfig n) (o : Fin n) : Prop :=
  match (s.proc o).pc with
  | .execOwnFree | .emitCrit | .inCrit | .supCheck | .supDrain =>
      ActiveTag s none ∧ NoReceiver s
  | .supWaitAckMain =>
      (ActiveTag s (some .enterMain) ∨ ActiveTag s (some .ackMain)) ∧ NoReceiver s
  | .supWaitAckWake =>
      (ActiveTag s (some .wake) ∨ ActiveTag s (some .ackWake)) ∧ NoReceiver s
  | .supWaitAckCrit =>
      (ActiveTag s (some .enterCrit) ∧ NoReceiver s) ∨
      (ActiveTag s (some .ackCrit) ∧ ∃ r : Fin n, UniqueReceiver s r)
  | .supSend =>
      ActiveTag s none ∧ ∃ r : Fin n, UniqueReceiver s r
  | .supWaitAckXfer =>
      (ActiveTag s (some .incMain) ∨ ActiveTag s (some .incBuf) ∨
        ActiveTag s (some .ackXfer)) ∧
      ∃ r : Fin n, UniqueReceiver s r
  | _ => False

/-- Complete global ownership, receiver, and ordinary-exchange phase invariant. -/
inductive Phase {n : Nat} (s : LocalConfig n) : Prop where
  | idle
      (hcell : s.cell = .idle)
      (hown : NoOwner s)
      (hrecv : NoReceiver s)
      (hcar : ∀ j : Fin n, (s.proc j).carrierTag = none)
  | owned (o : Fin n)
      (hown : UniqueOwner s o)
      (hshape : OwnerShape s o)
  | handoff (r : Fin n)
      (hown : NoOwner s)
      (hrecv : UniqueReceiver s r)
      (htag : ActiveTag s (some .handoffDone))

/-! ### `ActiveTag` Algebraic Lemmas -/

theorem ActiveTag.ne_idle {n : Nat} {s : LocalConfig n} {t : Option Msg}
    (ht : ActiveTag s t) : s.cell ≠ .idle := by
  intro hidle
  cases t with
  | none =>
      have h := ht.1
      rw [hidle] at h
      exact h
  | some m =>
      rcases ht.2 with ⟨hmsg, _⟩ | ⟨hcs, _⟩
      · rw [hidle] at hmsg; cases hmsg
      · rw [hidle] at hcs; exact hcs

theorem ActiveTag.cell_msg_eq {n : Nat} {s : LocalConfig n} {t : Option Msg} {m : Msg}
    (ht : ActiveTag s t) (hcell : s.cell = .msg m) (hm : m ≠ .sleep) :
    t = some m ∧ ∀ j : Fin n, (s.proc j).carrierTag = none := by
  cases t with
  | none =>
      have h := ht.1
      rw [hcell] at h
      exact False.elim (CellVal.not_isCountOrSleep_msg hm h)
  | some m' =>
      rcases ht.2 with ⟨hmsg, hnone⟩ | ⟨hcs, _⟩
      · rw [hcell] at hmsg
        injection hmsg with hmeq
        exact ⟨congrArg some hmeq.symm, hnone⟩
      · rw [hcell] at hcs
        exact False.elim (CellVal.not_isCountOrSleep_msg hm hcs)

theorem ActiveTag.carrier_eq {n : Nat} {s : LocalConfig n} {t : Option Msg}
    {k : Fin n} {m : Msg}
    (ht : ActiveTag s t) (hcar : (s.proc k).carrierTag = some m) :
    t = some m ∧ s.cell.isCountOrSleep ∧
      ∀ j : Fin n, j ≠ k → (s.proc j).carrierTag = none := by
  cases t with
  | none =>
      have h := ht.2 k
      rw [hcar] at h
      cases h
  | some m' =>
      rcases ht.2 with ⟨_, hnone⟩ | ⟨hcs, k', hk', hother⟩
      · have h := hnone k
        rw [hcar] at h
        cases h
      · have hkeq : k = k' := by
          by_contra hne
          have h := hother k hne
          rw [hcar] at h
          cases h
        subst hkeq
        rw [hcar] at hk'
        injection hk' with hmeq
        exact ⟨congrArg some hmeq.symm, hcs, hother⟩

theorem ActiveTag.unique {n : Nat} {s : LocalConfig n} {t₁ t₂ : Option Msg}
    (h1 : ActiveTag s t₁) (h2 : ActiveTag s t₂) : t₁ = t₂ := by
  cases t₁ with
  | none =>
      cases t₂ with
      | none => rfl
      | some m₂ =>
          rcases h2.2 with ⟨hmsg, _⟩ | ⟨_, k, hk, _⟩
          · have hcs := h1.1
            rw [hmsg] at hcs
            exact False.elim (CellVal.not_isCountOrSleep_msg h2.1 hcs)
          · have h := h1.2 k
            rw [hk] at h
            cases h
  | some m₁ =>
      rcases h1.2 with ⟨hmsg, _⟩ | ⟨_, k, hk, _⟩
      · exact (ActiveTag.cell_msg_eq h2 hmsg h1.1).1.symm
      · exact (ActiveTag.carrier_eq h2 hk).1.symm

private theorem activeTag_update_passive {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n} {t : Option Msg}
    (ht : ActiveTag s t)
    (hcs_old : s.cell.isCountOrSleep)
    (hcs_new : v.isCountOrSleep)
    (hcar_old : (s.proc i).carrierTag = none)
    (hcar_new : q.carrierTag = none) :
    ActiveTag ⟨updateProc s.proc i q, v⟩ t := by
  cases t with
  | none =>
      refine ⟨hcs_new, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simpa [updateProc] using hcar_new
      · simpa [updateProc, hji] using ht.2 j
  | some m =>
      refine ⟨ht.1, Or.inr ?_⟩
      rcases ht.2 with ⟨hmsg, _⟩ | ⟨_, k, hk, hother⟩
      · rw [hmsg] at hcs_old
        exact False.elim (CellVal.not_isCountOrSleep_msg ht.1 hcs_old)
      · have hki : k ≠ i := by
          intro hEq
          subst hEq
          rw [hcar_old] at hk
          cases hk
        refine ⟨hcs_new, k, ?_, fun j hjk => ?_⟩
        · simpa [updateProc, hki] using hk
        · by_cases hji : j = i
          · subst hji; simpa [updateProc] using hcar_new
          · simpa [updateProc, hji] using hother j hjk

private theorem activeTag_update_cell_same {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {t : Option Msg}
    (ht : ActiveTag s t)
    (hcar_old : (s.proc i).carrierTag = none)
    (hcar_new : q.carrierTag = none) :
    ActiveTag ⟨updateProc s.proc i q, s.cell⟩ t := by
  cases t with
  | none =>
      exact activeTag_update_passive ht ht.1 ht.1 hcar_old hcar_new
  | some m =>
      rcases ht.2 with ⟨hmsg, hnone⟩ | ⟨hcs, _, _, _⟩
      · refine ⟨ht.1, Or.inl ⟨hmsg, fun j => ?_⟩⟩
        by_cases hji : j = i
        · subst hji; simpa [updateProc] using hcar_new
        · simpa [updateProc, hji] using hnone j
      · exact activeTag_update_passive ht hcs hcs hcar_old hcar_new

private theorem activeTag_capture {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n} {t : Option Msg} {m : Msg}
    (ht : ActiveTag s t)
    (hcell : s.cell = .msg m) (hm : m ≠ .sleep)
    (hq : q.carrierTag = some m) (hv : v.isCountOrSleep) :
    ActiveTag ⟨updateProc s.proc i q, v⟩ t := by
  rcases ActiveTag.cell_msg_eq ht hcell hm with ⟨rfl, hnone⟩
  refine ⟨hm, Or.inr ⟨hv, i, ?_, fun j hji => ?_⟩⟩
  · simpa [updateProc] using hq
  · simpa [updateProc, hji] using hnone j

private theorem activeTag_keep_carrier {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n} {t : Option Msg} {m : Msg}
    (ht : ActiveTag s t)
    (hcar : (s.proc i).carrierTag = some m)
    (hq : q.carrierTag = some m) (hv : v.isCountOrSleep) :
    ActiveTag ⟨updateProc s.proc i q, v⟩ t := by
  rcases ActiveTag.carrier_eq ht hcar with ⟨rfl, _, hother⟩
  refine ⟨ht.1, Or.inr ⟨hv, i, ?_, fun j hji => ?_⟩⟩
  · simpa [updateProc] using hq
  · simpa [updateProc, hji] using hother j hji

private theorem activeTag_release {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {t : Option Msg} {m : Msg}
    (ht : ActiveTag s t)
    (hcar : (s.proc i).carrierTag = some m)
    (hq : q.carrierTag = none) :
    ActiveTag ⟨updateProc s.proc i q, .msg m⟩ t := by
  rcases ActiveTag.carrier_eq ht hcar with ⟨rfl, _, hother⟩
  refine ⟨ht.1, Or.inl ⟨rfl, fun j => ?_⟩⟩
  by_cases hji : j = i
  · subst hji; simpa [updateProc] using hq
  · simpa [updateProc, hji] using hother j hji

private theorem activeTag_publish {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {m : Msg}
    (ht : ActiveTag s none) (hm : m ≠ .sleep) (hq : q.carrierTag = none) :
    ActiveTag ⟨updateProc s.proc i q, .msg m⟩ (some m) := by
  refine ⟨hm, Or.inl ⟨rfl, fun j => ?_⟩⟩
  by_cases hji : j = i
  · subst hji; simpa [updateProc] using hq
  · simpa [updateProc, hji] using ht.2 j

private theorem activeTag_replace {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {m m' : Msg}
    (ht : ActiveTag s (some m)) (hcell : s.cell = .msg m)
    (hm' : m' ≠ .sleep) (hq : q.carrierTag = none) :
    ActiveTag ⟨updateProc s.proc i q, .msg m'⟩ (some m') := by
  rcases ActiveTag.cell_msg_eq ht hcell ht.1 with ⟨_, hnone⟩
  refine ⟨hm', Or.inl ⟨rfl, fun j => ?_⟩⟩
  by_cases hji : j = i
  · subst hji; simpa [updateProc] using hq
  · simpa [updateProc, hji] using hnone j

private theorem activeTag_consume {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n} {m : Msg}
    (ht : ActiveTag s (some m)) (hcell : s.cell = .msg m)
    (hv : v.isCountOrSleep) (hq : q.carrierTag = none) :
    ActiveTag ⟨updateProc s.proc i q, v⟩ none := by
  rcases ActiveTag.cell_msg_eq ht hcell ht.1 with ⟨_, hnone⟩
  refine ⟨hv, fun j => ?_⟩
  by_cases hji : j = i
  · subst hji; simpa [updateProc] using hq
  · simpa [updateProc, hji] using hnone j

/-! ### `OwnerShape` and Role-Update Helpers -/

theorem OwnerShape.cell_ne_idle {n : Nat} {s : LocalConfig n} {o : Fin n}
    (h : OwnerShape s o) : s.cell ≠ .idle := by
  dsimp only [OwnerShape] at h
  cases hopc : (s.proc o).pc <;> rw [hopc] at h
  all_goals first
    | exact False.elim h
    | exact ActiveTag.ne_idle h.1
    | exact h.1.elim ActiveTag.ne_idle ActiveTag.ne_idle
    | exact h.elim (fun h1 => ActiveTag.ne_idle h1.1) (fun h2 => ActiveTag.ne_idle h2.1)
    | exact h.1.elim ActiveTag.ne_idle (fun h2 => h2.elim ActiveTag.ne_idle ActiveTag.ne_idle)

private theorem ownerShape_preserve {n : Nat} {s s' : LocalConfig n} {o : Fin n}
    (hshape : OwnerShape s o)
    (hopc : (s'.proc o).pc = (s.proc o).pc)
    (htag : ∀ t, ActiveTag s t → ActiveTag s' t)
    (hnoRecv : NoReceiver s → NoReceiver s')
    (huniqRecv : ∀ r, UniqueReceiver s r → UniqueReceiver s' r) :
    OwnerShape s' o := by
  dsimp only [OwnerShape] at hshape ⊢
  rw [hopc]
  cases hpc : (s.proc o).pc <;> rw [hpc] at hshape <;> dsimp only at hshape ⊢
  all_goals first
    | exact False.elim hshape
    | exact ⟨htag _ hshape.1, hnoRecv hshape.2⟩
    | exact ⟨hshape.1.elim (fun h => Or.inl (htag _ h)) (fun h => Or.inr (htag _ h)),
             hnoRecv hshape.2⟩
    | exact hshape.elim
        (fun h => Or.inl ⟨htag _ h.1, hnoRecv h.2⟩)
        (fun ⟨h1, r, hr⟩ => Or.inr ⟨htag _ h1, r, huniqRecv r hr⟩)
    | exact ⟨htag _ hshape.1, let ⟨r, hr⟩ := hshape.2; ⟨r, huniqRecv r hr⟩⟩
    | exact ⟨hshape.1.elim (fun h => Or.inl (htag _ h))
               (fun h => Or.inr (h.elim (fun h1 => Or.inl (htag _ h1))
                 (fun h2 => Or.inr (htag _ h2)))),
             let ⟨r, hr⟩ := hshape.2; ⟨r, huniqRecv r hr⟩⟩

private theorem uniqueOwner_update_self {n : Nat} {s : LocalConfig n} {o : Fin n}
    {q : ProcState} {v : CellVal n}
    (hown : UniqueOwner s o) (hq : q.pc.isOwner = true) :
    UniqueOwner ⟨updateProc s.proc o q, v⟩ o := by
  refine ⟨by simpa [updateProc] using hq, fun j hjo => ?_⟩
  simpa [updateProc, hjo] using hown.2 j hjo

private theorem uniqueOwner_update_other {n : Nat} {s : LocalConfig n} {i o : Fin n}
    {q : ProcState} {v : CellVal n}
    (hown : UniqueOwner s o) (hoi : o ≠ i) (hq : q.pc.isOwner = false) :
    UniqueOwner ⟨updateProc s.proc i q, v⟩ o := by
  refine ⟨by simpa [updateProc, hoi] using hown.1, fun j hjo => ?_⟩
  by_cases hji : j = i
  · subst hji; simpa [updateProc] using hq
  · simpa [updateProc, hji] using hown.2 j hjo

private theorem noOwner_of_uniqueOwner {n : Nat} {s : LocalConfig n} {o : Fin n}
    {q : ProcState} {v : CellVal n}
    (hown : UniqueOwner s o) (hq : q.pc.isOwner = false) :
    NoOwner ⟨updateProc s.proc o q, v⟩ := by
  intro j
  by_cases hjo : j = o
  · subst hjo; simpa [updateProc] using hq
  · simpa [updateProc, hjo] using hown.2 j hjo

private theorem noReceiver_update_nonrecv {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n}
    (hno : NoReceiver s) (hq : q.pc.isReceiver = false) :
    NoReceiver ⟨updateProc s.proc i q, v⟩ := by
  intro j
  by_cases hji : j = i
  · subst hji; simpa [updateProc] using hq
  · simpa [updateProc, hji] using hno j

private theorem uniqueReceiver_update_other {n : Nat} {s : LocalConfig n} {i r : Fin n}
    {q : ProcState} {v : CellVal n}
    (hrecv : UniqueReceiver s r) (hri : r ≠ i) (hq : q.pc.isReceiver = false) :
    UniqueReceiver ⟨updateProc s.proc i q, v⟩ r := by
  refine ⟨by simpa [updateProc, hri] using hrecv.1, fun j hjr => ?_⟩
  by_cases hji : j = i
  · subst hji; simpa [updateProc] using hq
  · simpa [updateProc, hji] using hrecv.2 j hjr

/-! ### Phase Inversion Lemmas -/

theorem Phase.of_owner {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc.isOwner = true) :
    UniqueOwner s o ∧ OwnerShape s o := by
  cases hp with
  | idle _ hnoOwn _ _ =>
      have h := hnoOwn o; rw [ho] at h; cases h
  | handoff _ hnoOwn _ _ =>
      have h := hnoOwn o; rw [ho] at h; cases h
  | owned o' hown hshape =>
      have hoo' : o = o' := by
        by_contra hne
        have h := hown.2 o hne
        rw [ho] at h
        cases h
      subst hoo'
      exact ⟨hown, hshape⟩

theorem Phase.of_cell_idle {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hcell : s.cell = .idle) :
    NoOwner s ∧ NoReceiver s ∧ ∀ j : Fin n, (s.proc j).carrierTag = none := by
  cases hp with
  | idle _ hown hrecv hcar => exact ⟨hown, hrecv, hcar⟩
  | owned _ _ hshape => exact absurd hcell hshape.cell_ne_idle
  | handoff _ _ _ htag => exact absurd hcell htag.ne_idle

theorem Phase.of_cell_wake {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hcell : s.cell = .msg .wake) :
    ∃ o : Fin n, UniqueOwner s o ∧ (s.proc o).pc = .supWaitAckWake ∧
      ActiveTag s (some .wake) ∧ NoReceiver s := by
  have hne : ∀ {t : Option Msg}, ActiveTag s t → t = some .wake :=
    fun ht => (ActiveTag.cell_msg_eq ht hcell (by intro h; cases h)).1
  cases hp with
  | idle h _ _ _ => rw [hcell] at h; cases h
  | handoff _ _ _ ht => have h := hne ht; cases h
  | owned o hown hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | (have h := hne hshape.1; cases h)
        | exact hshape.1.elim (fun ht => ⟨o, hown, hopc, ht, hshape.2⟩)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.elim (fun h1 => by have h := hne h1.1; cases h)
            (fun h2 => by have h := hne h2.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun h2 => h2.elim (fun ht => by have h := hne ht; cases h)
              (fun ht => by have h := hne ht; cases h))

theorem Phase.of_cell_enterMain {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hcell : s.cell = .msg .enterMain) :
    ∃ o : Fin n, UniqueOwner s o ∧ (s.proc o).pc = .supWaitAckMain ∧
      ActiveTag s (some .enterMain) ∧ NoReceiver s := by
  have hne : ∀ {t : Option Msg}, ActiveTag s t → t = some .enterMain :=
    fun ht => (ActiveTag.cell_msg_eq ht hcell (by intro h; cases h)).1
  cases hp with
  | idle h _ _ _ => rw [hcell] at h; cases h
  | handoff _ _ _ ht => have h := hne ht; cases h
  | owned o hown hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | (have h := hne hshape.1; cases h)
        | exact hshape.1.elim (fun ht => ⟨o, hown, hopc, ht, hshape.2⟩)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.elim (fun h1 => by have h := hne h1.1; cases h)
            (fun h2 => by have h := hne h2.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun h2 => h2.elim (fun ht => by have h := hne ht; cases h)
              (fun ht => by have h := hne ht; cases h))

theorem Phase.of_cell_enterCrit {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hcell : s.cell = .msg .enterCrit) :
    ∃ o : Fin n, UniqueOwner s o ∧ (s.proc o).pc = .supWaitAckCrit ∧
      ActiveTag s (some .enterCrit) ∧ NoReceiver s := by
  have hne : ∀ {t : Option Msg}, ActiveTag s t → t = some .enterCrit :=
    fun ht => (ActiveTag.cell_msg_eq ht hcell (by intro h; cases h)).1
  cases hp with
  | idle h _ _ _ => rw [hcell] at h; cases h
  | handoff _ _ _ ht => have h := hne ht; cases h
  | owned o hown hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | (have h := hne hshape.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.elim (fun h1 => ⟨o, hown, hopc, h1.1, h1.2⟩)
            (fun h2 => by have h := hne h2.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun h2 => h2.elim (fun ht => by have h := hne ht; cases h)
              (fun ht => by have h := hne ht; cases h))

theorem Phase.of_cell_incMain {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hcell : s.cell = .msg .incMain) :
    ∃ o : Fin n, UniqueOwner s o ∧ (s.proc o).pc = .supWaitAckXfer ∧
      ActiveTag s (some .incMain) ∧ ∃ r : Fin n, UniqueReceiver s r := by
  have hne : ∀ {t : Option Msg}, ActiveTag s t → t = some .incMain :=
    fun ht => (ActiveTag.cell_msg_eq ht hcell (by intro h; cases h)).1
  cases hp with
  | idle h _ _ _ => rw [hcell] at h; cases h
  | handoff _ _ _ ht => have h := hne ht; cases h
  | owned o hown hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | (have h := hne hshape.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.elim (fun h1 => by have h := hne h1.1; cases h)
            (fun h2 => by have h := hne h2.1; cases h)
        | exact hshape.1.elim (fun ht => ⟨o, hown, hopc, ht, hshape.2⟩)
            (fun h2 => h2.elim (fun ht => by have h := hne ht; cases h)
              (fun ht => by have h := hne ht; cases h))

theorem Phase.of_cell_incBuf {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hcell : s.cell = .msg .incBuf) :
    ∃ o : Fin n, UniqueOwner s o ∧ (s.proc o).pc = .supWaitAckXfer ∧
      ActiveTag s (some .incBuf) ∧ ∃ r : Fin n, UniqueReceiver s r := by
  have hne : ∀ {t : Option Msg}, ActiveTag s t → t = some .incBuf :=
    fun ht => (ActiveTag.cell_msg_eq ht hcell (by intro h; cases h)).1
  cases hp with
  | idle h _ _ _ => rw [hcell] at h; cases h
  | handoff _ _ _ ht => have h := hne ht; cases h
  | owned o hown hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | (have h := hne hshape.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.elim (fun h1 => by have h := hne h1.1; cases h)
            (fun h2 => by have h := hne h2.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun h2 => h2.elim (fun ht => ⟨o, hown, hopc, ht, hshape.2⟩)
              (fun ht => by have h := hne ht; cases h))

theorem Phase.of_cell_handoffDone {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hcell : s.cell = .msg .handoffDone) :
    ∃ r : Fin n, NoOwner s ∧ UniqueReceiver s r ∧ ActiveTag s (some .handoffDone) := by
  have hne : ∀ {t : Option Msg}, ActiveTag s t → t = some .handoffDone :=
    fun ht => (ActiveTag.cell_msg_eq ht hcell (by intro h; cases h)).1
  cases hp with
  | idle h _ _ _ => rw [hcell] at h; cases h
  | handoff r hnoOwn hrecv ht => exact ⟨r, hnoOwn, hrecv, ht⟩
  | owned o _ hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | (have h := hne hshape.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun ht => by have h := hne ht; cases h)
        | exact hshape.elim (fun h1 => by have h := hne h1.1; cases h)
            (fun h2 => by have h := hne h2.1; cases h)
        | exact hshape.1.elim (fun ht => by have h := hne ht; cases h)
            (fun h2 => h2.elim (fun ht => by have h := hne ht; cases h)
              (fun ht => by have h := hne ht; cases h))

/-! ### Generic Step-Preservation Combinators -/

private theorem phase_noop {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n}
    (hp : Phase s) (hq : q = s.proc i) (hv : v = s.cell) :
    Phase ⟨updateProc s.proc i q, v⟩ := by
  rcases s with ⟨proc, cell⟩
  dsimp only at hq hv ⊢
  have hproc : updateProc proc i q = proc := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [updateProc, hq]
    · simp [updateProc, hji]
  rw [hproc, hv]
  exact hp

private theorem phase_preserve_background {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n}
    (hp : Phase s)
    (hne : s.cell ≠ .idle)
    (hnoOwn1 : (s.proc i).pc.isOwner = false)
    (hnoOwn2 : q.pc.isOwner = false)
    (hnoRecv1 : (s.proc i).pc.isReceiver = false)
    (hnoRecv2 : q.pc.isReceiver = false)
    (htag : ∀ t, ActiveTag s t → ActiveTag ⟨updateProc s.proc i q, v⟩ t) :
    Phase ⟨updateProc s.proc i q, v⟩ := by
  have hnoRecv : NoReceiver s → NoReceiver ⟨updateProc s.proc i q, v⟩ :=
    fun h => noReceiver_update_nonrecv h hnoRecv2
  have huniqRecv : ∀ r, UniqueReceiver s r → UniqueReceiver ⟨updateProc s.proc i q, v⟩ r := by
    intro r hr
    have hri : r ≠ i := by
      intro hEq; subst hEq
      have h1 := hr.1
      rw [h1] at hnoRecv1
      cases hnoRecv1
    exact uniqueReceiver_update_other hr hri hnoRecv2
  cases hp with
  | idle hcell _ _ _ => exact absurd hcell hne
  | owned o hown hshape =>
      have hoi : o ≠ i := by
        intro hEq; subst hEq
        have h1 := hown.1
        rw [hnoOwn1] at h1
        cases h1
      exact Phase.owned o (uniqueOwner_update_other hown hoi hnoOwn2)
        (ownerShape_preserve hshape (by simp [updateProc, hoi]) htag hnoRecv huniqRecv)
  | handoff r hnoOwn hrecv htag0 =>
      refine Phase.handoff r (fun j => ?_) (huniqRecv r hrecv) (htag _ htag0)
      by_cases hji : j = i
      · subst hji; simpa [updateProc] using hnoOwn2
      · simpa [updateProc, hji] using hnoOwn j

private theorem phase_preserve_nonrole_same_cell {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState}
    (hp : Phase s)
    (hnoOwn1 : (s.proc i).pc.isOwner = false)
    (hnoOwn2 : q.pc.isOwner = false)
    (hnoRecv1 : (s.proc i).pc.isReceiver = false)
    (hnoRecv2 : q.pc.isReceiver = false)
    (hcar1 : (s.proc i).carrierTag = none)
    (hcar2 : q.carrierTag = none) :
    Phase ⟨updateProc s.proc i q, s.cell⟩ := by
  by_cases hidle : s.cell = .idle
  · cases hp with
    | idle hcell hnoOwn hnoRecv hcar =>
        refine Phase.idle hcell (fun j => ?_) (noReceiver_update_nonrecv hnoRecv hnoRecv2)
          (fun j => ?_)
        · by_cases hji : j = i
          · subst hji; simpa [updateProc] using hnoOwn2
          · simpa [updateProc, hji] using hnoOwn j
        · by_cases hji : j = i
          · subst hji; simpa [updateProc] using hcar2
          · simpa [updateProc, hji] using hcar j
    | owned _ _ hshape => exact absurd hidle hshape.cell_ne_idle
    | handoff _ _ _ htag => exact absurd hidle htag.ne_idle
  · exact phase_preserve_background hp hidle hnoOwn1 hnoOwn2 hnoRecv1 hnoRecv2
      (fun _ ht => activeTag_update_cell_same ht hcar1 hcar2)

private theorem phase_preserve_recv_drain {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n}
    (hp : Phase s)
    (hcs_old : s.cell.isCountOrSleep)
    (hcs_new : v.isCountOrSleep)
    (hpc_old : (s.proc i).pc = .recvState)
    (hpc_new : q.pc = .recvState) :
    Phase ⟨updateProc s.proc i q, v⟩ := by
  have hcar_old : (s.proc i).carrierTag = none := by
    simp [ProcState.carrierTag, hpc_old]
  have hcar_new : q.carrierTag = none := by
    simp [ProcState.carrierTag, hpc_new]
  have htag : ∀ t, ActiveTag s t → ActiveTag ⟨updateProc s.proc i q, v⟩ t :=
    fun _ ht => activeTag_update_passive ht hcs_old hcs_new hcar_old hcar_new
  have hnoRecv : NoReceiver s → NoReceiver ⟨updateProc s.proc i q, v⟩ := by
    intro h
    have h1 := h i
    rw [hpc_old] at h1
    cases h1
  have huniqRecv : ∀ r, UniqueReceiver s r → UniqueReceiver ⟨updateProc s.proc i q, v⟩ r := by
    intro r hr
    have hir : i = r := by
      by_contra hne
      have h1 := hr.2 i hne
      rw [hpc_old] at h1
      cases h1
    subst hir
    refine ⟨by simpa [updateProc] using hpc_new, fun j hji => ?_⟩
    simpa [updateProc, hji] using hr.2 j hji
  cases hp with
  | idle hcell _ _ _ =>
      rw [hcell] at hcs_old; exact False.elim hcs_old
  | owned o hown hshape =>
      have hoi : o ≠ i := by
        intro hEq; subst hEq
        have h1 := hown.1
        rw [hpc_old] at h1
        cases h1
      exact Phase.owned o
        (uniqueOwner_update_other hown hoi (by simp [hpc_new, PC.isOwner]))
        (ownerShape_preserve hshape (by simp [updateProc, hoi]) htag hnoRecv huniqRecv)
  | handoff r hnoOwn hrecv htag0 =>
      refine Phase.handoff r (fun j => ?_) (huniqRecv r hrecv) (htag _ htag0)
      by_cases hji : j = i
      · subst hji; simp [updateProc, hpc_new, PC.isOwner]
      · simpa [updateProc, hji] using hnoOwn j

private theorem phase_preserve_owner_drain {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n}
    (hp : Phase s)
    (hcs_old : s.cell.isCountOrSleep)
    (hcs_new : v.isCountOrSleep)
    (hown_i : (s.proc i).pc.isOwner = true)
    (hpc_eq : q.pc = (s.proc i).pc) :
    Phase ⟨updateProc s.proc i q, v⟩ := by
  have hcar_of_owner : ∀ p : ProcState, p.pc.isOwner = true → p.carrierTag = none := by
    intro p hp_own
    rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
    cases pc <;> simp [PC.isOwner, ProcState.carrierTag] at hp_own ⊢
  have hrecv_of_owner : ∀ p : ProcState, p.pc.isOwner = true → p.pc.isReceiver = false := by
    intro p hp_own
    rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
    cases pc <;> simp [PC.isOwner, PC.isReceiver] at hp_own ⊢
  have hown_q : q.pc.isOwner = true := by rw [hpc_eq]; exact hown_i
  have htag : ∀ t, ActiveTag s t → ActiveTag ⟨updateProc s.proc i q, v⟩ t :=
    fun _ ht => activeTag_update_passive ht hcs_old hcs_new
      (hcar_of_owner _ hown_i) (hcar_of_owner _ hown_q)
  have hnoRecv : NoReceiver s → NoReceiver ⟨updateProc s.proc i q, v⟩ :=
    fun h => noReceiver_update_nonrecv h (hrecv_of_owner _ hown_q)
  have huniqRecv : ∀ r, UniqueReceiver s r → UniqueReceiver ⟨updateProc s.proc i q, v⟩ r := by
    intro r hr
    have hri : r ≠ i := by
      intro hEq; subst hEq
      have h1 := hrecv_of_owner _ hown_i
      rw [hr.1] at h1
      cases h1
    exact uniqueReceiver_update_other hr hri (hrecv_of_owner _ hown_q)
  have ⟨hown, hshape⟩ := hp.of_owner hown_i
  exact Phase.owned i (uniqueOwner_update_self hown hown_q)
    (ownerShape_preserve hshape (by simpa [updateProc] using hpc_eq) htag hnoRecv huniqRecv)

private theorem phase_mint_from_idle {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n}
    (hp : Phase s) (hcell : s.cell = .idle)
    (hqpc : q.pc = .execOwnFree ∨ q.pc = .emitCrit)
    (hv : v.isCountOrSleep) :
    Phase ⟨updateProc s.proc i q, v⟩ := by
  have ⟨hnoOwn, hnoRecv, hcar⟩ := hp.of_cell_idle hcell
  have hqOwn : q.pc.isOwner = true := by
    rcases hqpc with h | h <;> simp [h, PC.isOwner]
  have hqRecv : q.pc.isReceiver = false := by
    rcases hqpc with h | h <;> simp [h, PC.isReceiver]
  have hqCar : q.carrierTag = none := by
    rcases hqpc with h | h <;> simp [ProcState.carrierTag, h]
  have huniqOwn : UniqueOwner ⟨updateProc s.proc i q, v⟩ i := by
    refine ⟨by simpa [updateProc] using hqOwn, fun j hji => ?_⟩
    simpa [updateProc, hji] using hnoOwn j
  have htag : ActiveTag ⟨updateProc s.proc i q, v⟩ none := by
    refine ⟨hv, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simpa [updateProc] using hqCar
    · simpa [updateProc, hji] using hcar j
  refine Phase.owned i huniqOwn ?_
  dsimp only [OwnerShape]
  simp only [updateProc, ite_true]
  rcases hqpc with h | h <;> rw [h] <;>
    exact ⟨htag, noReceiver_update_nonrecv hnoRecv hqRecv⟩

/-! ### Single-Step Phase Preservation -/

theorem phase_initLocalConfig (n : Nat) : Phase (initLocalConfig n) :=
  Phase.idle rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem phase_portStep {n : Nat} {s : LocalConfig n} {i : Fin n}
    {d : Direction} {a : match d with | .input => Request | .output => Reply}
    {q : ProcState}
    (hp : Phase s) (hport : portStep (d := d) a (s.proc i) q) :
    Phase ⟨updateProc s.proc i q, s.cell⟩ := by
  cases d with
  | input =>
      cases a with
      | tryEntry =>
          dsimp only [portStep] at hport
          by_cases hrem : (s.proc i).pc = .rem
          · rw [ite_eq_left hrem] at hport; subst hport
            exact phase_preserve_nonrole_same_cell hp
              (by simp [hrem, PC.isOwner]) rfl
              (by simp [hrem, PC.isReceiver]) rfl
              (by simp [ProcState.carrierTag, hrem]) rfl
          · rw [ite_eq_right hrem] at hport
            exact phase_noop hp hport rfl
      | release =>
          dsimp only [portStep] at hport
          by_cases hic : (s.proc i).pc = .inCrit
          · rw [ite_eq_left hic] at hport; subst hport
            have ⟨hown, hshape⟩ := hp.of_owner (o := i) (by simp [hic, PC.isOwner])
            dsimp only [OwnerShape] at hshape
            rw [hic] at hshape
            dsimp only at hshape
            refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_true]
            exact ⟨activeTag_update_cell_same hshape.1
                     (by simp [ProcState.carrierTag, hic]) rfl,
                   noReceiver_update_nonrecv hshape.2 rfl⟩
          · rw [ite_eq_right hic] at hport
            exact phase_noop hp hport rfl
  | output =>
      cases a with
      | grant =>
          rcases hport with ⟨hec, rfl⟩
          have ⟨hown, hshape⟩ := hp.of_owner (o := i) (by simp [hec, PC.isOwner])
          dsimp only [OwnerShape] at hshape
          rw [hec] at hshape
          dsimp only at hshape
          refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
          dsimp only [OwnerShape]
          simp only [updateProc, ite_true]
          exact ⟨activeTag_update_cell_same hshape.1
                   (by simp [ProcState.carrierTag, hec]) rfl,
                 noReceiver_update_nonrecv hshape.2 rfl⟩
      | done =>
          rcases hport with ⟨her, rfl⟩
          exact phase_preserve_nonrole_same_cell hp
            (by simp [her, PC.isOwner]) rfl
            (by simp [her, PC.isReceiver]) rfl
            (by simp [ProcState.carrierTag, her]) rfl

theorem phase_rmwStep {n : Nat} {s : LocalConfig n} {i : Fin n}
    {q : ProcState} {v : CellVal n}
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hp : Phase s) (h : accessOutcome .step (s.proc i) s.cell q v) :
    Phase ⟨updateProc s.proc i q, v⟩ := by
  rcases h with ⟨hready, hstep⟩
  rcases hst : s.proc i with ⟨pc, buf, main, debt, sleepers, held⟩
  have hshape_i : ProcShape ⟨pc, buf, main, debt, sleepers, held⟩ := by
    rw [← hst]; exact hshape i
  rw [hst] at hready hstep
  cases pc with
  | rem => simp [PC.rmwReady] at hready
  | emitCrit => simp [PC.rmwReady] at hready
  | inCrit => simp [PC.rmwReady] at hready
  | emitRem => simp [PC.rmwReady] at hready
  | enter =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_mint_from_idle hp hcell (Or.inr rfl) trivial
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hlt : c.val + 1 < half n + 1
          · rw [dif_pos hlt] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
              (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
              (fun _ ht => activeTag_update_passive ht (by rw [hcell]; trivial) trivial
                (by simp [hst, ProcState.carrierTag]) rfl)
          · rw [dif_neg hlt] at hstep
            by_cases hwrap : sleepers = 0 ∧ 0 < half n
            · rw [ite_eq_left hwrap] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                (fun _ ht => activeTag_update_passive ht (by rw [hcell]; trivial) trivial
                  (by simp [hst, ProcState.carrierTag]) rfl)
            · rw [ite_eq_right hwrap] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hm : mg = .sleep
          · rw [ite_eq_left hm] at hstep
            by_cases hsp : sleepers = 0
            · rw [ite_eq_left hsp] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                (fun _ ht => activeTag_update_passive ht (by rw [hcell, hm]; trivial) trivial
                  (by simp [hst, ProcState.carrierTag]) rfl)
            · rw [ite_eq_right hsp] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_noop hp hst.symm hcell.symm
          · rw [ite_eq_right hm] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
              (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
              (fun _ ht => activeTag_capture ht hcell hm rfl trivial)
  | execWork =>
      rcases hshape_i with ⟨_, _, _, hheld⟩
      subst hheld
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hd : debt > 0
          · rw [ite_eq_left hd] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_mint_from_idle hp hcell (Or.inl rfl) trivial
          · rw [ite_eq_right hd] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_mint_from_idle hp hcell (Or.inr rfl) trivial
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
              (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
              (fun _ ht => activeTag_update_passive ht (by rw [hcell]; trivial) trivial
                (by simp [hst, ProcState.carrierTag]) rfl)
          · rw [ite_eq_right hd] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
              (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
              (fun _ ht => activeTag_update_passive ht (by rw [hcell]; trivial) trivial
                (by simp [hst, ProcState.carrierTag]) rfl)
      | msg mg =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hm : mg = .sleep
          · rw [ite_eq_left hm] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
          · rw [ite_eq_right hm] at hstep
            by_cases hd : debt > 0
            · rw [ite_eq_left hd] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                (fun _ ht => activeTag_capture ht hcell hm rfl trivial)
            · rw [ite_eq_right hd] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              rw [← hcell]
              exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                (fun _ ht => activeTag_update_cell_same ht
                  (by simp [hst, ProcState.carrierTag]) rfl)
  | execWaitStop =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          cases held with
          | none =>
              by_cases hd : debt > 0
              · rw [ite_eq_left hd] at hstep
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                exact phase_mint_from_idle hp hcell (Or.inl rfl) trivial
              · rw [ite_eq_right hd] at hstep
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                exact phase_mint_from_idle hp hcell (Or.inr rfl) trivial
          | some m =>
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            cases held with
            | none =>
                exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                  (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                  (fun _ ht => activeTag_update_passive ht (by rw [hcell]; trivial) trivial
                    (by simp [hst, ProcState.carrierTag]) rfl)
            | some m =>
                exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                  (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                  (fun _ ht => activeTag_keep_carrier ht
                    (by simp [hst, ProcState.carrierTag]) rfl trivial)
          · rw [ite_eq_right hd] at hstep
            cases held with
            | none =>
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                  (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                  (fun _ ht => activeTag_update_passive ht (by rw [hcell]; trivial) trivial
                    (by simp [hst, ProcState.carrierTag]) rfl)
            | some m =>
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                  (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                  (fun _ ht => activeTag_release ht
                    (by simp [hst, ProcState.carrierTag]) rfl)
      | msg mg =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hm : mg = .sleep
          · rw [ite_eq_left hm] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
          · rw [ite_eq_right hm] at hstep
            cases held with
            | none =>
                by_cases hd : debt > 0
                · rw [ite_eq_left hd] at hstep
                  rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                  exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                    (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                    (fun _ ht => activeTag_capture ht hcell hm rfl trivial)
                · rw [ite_eq_right hd] at hstep
                  rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                  rw [← hcell]
                  exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                    (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                    (fun _ ht => activeTag_update_cell_same ht
                      (by simp [hst, ProcState.carrierTag]) rfl)
            | some m =>
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                exact phase_noop hp hst.symm hcell.symm
  | execOwnFree =>
      rcases hshape_i with ⟨_, _, hheld⟩
      subst hheld
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hd] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_true]
            exact ⟨activeTag_update_passive hoshape.1 (by rw [hcell]; trivial) trivial
                     (by simp [hst, ProcState.carrierTag]) rfl,
                   noReceiver_update_nonrecv hoshape.2 rfl⟩
  | asleep =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case wake =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            rcases hp.of_cell_wake hcell with ⟨o, hown, hopc, htag, hnoRecv⟩
            have hoi : o ≠ i := by
              intro hEq; subst hEq; rw [hst] at hopc; cases hopc
            refine Phase.owned o (uniqueOwner_update_other hown hoi rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_eq_right hoi]
            rw [hopc]
            exact ⟨Or.inr (activeTag_replace htag hcell (by intro h; cases h) rfl),
                   noReceiver_update_nonrecv hnoRecv rfl⟩
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | restore m =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val = 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
              (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
              (fun _ ht => activeTag_release ht (by simp [hst, ProcState.carrierTag]) rfl)
          · rw [ite_eq_right hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case sleep =>
            dsimp only [rmwStep] at hstep
            by_cases hsp : sleepers = 0
            · rw [ite_eq_left hsp] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                (fun _ ht => activeTag_release ht (by simp [hst, ProcState.carrierTag]) rfl)
            · rw [ite_eq_right hsp] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_noop hp hst.symm hcell.symm
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | buf =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case enterMain =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            rcases hp.of_cell_enterMain hcell with ⟨o, hown, hopc, htag, hnoRecv⟩
            have hoi : o ≠ i := by
              intro hEq; subst hEq; rw [hst] at hopc; cases hopc
            refine Phase.owned o (uniqueOwner_update_other hown hoi rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_eq_right hoi]
            rw [hopc]
            exact ⟨Or.inr (activeTag_replace htag hcell (by intro h; cases h) rfl),
                   noReceiver_update_nonrecv hnoRecv rfl⟩
          case sleep =>
            dsimp only [rmwStep] at hstep
            by_cases hsp : sleepers = 0
            · rw [ite_eq_left hsp] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_preserve_background hp (by rw [hcell]; intro h; cases h)
                (by simp [hst, PC.isOwner]) rfl (by simp [hst, PC.isReceiver]) rfl
                (fun _ ht => activeTag_update_passive ht (by rw [hcell]; trivial) trivial
                  (by simp [hst, ProcState.carrierTag]) rfl)
            · rw [ite_eq_right hsp] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              exact phase_noop hp hst.symm hcell.symm
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | main =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case enterCrit =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            rcases hp.of_cell_enterCrit hcell with ⟨o, hown, hopc, htag, hnoRecv⟩
            have hoi : o ≠ i := by
              intro hEq; subst hEq; rw [hst] at hopc; cases hopc
            refine Phase.owned o (uniqueOwner_update_other hown hoi rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_eq_right hoi]
            rw [hopc]
            refine Or.inr ⟨activeTag_replace htag hcell (by intro h; cases h) rfl, i, ?_⟩
            exact ⟨by simp [updateProc], fun j hji => by simpa [updateProc, hji] using hnoRecv j⟩
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | recvState =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_recv_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst]) rfl
          · rw [ite_eq_right hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case incMain =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            rcases hp.of_cell_incMain hcell with ⟨o, hown, hopc, htag, r, hrecv⟩
            have hoi : o ≠ i := by
              intro hEq; subst hEq; rw [hst] at hopc; cases hopc
            have hir : i = r := by
              by_contra hne
              have h1 := hrecv.2 i hne
              rw [hst] at h1
              cases h1
            subst hir
            refine Phase.owned o (uniqueOwner_update_other hown hoi rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_eq_right hoi]
            rw [hopc]
            refine ⟨Or.inr (Or.inr (activeTag_replace htag hcell (by intro h; cases h) rfl)),
                    i, ?_⟩
            exact ⟨by simp [updateProc], fun j hji => by simpa [updateProc, hji] using hrecv.2 j hji⟩
          case incBuf =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            rcases hp.of_cell_incBuf hcell with ⟨o, hown, hopc, htag, r, hrecv⟩
            have hoi : o ≠ i := by
              intro hEq; subst hEq; rw [hst] at hopc; cases hopc
            have hir : i = r := by
              by_contra hne
              have h1 := hrecv.2 i hne
              rw [hst] at h1
              cases h1
            subst hir
            refine Phase.owned o (uniqueOwner_update_other hown hoi rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_eq_right hoi]
            rw [hopc]
            refine ⟨Or.inr (Or.inr (activeTag_replace htag hcell (by intro h; cases h) rfl)),
                    i, ?_⟩
            exact ⟨by simp [updateProc], fun j hji => by simpa [updateProc, hji] using hrecv.2 j hji⟩
          case handoffDone =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            rcases hp.of_cell_handoffDone hcell with ⟨r, hnoOwn, hrecv, htag⟩
            have hir : i = r := by
              by_contra hne
              have h1 := hrecv.2 i hne
              rw [hst] at h1
              cases h1
            subst hir
            have huniqOwn : UniqueOwner ⟨updateProc s.proc i
                ⟨.emitCrit, buf, main, debt, sleepers, held⟩, .count (finZero n)⟩ i := by
              refine ⟨by simp [updateProc, PC.isOwner], fun j hji => ?_⟩
              simpa [updateProc, hji] using hnoOwn j
            have hnoRecv : NoReceiver ⟨updateProc s.proc i
                ⟨.emitCrit, buf, main, debt, sleepers, held⟩, .count (finZero n)⟩ := by
              intro j
              by_cases hji : j = i
              · subst hji; simp [updateProc, PC.isReceiver]
              · simpa [updateProc, hji] using hrecv.2 j hji
            refine Phase.owned i huniqOwn ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_true]
            exact ⟨activeTag_consume htag hcell trivial rfl, hnoRecv⟩
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | supCheck =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hc] at hstep
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            by_cases hsp : sleepers > 0
            · rw [ite_eq_left hsp] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
              dsimp only [OwnerShape]
              simp only [updateProc, ite_true]
              exact ⟨Or.inl (activeTag_publish hoshape.1 (by intro h; cases h) rfl),
                     noReceiver_update_nonrecv hoshape.2 rfl⟩
            · rw [ite_eq_right hsp] at hstep
              by_cases hm : main > 0
              · rw [ite_eq_left hm] at hstep
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
                dsimp only [OwnerShape]
                simp only [updateProc, ite_true]
                exact Or.inl ⟨activeTag_publish hoshape.1 (by intro h; cases h) rfl,
                              noReceiver_update_nonrecv hoshape.2 rfl⟩
              · rw [ite_eq_right hm] at hstep
                by_cases hb : buf > 0
                · rw [ite_eq_left hb] at hstep
                  rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                  refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
                  dsimp only [OwnerShape]
                  simp only [updateProc, ite_true]
                  exact ⟨Or.inl (activeTag_publish hoshape.1 (by intro h; cases h) rfl),
                         noReceiver_update_nonrecv hoshape.2 rfl⟩
                · rw [ite_eq_right hb] at hstep
                  rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                  refine Phase.idle rfl (noOwner_of_uniqueOwner hown rfl)
                    (noReceiver_update_nonrecv hoshape.2 rfl) (fun j => ?_)
                  by_cases hji : j = i
                  · subst hji; simp [updateProc, ProcState.carrierTag]
                  · simpa [updateProc, hji] using hoshape.1.2 j
  | supDrain =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hc] at hstep
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            by_cases hb : buf > 0
            · rw [ite_eq_left hb] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
              dsimp only [OwnerShape]
              simp only [updateProc, ite_true]
              exact ⟨Or.inl (activeTag_publish hoshape.1 (by intro h; cases h) rfl),
                     noReceiver_update_nonrecv hoshape.2 rfl⟩
            · rw [ite_eq_right hb] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
              dsimp only [OwnerShape]
              simp only [updateProc, ite_true]
              exact Or.inl ⟨activeTag_publish hoshape.1 (by intro h; cases h) rfl,
                            noReceiver_update_nonrecv hoshape.2 rfl⟩
  | supWaitAckWake =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case ackWake =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            have htag : ActiveTag s (some .ackWake) :=
              hoshape.1.elim
                (fun h => by
                  have heq := (ActiveTag.cell_msg_eq h hcell (by intro h; cases h)).1
                  cases heq)
                id
            refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_true]
            exact ⟨activeTag_consume htag hcell trivial rfl,
                   noReceiver_update_nonrecv hoshape.2 rfl⟩
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | supWaitAckMain =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case ackMain =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            have htag : ActiveTag s (some .ackMain) :=
              hoshape.1.elim
                (fun h => by
                  have heq := (ActiveTag.cell_msg_eq h hcell (by intro h; cases h)).1
                  cases heq)
                id
            refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_true]
            exact ⟨activeTag_consume htag hcell trivial rfl,
                   noReceiver_update_nonrecv hoshape.2 rfl⟩
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | supWaitAckCrit =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case ackCrit =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            rcases hoshape with ⟨htag, _⟩ | ⟨htag, r, hrecv⟩
            · have heq := (ActiveTag.cell_msg_eq htag hcell (by intro h; cases h)).1
              cases heq
            · have hri : r ≠ i := by
                intro hEq; subst hEq
                have h1 := hrecv.1
                rw [hst] at h1
                cases h1
              refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
              dsimp only [OwnerShape]
              simp only [updateProc, ite_true]
              exact ⟨activeTag_consume htag hcell trivial rfl,
                     r, uniqueReceiver_update_other hrecv hri rfl⟩
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
  | supSend =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hc] at hstep
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            rcases hoshape with ⟨htag, r, hrecv⟩
            have hri : r ≠ i := by
              intro hEq; subst hEq
              have h1 := hrecv.1
              rw [hst] at h1
              cases h1
            by_cases hm : main > 0
            · rw [ite_eq_left hm] at hstep
              rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
              refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
              dsimp only [OwnerShape]
              simp only [updateProc, ite_true]
              exact ⟨Or.inl (activeTag_publish htag (by intro h; cases h) rfl),
                     r, uniqueReceiver_update_other hrecv hri rfl⟩
            · rw [ite_eq_right hm] at hstep
              by_cases hb : buf > 0
              · rw [ite_eq_left hb] at hstep
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
                dsimp only [OwnerShape]
                simp only [updateProc, ite_true]
                exact ⟨Or.inr (Or.inl (activeTag_publish htag (by intro h; cases h) rfl)),
                       r, uniqueReceiver_update_other hrecv hri rfl⟩
              · rw [ite_eq_right hb] at hstep
                rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
                exact Phase.handoff r (noOwner_of_uniqueOwner hown rfl)
                  (uniqueReceiver_update_other hrecv hri rfl)
                  (activeTag_publish htag (by intro h; cases h) rfl)
  | supWaitAckXfer =>
      cases hcell : s.cell with
      | idle =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
          exact phase_noop hp hst.symm hcell.symm
      | count c =>
          rw [hcell] at hstep; dsimp only [rmwStep] at hstep
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_preserve_owner_drain hp (by rw [hcell]; trivial) trivial
              (by simp [hst, PC.isOwner]) (by simp [hst])
          · rw [ite_eq_right hc] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm
      | msg mg =>
          rw [hcell] at hstep
          cases mg
          case ackXfer =>
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            have ⟨hown, hoshape⟩ := hp.of_owner (o := i) (by simp [hst, PC.isOwner])
            dsimp only [OwnerShape] at hoshape
            rw [hst] at hoshape
            dsimp only at hoshape
            rcases hoshape with ⟨htags, r, hrecv⟩
            have htag : ActiveTag s (some .ackXfer) :=
              htags.elim
                (fun h => by
                  have heq := (ActiveTag.cell_msg_eq h hcell (by intro h; cases h)).1
                  cases heq)
                (fun h2 => h2.elim
                  (fun h => by
                    have heq := (ActiveTag.cell_msg_eq h hcell (by intro h; cases h)).1
                    cases heq)
                  id)
            have hri : r ≠ i := by
              intro hEq; subst hEq
              have h1 := hrecv.1
              rw [hst] at h1
              cases h1
            refine Phase.owned i (uniqueOwner_update_self hown rfl) ?_
            dsimp only [OwnerShape]
            simp only [updateProc, ite_true]
            exact ⟨activeTag_consume htag hcell trivial rfl,
                   r, uniqueReceiver_update_other hrecv hri rfl⟩
          all_goals
            dsimp only [rmwStep] at hstep
            rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
            exact phase_noop hp hst.symm hcell.symm

theorem phase_localStep {n : Nat} {s t : LocalConfig n}
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hp : Phase s) (hstep : LocalStep s t) : Phase t := by
  cases hstep with
  | port _ _ _ _ _ h => exact phase_portStep hp h
  | rmw _ _ _ _ h => exact phase_rmwStep hshape hp h

/-! ### Reachability Over `LocalSteps` -/

private theorem localSteps_induction {n : Nat} {P : LocalConfig n → Prop}
    (hstep : ∀ {s t : LocalConfig n}, P s → LocalStep s t → P t)
    {s t : LocalConfig n} (h : LocalSteps s t) (hs : P s) : P t := by
  induction h with
  | refl => exact hs
  | tail _ step ih => exact hstep ih step

theorem allProcShape_localSteps {n : Nat} {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) : ∀ j : Fin n, ProcShape (s.proc j) :=
  globalShape_localSteps h

theorem phase_and_shape_localSteps {n : Nat} {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) :
    (∀ j : Fin n, ProcShape (s.proc j)) ∧ Phase s :=
  localSteps_induction (P := fun s => GlobalShape s.proc ∧ Phase s)
    (fun ⟨hsh, hp⟩ hst => ⟨globalShape_localStep hsh hst, phase_localStep hsh hp hst⟩)
    h ⟨fun _ => procShape_initProc, phase_initLocalConfig n⟩

theorem phase_localSteps {n : Nat} {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) : Phase s :=
  (phase_and_shape_localSteps h).2

/-! ### Reusable Phase Consequences and Per-Mode Projections -/

theorem Phase.owner_unique {n : Nat} {s : LocalConfig n} {i j : Fin n}
    (hp : Phase s)
    (hi : (s.proc i).pc.isOwner = true)
    (hj : (s.proc j).pc.isOwner = true) : i = j := by
  have ⟨hown, _⟩ := hp.of_owner hi
  by_contra hne
  have h := hown.2 j (Ne.symm hne)
  rw [hj] at h
  cases h

theorem Phase.atMostOne_inCrit {n : Nat} {s : LocalConfig n} {i j : Fin n}
    (hp : Phase s)
    (hi : (s.proc i).pc = .inCrit)
    (hj : (s.proc j).pc = .inCrit) : i = j :=
  hp.owner_unique (by simp [hi, PC.isOwner]) (by simp [hj, PC.isOwner])

theorem Phase.exists_activeTag_of_ne_idle {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hne : s.cell ≠ .idle) :
    ∃ t : Option Msg, ActiveTag s t := by
  cases hp with
  | idle hcell _ _ _ => exact absurd hcell hne
  | handoff _ _ _ htag => exact ⟨some .handoffDone, htag⟩
  | owned o _ hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | exact ⟨_, hshape.1⟩
        | exact hshape.1.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
        | exact hshape.elim (fun h => ⟨_, h.1⟩) (fun h => ⟨_, h.1⟩)
        | exact hshape.1.elim (fun h => ⟨_, h⟩)
            (fun h2 => h2.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩))

theorem Phase.carrier_no_cell_ord {n : Nat} {s : LocalConfig n} {k : Fin n} {m : Msg}
    (hp : Phase s) (hk : (s.proc k).carrierTag = some m) :
    s.cell.isCountOrSleep ∧ ∀ j : Fin n, j ≠ k → (s.proc j).carrierTag = none := by
  have hne : s.cell ≠ .idle := by
    intro hidle
    have hnone := (hp.of_cell_idle hidle).2.2 k
    rw [hk] at hnone
    cases hnone
  rcases hp.exists_activeTag_of_ne_idle hne with ⟨_, htag⟩
  rcases ActiveTag.carrier_eq htag hk with ⟨_, hcs, hother⟩
  exact ⟨hcs, hother⟩

theorem Phase.carrier_unique {n : Nat} {s : LocalConfig n} {k₁ k₂ : Fin n} {m₁ m₂ : Msg}
    (hp : Phase s)
    (h1 : (s.proc k₁).carrierTag = some m₁)
    (h2 : (s.proc k₂).carrierTag = some m₂) : k₁ = k₂ ∧ m₁ = m₂ := by
  have ⟨_, hother⟩ := hp.carrier_no_cell_ord h1
  have hk : k₁ = k₂ := by
    by_contra hne
    have h := hother k₂ (Ne.symm hne)
    rw [h2] at h
    cases h
  subst hk
  rw [h1] at h2
  injection h2 with hm
  exact ⟨rfl, hm⟩

theorem Phase.cell_ord_no_carrier {n : Nat} {s : LocalConfig n} {m : Msg}
    (hp : Phase s) (hcell : s.cell = .msg m) (hm : m ≠ .sleep) :
    ∀ j : Fin n, (s.proc j).carrierTag = none := by
  have hne : s.cell ≠ .idle := by rw [hcell]; intro h; cases h
  rcases hp.exists_activeTag_of_ne_idle hne with ⟨_, htag⟩
  exact (ActiveTag.cell_msg_eq htag hcell hm).2

theorem Phase.of_recvState {n : Nat} {s : LocalConfig n} {r : Fin n}
    (hp : Phase s) (hr : (s.proc r).pc = .recvState) :
    UniqueReceiver s r ∧
      ((NoOwner s ∧ ActiveTag s (some .handoffDone)) ∨
       ∃ o : Fin n, UniqueOwner s o ∧
         (((s.proc o).pc = .supWaitAckCrit ∧ ActiveTag s (some .ackCrit)) ∨
          ((s.proc o).pc = .supSend ∧ ActiveTag s none) ∨
          ((s.proc o).pc = .supWaitAckXfer ∧
            (ActiveTag s (some .incMain) ∨ ActiveTag s (some .incBuf) ∨
              ActiveTag s (some .ackXfer))))) := by
  have hnotNoRecv : ¬ NoReceiver s := fun h => by
    have h1 := h r; rw [hr] at h1; cases h1
  have huniq : ∀ r' : Fin n, UniqueReceiver s r' → r = r' := by
    intro r' hr'
    by_contra hne
    have h1 := hr'.2 r hne
    rw [hr] at h1
    cases h1
  cases hp with
  | idle _ _ hnoRecv _ => exact False.elim (hnotNoRecv hnoRecv)
  | handoff r' hnoOwn hrecv htag =>
      have heq := huniq r' hrecv
      subst heq
      exact ⟨hrecv, Or.inl ⟨hnoOwn, htag⟩⟩
  | owned o hown hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc <;> rw [hopc] at hshape
      all_goals first
        | exact False.elim hshape
        | exact False.elim (hnotNoRecv hshape.2)
        | (rcases hshape with ⟨_, hnoRecv⟩ | ⟨htag, r', hrecv⟩
           · exact False.elim (hnotNoRecv hnoRecv)
           · have heq := huniq r' hrecv
             subst heq
             exact ⟨hrecv, Or.inr ⟨o, hown, Or.inl ⟨hopc, htag⟩⟩⟩)
        | (rcases hshape with ⟨htag, r', hrecv⟩
           have heq := huniq r' hrecv
           subst heq
           exact ⟨hrecv, Or.inr ⟨o, hown, Or.inr (Or.inl ⟨hopc, htag⟩)⟩⟩)
        | (rcases hshape with ⟨htag, r', hrecv⟩
           have heq := huniq r' hrecv
           subst heq
           exact ⟨hrecv, Or.inr ⟨o, hown, Or.inr (Or.inr ⟨hopc, htag⟩)⟩⟩)

theorem Phase.receiver_unique {n : Nat} {s : LocalConfig n} {r₁ r₂ : Fin n}
    (hp : Phase s)
    (h1 : (s.proc r₁).pc = .recvState)
    (h2 : (s.proc r₂).pc = .recvState) : r₁ = r₂ := by
  have hrecv := (hp.of_recvState h1).1
  by_contra hne
  have h := hrecv.2 r₂ (Ne.symm hne)
  rw [h2] at h
  cases h

theorem Phase.of_execOwnFree {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .execOwnFree) :
    UniqueOwner s o ∧ ActiveTag s none ∧ NoReceiver s := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_emitCrit {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .emitCrit) :
    UniqueOwner s o ∧ ActiveTag s none ∧ NoReceiver s := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_inCrit {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .inCrit) :
    UniqueOwner s o ∧ ActiveTag s none ∧ NoReceiver s := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_supCheck {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .supCheck) :
    UniqueOwner s o ∧ ActiveTag s none ∧ NoReceiver s := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_supDrain {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .supDrain) :
    UniqueOwner s o ∧ ActiveTag s none ∧ NoReceiver s := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_supWaitAckMain {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .supWaitAckMain) :
    UniqueOwner s o ∧
      (ActiveTag s (some .enterMain) ∨ ActiveTag s (some .ackMain)) ∧
      NoReceiver s := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_supWaitAckWake {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .supWaitAckWake) :
    UniqueOwner s o ∧
      (ActiveTag s (some .wake) ∨ ActiveTag s (some .ackWake)) ∧
      NoReceiver s := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_supWaitAckCrit {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .supWaitAckCrit) :
    UniqueOwner s o ∧
      ((ActiveTag s (some .enterCrit) ∧ NoReceiver s) ∨
       (ActiveTag s (some .ackCrit) ∧ ∃ r : Fin n, UniqueReceiver s r)) := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape⟩

theorem Phase.of_supSend {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .supSend) :
    UniqueOwner s o ∧ ActiveTag s none ∧ ∃ r : Fin n, UniqueReceiver s r := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

theorem Phase.of_supWaitAckXfer {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hp : Phase s) (ho : (s.proc o).pc = .supWaitAckXfer) :
    UniqueOwner s o ∧
      (ActiveTag s (some .incMain) ∨ ActiveTag s (some .incBuf) ∨
        ActiveTag s (some .ackXfer)) ∧
      ∃ r : Fin n, UniqueReceiver s r := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape; rw [ho] at hshape; dsimp only at hshape
  exact ⟨hown, hshape.1, hshape.2⟩

/-! ### Reachable Corollaries from `LocalSteps (initLocalConfig n)` -/

theorem atMostOne_inCrit_localSteps {n : Nat} {s : LocalConfig n} {i j : Fin n}
    (h : LocalSteps (initLocalConfig n) s)
    (hi : (s.proc i).pc = .inCrit)
    (hj : (s.proc j).pc = .inCrit) : i = j :=
  (phase_localSteps h).atMostOne_inCrit hi hj

theorem of_cell_idle_localSteps {n : Nat} {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) (hcell : s.cell = .idle) :
    NoOwner s ∧ NoReceiver s ∧ ∀ j : Fin n, (s.proc j).carrierTag = none :=
  (phase_localSteps h).of_cell_idle hcell

theorem owner_unique_localSteps {n : Nat} {s : LocalConfig n} {i j : Fin n}
    (h : LocalSteps (initLocalConfig n) s)
    (hi : (s.proc i).pc.isOwner = true)
    (hj : (s.proc j).pc.isOwner = true) : i = j :=
  (phase_localSteps h).owner_unique hi hj

theorem receiver_unique_localSteps {n : Nat} {s : LocalConfig n} {r₁ r₂ : Fin n}
    (h : LocalSteps (initLocalConfig n) s)
    (h1 : (s.proc r₁).pc = .recvState)
    (h2 : (s.proc r₂).pc = .recvState) : r₁ = r₂ :=
  (phase_localSteps h).receiver_unique h1 h2

theorem carrier_unique_localSteps {n : Nat} {s : LocalConfig n} {k₁ k₂ : Fin n} {m₁ m₂ : Msg}
    (h : LocalSteps (initLocalConfig n) s)
    (h1 : (s.proc k₁).carrierTag = some m₁)
    (h2 : (s.proc k₂).carrierTag = some m₂) : k₁ = k₂ ∧ m₁ = m₂ :=
  (phase_localSteps h).carrier_unique h1 h2

end DistributedAlgorithms.MutualExclusion.ExecutiveME

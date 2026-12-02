import DistributedAlgorithms.SharedMemory.ReadWriteReplayOrder
import DistributedAlgorithms.SharedMemory.ReadWriteSetAgreement
import DistributedAlgorithms.SharedMemory.SnapshotSetAgreement

namespace DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot

open ReadWriteWaitFree (Schedule Cofinal)
open SnapshotToWeaklySynchronous (EmittedDecision snapshotStep setAt_self)
open RegisterTimestampLinearization (WriteHistory)

variable {n : Nat} {Addr Val Local V : Type} [DecidableEq Addr]
variable (P : ReadWriteWaitFree.Program n Addr Val Local V)
variable (inputs : Fin n → V) (σ : Schedule n)

/-! ### Operational trace replay invariants -/

private theorem option_get_eq_of_eq_some {α : Type} {o : Option α} {a : α}
    (h : o = some a) (hs : o.isSome = true) : o.get hs = a := by
  subst h
  rfl

private theorem writeHistory_write_addr (w : PublishStep P inputs σ) :
    ((writeHistory P inputs σ).write w).addr = ((pendingAt P inputs σ w.1).get w.2).addr :=
  completedWrite_addr P inputs σ w

private theorem writeHistory_write_val (w : PublishStep P inputs σ) :
    ((writeHistory P inputs σ).write w).val = ((pendingAt P inputs σ w.1).get w.2).val :=
  completedWrite_val P inputs σ w

private theorem rank_lt_iff (e : OriginalEvent P inputs σ) (k : Nat) :
    (orderedOriginalEvents P inputs σ).symm e < k ↔
      e < (orderedOriginalEvents P inputs σ) k := by
  rw [← (orderedOriginalEvents P inputs σ).lt_iff_lt,
    (orderedOriginalEvents P inputs σ).apply_symm_apply]

private theorem rank_le_rank_iff (a b : OriginalEvent P inputs σ) :
    (orderedOriginalEvents P inputs σ).symm a ≤ (orderedOriginalEvents P inputs σ).symm b ↔
      a ≤ b :=
  (orderedOriginalEvents P inputs σ).symm.le_iff_le

private theorem rank_eq_iff (e : OriginalEvent P inputs σ) (k : Nat) :
    (orderedOriginalEvents P inputs σ).symm e = k ↔
      e = (orderedOriginalEvents P inputs σ) k := by
  constructor
  · intro h
    rw [← h, (orderedOriginalEvents P inputs σ).apply_symm_apply]
  · intro h
    rw [h, (orderedOriginalEvents P inputs σ).symm_apply_apply]

private theorem originalEvent_lt_iff_of_same_actor {a b : OriginalEvent P inputs σ}
    (same : σ a.time = σ b.time) : a < b ↔ a.time < b.time := by
  constructor
  · intro hlt
    rcases lt_trichotomy a.time b.time with h | h | h
    · exact h
    · exact False.elim (ne_of_lt hlt (OriginalEvent.ext h))
    · exact False.elim (lt_asymm hlt (originalEvent_lt_of_same_actor P inputs σ h same.symm))
  · intro hlt
    exact originalEvent_lt_of_same_actor P inputs σ hlt same

private theorem cut_at_event (k : Nat) :
    ∀ a : OriginalEvent P inputs σ,
      σ a.time = originalSchedule P inputs σ k →
      ((orderedOriginalEvents P inputs σ).symm a < k ↔
        a.time < ((orderedOriginalEvents P inputs σ) k).time) := by
  intro a hsame
  rw [rank_lt_iff]
  exact originalEvent_lt_iff_of_same_actor P inputs σ hsame

/-- Relational cut invariant for per-actor local states at logical replay index `k`:
whenever physical boundary `b` separates actor `i`'s completed original events before
rank `k` from those at or after rank `k`, the replayed local state of `i` at `k` equals
the compiler's original local state of `i` at `b`. -/
def LocalCutInvariant (k : Nat) : Prop :=
  ∀ (i : Fin n) (b : Nat),
    (∀ e : OriginalEvent P inputs σ, σ e.time = i →
      ((orderedOriginalEvents P inputs σ).symm e < k ↔ e.time < b)) →
    (P.execConfig inputs (originalSchedule P inputs σ) k).locals i =
      ((execConfig P inputs σ b).state i).localState

/-- Relational prefix invariant for the replayed shared register heap at logical replay
index `k`: each address holds `P.initHeap addr` if no publication to `addr` precedes
rank `k`, and holds the value of the latest publication to `addr` in replay order
among those preceding rank `k` otherwise. -/
def HeapInvariant (k : Nat) : Prop :=
  ∀ addr : Addr,
    ((∀ w : PublishStep P inputs σ,
        ((writeHistory P inputs σ).write w).addr = addr →
        ¬ (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) < k) →
      (P.execConfig inputs (originalSchedule P inputs σ) k).heap addr = P.initHeap addr) ∧
    (∀ w : PublishStep P inputs σ,
      ((writeHistory P inputs σ).write w).addr = addr →
      (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) < k →
      (∀ u : PublishStep P inputs σ,
        ((writeHistory P inputs σ).write u).addr = addr →
        (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ u) < k →
        publicationEvent P inputs σ u ≤ publicationEvent P inputs σ w) →
      (P.execConfig inputs (originalSchedule P inputs σ) k).heap addr =
        ((writeHistory P inputs σ).write w).val)

private theorem read_heap_eq_of_heapInvariant {k : Nat}
    (hheap : HeapInvariant P inputs σ k)
    {i : Fin n} {addr : Addr} {val : Val} {next : Local}
    (hread : execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time =
      .read i addr val next) :
    (P.execConfig inputs (originalSchedule P inputs σ) k).heap addr = val := by
  let e := (orderedOriginalEvents P inputs σ) k
  rcases read_value_in_replay_order P inputs σ e hread with
    ⟨hnone, hval⟩ | ⟨w, hw_addr, hw_lt, hval, hw_max⟩
  · rw [hval]
    refine (hheap addr).1 ?_
    intro w hw_addr hlt
    exact hnone w hw_addr ((rank_lt_iff P inputs σ (publicationEvent P inputs σ w) k).mp hlt)
  · rw [hval]
    refine (hheap addr).2 w hw_addr
      ((rank_lt_iff P inputs σ (publicationEvent P inputs σ w) k).mpr hw_lt) ?_
    intro u hu_addr hu_lt
    rcases hw_max u hu_addr
      ((rank_lt_iff P inputs σ (publicationEvent P inputs σ u) k).mp hu_lt) with rfl | hlt
    · exact le_rfl
    · exact le_of_lt hlt

private theorem execConfig_replay_locals_ne (k : Nat) {j : Fin n}
    (hne : j ≠ originalSchedule P inputs σ k) :
    (P.execConfig inputs (originalSchedule P inputs σ) (k + 1)).locals j =
      (P.execConfig inputs (originalSchedule P inputs σ) k).locals j := by
  rw [ReadWriteWaitFree.Program.execConfig_succ]
  unfold ReadWriteWaitFree.Program.stepConfig
  cases P.stepOp (originalSchedule P inputs σ k)
      ((P.execConfig inputs (originalSchedule P inputs σ) k).locals
        (originalSchedule P inputs σ k)) <;>
    simp [hne]

private theorem execConfig_replay_active_local {k : Nat}
    (hloc : LocalCutInvariant P inputs σ k)
    (hheap : HeapInvariant P inputs σ k) :
    (P.execConfig inputs (originalSchedule P inputs σ) (k + 1)).locals
      (originalSchedule P inputs σ k) =
    ((execConfig P inputs σ (((orderedOriginalEvents P inputs σ) k).time + 1)).state
      (originalSchedule P inputs σ k)).localState := by
  let e := (orderedOriginalEvents P inputs σ) k
  let t := e.time
  let i := originalSchedule P inputs σ k
  have hcur : (P.execConfig inputs (originalSchedule P inputs σ) k).locals i =
      ((execConfig P inputs σ t).state i).localState :=
    hloc i t (cut_at_event P inputs σ k)
  have hcomp : ((execConfig P inputs σ (t + 1)).state i).localState =
      (execMicroStep P inputs σ t).originalNext?.getD
        ((execConfig P inputs σ t).state i).localState := by
    rw [execConfig_succ_originalLocal P inputs σ t i, ite_eq_left (show i = σ t from rfl)]
  rw [ReadWriteWaitFree.Program.execConfig_succ]
  change (P.stepConfig (P.execConfig inputs (originalSchedule P inputs σ) k) i).locals i =
    ((execConfig P inputs σ (t + 1)).state i).localState
  rw [hcomp]
  unfold ReadWriteWaitFree.Program.stepConfig
  cases hms : execMicroStep P inputs σ t with
  | writeSelect actor addr tag val next =>
      have hOrig := e.original
      change (execMicroStep P inputs σ t).isOriginalStep = true at hOrig
      rw [hms] at hOrig
      simp [MicroStep.isOriginalStep] at hOrig
  | read actor addr val next =>
      rcases (execMicroStep_eq_read_iff P inputs σ t actor addr val next).mp hms with
        ⟨hact, _, cont, hop, _, hnext⟩
      have hact' : actor = i := hact.symm
      subst hact'
      have hval := read_heap_eq_of_heapInvariant P inputs σ hheap hms
      rw [hcur, hop]
      simp [MicroStep.originalNext?, hval, hnext]
  | writePublish actor addr tag val next =>
      rcases (execMicroStep_eq_writePublish_iff P inputs σ t actor addr tag val next).mp hms with
        ⟨hact, hpend⟩
      have hact' : actor = i := hact.symm
      subst hact'
      have hpub : (pendingAt P inputs σ t).isSome = true := by simp [hpend]
      let w : PublishStep P inputs σ := ⟨t, hpub⟩
      have hget : (pendingAt P inputs σ t).get hpub =
          { addr := addr, tag := tag, val := val, next := next } :=
        option_get_eq_of_eq_some hpend hpub
      have hop := writePublish_stepOp P inputs σ w
      dsimp only [w] at hop
      rw [hget] at hop
      change P.stepOp i ((execConfig P inputs σ t).state i).localState =
        .write addr val next at hop
      rw [hcur, hop]
      simp [MicroStep.originalNext?]
  | decide actor v next =>
      rcases (execMicroStep_eq_decide_iff P inputs σ t actor v next).mp hms with
        ⟨hact, _, hop⟩
      have hact' : actor = i := hact.symm
      subst hact'
      rw [hcur, hop]
      simp [MicroStep.originalNext?]
  | noop actor next =>
      rcases (execMicroStep_eq_noop_iff P inputs σ t actor next).mp hms with
        ⟨hact, _, hop⟩
      have hact' : actor = i := hact.symm
      subst hact'
      rw [hcur, hop]
      simp [MicroStep.originalNext?]

private theorem localCutInvariant_succ {k : Nat}
    (hloc : LocalCutInvariant P inputs σ k)
    (hheap : HeapInvariant P inputs σ k) :
    LocalCutInvariant P inputs σ (k + 1) := by
  intro j b hcut
  let e := (orderedOriginalEvents P inputs σ) k
  let t := e.time
  let i := originalSchedule P inputs σ k
  by_cases hji : j = i
  · subst hji
    have hlt : t < b := by
      have hrank : (orderedOriginalEvents P inputs σ).symm e < k + 1 := by
        dsimp only [e]
        rw [(orderedOriginalEvents P inputs σ).symm_apply_apply]
        exact Nat.lt_succ_self k
      exact (hcut e rfl).mp hrank
    have hle : t + 1 ≤ b := Nat.succ_le_of_lt hlt
    have hidle : ∀ s, t + 1 ≤ s → s < b → σ s = i →
        (execMicroStep P inputs σ s).isOriginalStep = false := by
      intro s hlo hhi hs
      cases hms : (execMicroStep P inputs σ s).isOriginalStep with
      | false => rfl
      | true =>
          let a : OriginalEvent P inputs σ := ⟨s, hms⟩
          have ha_rank : (orderedOriginalEvents P inputs σ).symm a < k + 1 :=
            (hcut a hs).mpr hhi
          have ha_le_k : (orderedOriginalEvents P inputs σ).symm a ≤ k :=
            Nat.le_of_lt_succ ha_rank
          have ha_le_e : a ≤ e := by
            have hle' := (orderedOriginalEvents P inputs σ).le_iff_le.mpr ha_le_k
            rwa [(orderedOriginalEvents P inputs σ).apply_symm_apply] at hle'
          have hts : e.time < a.time := by
            change t < s
            omega
          have he_lt_a : e < a :=
            originalEvent_lt_of_same_actor P inputs σ hts hs.symm
          exact False.elim (not_lt_of_ge ha_le_e he_lt_a)
    rw [originalLocal_eq_of_no_original_between P inputs σ i hle hidle]
    exact execConfig_replay_active_local P inputs σ hloc hheap
  · rw [execConfig_replay_locals_ne P inputs σ k hji]
    refine hloc j b ?_
    intro a ha
    have hne_k : (orderedOriginalEvents P inputs σ).symm a ≠ k := by
      intro heq
      have hae : a = e := (rank_eq_iff P inputs σ a k).mp heq
      have hje : j = i := by
        calc
          j = σ a.time := ha.symm
          _ = σ e.time := congrArg (fun x => σ x.time) hae
          _ = i := rfl
      exact hji hje
    have hiff : (orderedOriginalEvents P inputs σ).symm a < k ↔
        (orderedOriginalEvents P inputs σ).symm a < k + 1 := by
      omega
    exact hiff.trans (hcut a ha)

private theorem heapInvariant_succ {k : Nat}
    (hloc : LocalCutInvariant P inputs σ k)
    (hheap : HeapInvariant P inputs σ k) :
    HeapInvariant P inputs σ (k + 1) := by
  let e := (orderedOriginalEvents P inputs σ) k
  let t := e.time
  let i := originalSchedule P inputs σ k
  have hcur : (P.execConfig inputs (originalSchedule P inputs σ) k).locals i =
      ((execConfig P inputs σ t).state i).localState :=
    hloc i t (cut_at_event P inputs σ k)
  have hheap_unchanged :
      pendingAt P inputs σ t = none →
      (P.execConfig inputs (originalSchedule P inputs σ) (k + 1)).heap =
        (P.execConfig inputs (originalSchedule P inputs σ) k).heap →
      HeapInvariant P inputs σ (k + 1) := by
    intro hpend hEq addr
    have hrank_iff : ∀ w : PublishStep P inputs σ,
        (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) < k + 1 ↔
        (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) < k := by
      intro w
      have hne : (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) ≠ k := by
        intro heq
        have hwe : publicationEvent P inputs σ w = e :=
          (rank_eq_iff P inputs σ (publicationEvent P inputs σ w) k).mp heq
        have hwt : w.1 = t := congrArg OriginalEvent.time hwe
        have hsome : (pendingAt P inputs σ t).isSome = true := by
          rw [← hwt]
          exact w.2
        simp [hpend] at hsome
      omega
    rw [hEq]
    constructor
    · intro hnone
      refine (hheap addr).1 ?_
      intro w hw hlt
      exact hnone w hw ((hrank_iff w).mpr hlt)
    · intro w hw hlt hmax
      refine (hheap addr).2 w hw ((hrank_iff w).mp hlt) ?_
      intro u hu hult
      exact hmax u hu ((hrank_iff u).mpr hult)
  cases hms : execMicroStep P inputs σ t with
  | writeSelect actor addr tag val next =>
      have hOrig := e.original
      change (execMicroStep P inputs σ t).isOriginalStep = true at hOrig
      rw [hms] at hOrig
      simp [MicroStep.isOriginalStep] at hOrig
  | read actor addr val next =>
      rcases (execMicroStep_eq_read_iff P inputs σ t actor addr val next).mp hms with
        ⟨hact, hpend, cont, hop, _, _⟩
      have hact' : actor = i := hact.symm
      subst hact'
      apply hheap_unchanged hpend
      rw [ReadWriteWaitFree.Program.execConfig_succ]
      change (P.stepConfig (P.execConfig inputs (originalSchedule P inputs σ) k) i).heap = _
      unfold ReadWriteWaitFree.Program.stepConfig
      rw [hcur, hop]
  | decide actor v next =>
      rcases (execMicroStep_eq_decide_iff P inputs σ t actor v next).mp hms with
        ⟨hact, hpend, hop⟩
      have hact' : actor = i := hact.symm
      subst hact'
      apply hheap_unchanged hpend
      rw [ReadWriteWaitFree.Program.execConfig_succ]
      change (P.stepConfig (P.execConfig inputs (originalSchedule P inputs σ) k) i).heap = _
      unfold ReadWriteWaitFree.Program.stepConfig
      rw [hcur, hop]
  | noop actor next =>
      rcases (execMicroStep_eq_noop_iff P inputs σ t actor next).mp hms with
        ⟨hact, hpend, hop⟩
      have hact' : actor = i := hact.symm
      subst hact'
      apply hheap_unchanged hpend
      rw [ReadWriteWaitFree.Program.execConfig_succ]
      change (P.stepConfig (P.execConfig inputs (originalSchedule P inputs σ) k) i).heap = _
      unfold ReadWriteWaitFree.Program.stepConfig
      rw [hcur, hop]
  | writePublish actor addr₀ tag val₀ next =>
      rcases (execMicroStep_eq_writePublish_iff P inputs σ t actor addr₀ tag val₀ next).mp hms with
        ⟨hact, hpend⟩
      have hact' : actor = i := hact.symm
      subst hact'
      have hpub : (pendingAt P inputs σ t).isSome = true := by simp [hpend]
      let w₀ : PublishStep P inputs σ := ⟨t, hpub⟩
      have hget : (pendingAt P inputs σ t).get hpub =
          { addr := addr₀, tag := tag, val := val₀, next := next } :=
        option_get_eq_of_eq_some hpend hpub
      have hw₀_event : publicationEvent P inputs σ w₀ = e := OriginalEvent.ext rfl
      have hw₀_rank :
          (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w₀) = k :=
        (rank_eq_iff P inputs σ (publicationEvent P inputs σ w₀) k).mpr hw₀_event
      have hw₀_addr : ((writeHistory P inputs σ).write w₀).addr = addr₀ := by
        rw [writeHistory_write_addr P inputs σ w₀]
        change ((pendingAt P inputs σ t).get hpub).addr = addr₀
        rw [hget]
      have hw₀_val : ((writeHistory P inputs σ).write w₀).val = val₀ := by
        rw [writeHistory_write_val P inputs σ w₀]
        change ((pendingAt P inputs σ t).get hpub).val = val₀
        rw [hget]
      have hop := writePublish_stepOp P inputs σ w₀
      dsimp only [w₀] at hop
      rw [hget] at hop
      change P.stepOp i ((execConfig P inputs σ t).state i).localState =
        .write addr₀ val₀ next at hop
      have hheap_eq :
          (P.execConfig inputs (originalSchedule P inputs σ) (k + 1)).heap =
            Function.update (P.execConfig inputs (originalSchedule P inputs σ) k).heap addr₀ val₀ := by
        rw [ReadWriteWaitFree.Program.execConfig_succ]
        change (P.stepConfig (P.execConfig inputs (originalSchedule P inputs σ) k) i).heap = _
        unfold ReadWriteWaitFree.Program.stepConfig
        rw [hcur, hop]
      intro addr
      by_cases haddr : addr = addr₀
      · subst haddr
        rw [hheap_eq]
        constructor
        · intro hnone
          exfalso
          exact hnone w₀ hw₀_addr (by rw [hw₀_rank]; exact Nat.lt_succ_self k)
        · intro w hw_addr hw_lt hw_max
          have hw₀_le_w : publicationEvent P inputs σ w₀ ≤ publicationEvent P inputs σ w :=
            hw_max w₀ hw₀_addr (by rw [hw₀_rank]; exact Nat.lt_succ_self k)
          have hk_le :
              k ≤ (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) := by
            rw [← hw₀_rank]
            exact (rank_le_rank_iff P inputs σ _ _).mpr hw₀_le_w
          have hrank_eq :
              (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) = k := by
            omega
          have hwe : publicationEvent P inputs σ w = publicationEvent P inputs σ w₀ :=
            ((rank_eq_iff P inputs σ _ k).mp hrank_eq).trans hw₀_event.symm
          have hww₀ : w = w₀ := Subtype.ext (congrArg OriginalEvent.time hwe)
          rw [hww₀, hw₀_val]
          simp
      · rw [hheap_eq]
        have hupd : Function.update (P.execConfig inputs (originalSchedule P inputs σ) k).heap
            addr₀ val₀ addr =
            (P.execConfig inputs (originalSchedule P inputs σ) k).heap addr := by
          simp [haddr]
        rw [hupd]
        have hrank_iff : ∀ w : PublishStep P inputs σ,
            ((writeHistory P inputs σ).write w).addr = addr →
            ((orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) < k + 1 ↔
              (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) < k) := by
          intro w hw_addr
          have hne : (orderedOriginalEvents P inputs σ).symm (publicationEvent P inputs σ w) ≠ k := by
            intro heq
            have hwe : publicationEvent P inputs σ w = publicationEvent P inputs σ w₀ :=
              ((rank_eq_iff P inputs σ _ k).mp heq).trans hw₀_event.symm
            have hww₀ : w = w₀ := Subtype.ext (congrArg OriginalEvent.time hwe)
            apply haddr
            rw [← hw_addr, hww₀, hw₀_addr]
          omega
        constructor
        · intro hnone
          refine (hheap addr).1 ?_
          intro w hw hlt
          exact hnone w hw ((hrank_iff w hw).mpr hlt)
        · intro w hw hlt hmax
          refine (hheap addr).2 w hw ((hrank_iff w hw).mp hlt) ?_
          intro u hu hult
          exact hmax u hu ((hrank_iff u hu).mpr hult)

/-- Both the relational local-cut invariant and the relational heap-prefix invariant hold
at every logical replay index `k`. -/
theorem replay_invariants (k : Nat) :
    LocalCutInvariant P inputs σ k ∧ HeapInvariant P inputs σ k := by
  induction k with
  | zero =>
      constructor
      · intro i b hcut
        have hidle : ∀ t, 0 ≤ t → t < b → σ t = i →
            (execMicroStep P inputs σ t).isOriginalStep = false := by
          intro t _ htb ht
          cases hms : (execMicroStep P inputs σ t).isOriginalStep with
          | false => rfl
          | true =>
              let e : OriginalEvent P inputs σ := ⟨t, hms⟩
              have hlt : (orderedOriginalEvents P inputs σ).symm e < 0 :=
                (hcut e ht).mpr htb
              exact False.elim (Nat.not_lt_zero _ hlt)
        rw [originalLocal_eq_of_no_original_between P inputs σ i (Nat.zero_le b) hidle]
        rfl
      · intro addr
        constructor
        · intro _
          rfl
        · intro _ _ hlt _
          exact False.elim (Nat.not_lt_zero _ hlt)
  | succ k ih =>
      exact ⟨localCutInvariant_succ P inputs σ ih.1 ih.2,
        heapInvariant_succ P inputs σ ih.1 ih.2⟩

/-- At each logical replay step `k`, the scheduled actor's local state in the replayed
source execution equals its compiled original local state at the corresponding physical
microstep time. -/
theorem replay_local_at_event (k : Nat) :
    (P.execConfig inputs (originalSchedule P inputs σ) k).locals
      (originalSchedule P inputs σ k) =
    ((execConfig P inputs σ ((orderedOriginalEvents P inputs σ) k).time).state
      (originalSchedule P inputs σ k)).localState :=
  (replay_invariants P inputs σ k).1
    (originalSchedule P inputs σ k)
    ((orderedOriginalEvents P inputs σ) k).time
    (cut_at_event P inputs σ k)

/-- At a read event in the replay order, the replayed heap holds the exact value
observed by the compiled snapshot read. -/
theorem replay_read_value_at_event (k : Nat)
    {i : Fin n} {addr : Addr} {val : Val} {next : Local}
    (hread : execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time =
      .read i addr val next) :
    (P.execConfig inputs (originalSchedule P inputs σ) k).heap addr = val :=
  read_heap_eq_of_heapInvariant P inputs σ (replay_invariants P inputs σ k).2 hread

/-- Exact operation correspondence for a compiled `.read` microstep. -/
theorem replay_execEvent_of_read (k : Nat)
    {i : Fin n} {addr : Addr} {val : Val} {next : Local}
    (hread : execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time =
      .read i addr val next) :
    P.execEvent inputs (originalSchedule P inputs σ) k = .read i addr val := by
  rcases (execMicroStep_eq_read_iff P inputs σ _ i addr val next).mp hread with
    ⟨hact, _, cont, hop, _, _⟩
  have hloc := replay_local_at_event P inputs σ k
  have hval := replay_read_value_at_event P inputs σ k hread
  have hsched : originalSchedule P inputs σ k = i := hact
  rw [hsched] at hloc
  unfold ReadWriteWaitFree.Program.execEvent ReadWriteWaitFree.Program.stepEvent
  simp only [hsched, hloc, hop, hval]

/-- Exact operation correspondence for a compiled `.writePublish` microstep. -/
theorem replay_execEvent_of_writePublish (k : Nat)
    {i : Fin n} {addr : Addr} {tag : Tag n} {val : Val} {next : Local}
    (hpubStep : execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time =
      .writePublish i addr tag val next) :
    P.execEvent inputs (originalSchedule P inputs σ) k = .write i addr val := by
  let t := ((orderedOriginalEvents P inputs σ) k).time
  rcases (execMicroStep_eq_writePublish_iff P inputs σ t i addr tag val next).mp hpubStep with
    ⟨hact, hpend⟩
  have hpub : (pendingAt P inputs σ t).isSome = true := by simp [hpend]
  let w : PublishStep P inputs σ := ⟨t, hpub⟩
  have hget : (pendingAt P inputs σ t).get hpub =
      { addr := addr, tag := tag, val := val, next := next } :=
    option_get_eq_of_eq_some hpend hpub
  have hop := writePublish_stepOp P inputs σ w
  dsimp only [w] at hop
  rw [hget, hact] at hop
  dsimp only [t] at hop
  have hloc := replay_local_at_event P inputs σ k
  have hsched : originalSchedule P inputs σ k = i := hact
  rw [hsched] at hloc
  unfold ReadWriteWaitFree.Program.execEvent ReadWriteWaitFree.Program.stepEvent
  rw [hsched, hloc, hop]

/-- Exact operation correspondence for a compiled `.decide` microstep. -/
theorem replay_execEvent_of_decide (k : Nat)
    {i : Fin n} {v : V} {next : Local}
    (hdec : execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time =
      .decide i v next) :
    P.execEvent inputs (originalSchedule P inputs σ) k = .decide i v := by
  rcases (execMicroStep_eq_decide_iff P inputs σ _ i v next).mp hdec with
    ⟨hact, _, hop⟩
  have hloc := replay_local_at_event P inputs σ k
  have hsched : originalSchedule P inputs σ k = i := hact
  rw [hsched] at hloc
  unfold ReadWriteWaitFree.Program.execEvent ReadWriteWaitFree.Program.stepEvent
  rw [hsched, hloc, hop]

/-- Exact operation correspondence for a compiled `.noop` microstep. -/
theorem replay_execEvent_of_noop (k : Nat)
    {i : Fin n} {next : Local}
    (hnoop : execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time =
      .noop i next) :
    P.execEvent inputs (originalSchedule P inputs σ) k = .noop i := by
  rcases (execMicroStep_eq_noop_iff P inputs σ _ i next).mp hnoop with
    ⟨hact, _, hop⟩
  have hloc := replay_local_at_event P inputs σ k
  have hsched : originalSchedule P inputs σ k = i := hact
  rw [hsched] at hloc
  unfold ReadWriteWaitFree.Program.execEvent ReadWriteWaitFree.Program.stepEvent
  rw [hsched, hloc, hop]

/-! ### Exact decision correspondence -/

/-- Exact owner-and-value decision correspondence at each logical replay index `k`. -/
theorem replay_decision_iff (k : Nat) (i : Fin n) (v : V) :
    (originalSchedule P inputs σ k = i ∧
      P.execDecision inputs (originalSchedule P inputs σ) k = some v) ↔
    ∃ next,
      execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time = .decide i v next := by
  let e := (orderedOriginalEvents P inputs σ) k
  let t := e.time
  have hdec_eq :
      P.execDecision inputs (originalSchedule P inputs σ) k =
        (P.stepOp (originalSchedule P inputs σ k)
          (((execConfig P inputs σ t).state
            (originalSchedule P inputs σ k)).localState)).decision? := by
    change P.stepDecision (P.execConfig inputs (originalSchedule P inputs σ) k)
      (originalSchedule P inputs σ k) = _
    rw [ReadWriteWaitFree.Program.stepDecision_eq_op_decision, replay_local_at_event P inputs σ k]
  constructor
  · rintro ⟨hsched, hdec⟩
    rw [hdec_eq, hsched] at hdec
    cases hms : execMicroStep P inputs σ t with
    | writeSelect actor addr tag val next =>
        have hOrig := e.original
        change (execMicroStep P inputs σ t).isOriginalStep = true at hOrig
        rw [hms] at hOrig
        simp [MicroStep.isOriginalStep] at hOrig
    | read actor addr val next =>
        rcases (execMicroStep_eq_read_iff P inputs σ t actor addr val next).mp hms with
          ⟨hact, _, cont, hop, _, _⟩
        have hi : actor = i := hact.symm.trans hsched
        subst hi
        rw [hop] at hdec
        simp [ReadWriteWaitFree.Op.decision?] at hdec
    | writePublish actor addr tag val next =>
        rcases (execMicroStep_eq_writePublish_iff P inputs σ t actor addr tag val next).mp hms with
          ⟨hact, hpend⟩
        have hpub : (pendingAt P inputs σ t).isSome = true := by simp [hpend]
        let w : PublishStep P inputs σ := ⟨t, hpub⟩
        have hop := writePublish_stepOp P inputs σ w
        dsimp only [w] at hop
        have hget : (pendingAt P inputs σ t).get hpub =
            { addr := addr, tag := tag, val := val, next := next } :=
          option_get_eq_of_eq_some hpend hpub
        rw [hget] at hop
        have hi : σ t = i := hsched
        rw [hi] at hop
        rw [hop] at hdec
        simp [ReadWriteWaitFree.Op.decision?] at hdec
    | decide actor v' next =>
        rcases (execMicroStep_eq_decide_iff P inputs σ t actor v' next).mp hms with
          ⟨hact, _, hop⟩
        have hi : actor = i := hact.symm.trans hsched
        subst hi
        rw [hop] at hdec
        simp [ReadWriteWaitFree.Op.decision?] at hdec
        subst hdec
        exact ⟨next, rfl⟩
    | noop actor next =>
        rcases (execMicroStep_eq_noop_iff P inputs σ t actor next).mp hms with
          ⟨hact, _, hop⟩
        have hi : actor = i := hact.symm.trans hsched
        subst hi
        rw [hop] at hdec
        simp [ReadWriteWaitFree.Op.decision?] at hdec
  · rintro ⟨next, hms⟩
    rcases (execMicroStep_eq_decide_iff P inputs σ t i v next).mp hms with
      ⟨hact, _, hop⟩
    have hsched : originalSchedule P inputs σ k = i := hact
    refine ⟨hsched, ?_⟩
    simp only [hdec_eq, hsched, hop, ReadWriteWaitFree.Op.decision?]

theorem replay_execDecision_eq_some_iff (k : Nat) (v : V) :
    P.execDecision inputs (originalSchedule P inputs σ) k = some v ↔
    ∃ next,
      execMicroStep P inputs σ ((orderedOriginalEvents P inputs σ) k).time =
        .decide (originalSchedule P inputs σ k) v next := by
  have h := replay_decision_iff P inputs σ k (originalSchedule P inputs σ k) v
  simpa using h

/-- Every decision observed in a finite compiled prefix appears with the same owner and
value at some logical index in the infinite source replay. -/
theorem snapshot_decision_mem_imp_replay (bound : Nat) (i : Fin n) (v : V)
    (hmem : EmittedDecision.mk i v ∈ (execConfig P inputs σ bound).decisions) :
    ∃ k, originalSchedule P inputs σ k = i ∧
      P.execDecision inputs (originalSchedule P inputs σ) k = some v := by
  rcases (snapshot_decision_mem_iff_microStep P inputs σ i v bound).mp hmem with
    ⟨t, _, next, hms⟩
  have hOrig : (execMicroStep P inputs σ t).isOriginalStep = true := by
    rw [hms]
    rfl
  let e : OriginalEvent P inputs σ := ⟨t, hOrig⟩
  let k := (orderedOriginalEvents P inputs σ).symm e
  refine ⟨k, ?_⟩
  apply (replay_decision_iff P inputs σ k i v).mpr
  refine ⟨next, ?_⟩
  have he : (orderedOriginalEvents P inputs σ) k = e :=
    (orderedOriginalEvents P inputs σ).apply_symm_apply e
  rw [he]
  exact hms

/-- Every source decision at logical replay index `k` is emitted by the compiled snapshot
program in any compiled finite prefix covering its physical microstep time. -/
theorem replay_decision_imp_snapshot_mem (k : Nat) (i : Fin n) (v : V)
    (hact : originalSchedule P inputs σ k = i)
    (hdec : P.execDecision inputs (originalSchedule P inputs σ) k = some v) :
    EmittedDecision.mk i v ∈
      (execConfig P inputs σ (((orderedOriginalEvents P inputs σ) k).time + 1)).decisions := by
  rcases (replay_decision_iff P inputs σ k i v).mp ⟨hact, hdec⟩ with ⟨next, hms⟩
  exact (snapshot_decision_mem_iff_microStep P inputs σ i v _).mpr
    ⟨((orderedOriginalEvents P inputs σ) k).time, Nat.lt_succ_self _, next, hms⟩

end DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot

namespace DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot

open ReadWriteWaitFree (Schedule Cofinal)
open SnapshotToWeaklySynchronous (EmittedDecision)

variable {n : Nat} {Addr Val Local V : Type} [DecidableEq Addr]
variable (P : ReadWriteWaitFree.Program n Addr Val Local V)

/-! ### Prefix safety reduction and progress transfer -/

/-- Extending a finite compiled prefix by an infinite constant continuation on an existing
actor embeds every decision emitted in that finite prefix into an infinite source replay. -/
theorem compiled_prefix_decisions_in_replay
    (hn : 0 < n) (inputs : Fin n → V) (actors : List (Fin n)) :
    ∃ σ' : Schedule n,
      ∀ i v,
        EmittedDecision.mk i v ∈
          (SnapshotToWeaklySynchronous.snapshotRun (compileProgram P)
            (SnapshotToWeaklySynchronous.SnapshotConfig.init (compileProgram P) inputs)
            actors).decisions →
        ∃ r, σ' r = i ∧ P.execDecision inputs σ' r = some v := by
  let σ : Schedule n :=
    ReadWriteWaitFree.Schedule.prepend actors (ReadWriteWaitFree.Schedule.const ⟨0, hn⟩)
  refine ⟨originalSchedule P inputs σ, ?_⟩
  intro i v hmem
  have hrun :
      SnapshotToWeaklySynchronous.snapshotRun (compileProgram P)
        (SnapshotToWeaklySynchronous.SnapshotConfig.init (compileProgram P) inputs) actors =
      execConfig P inputs σ actors.length := by
    unfold execConfig
    dsimp only [σ]
    rw [ReadWriteWaitFree.Schedule.take_prepend_length]
  rw [hrun] at hmem
  exact snapshot_decision_mem_imp_replay P inputs σ actors.length i v hmem

/-- Safety transfer for any finite compiled prefix from a source decision-vector witness
whose values lie in a valid finite set of cardinality at most `k`. -/
theorem compiled_safety_of_decision_vector
    (hn : 0 < n) (k : Nat) (inputs : Fin n → V) (actors : List (Fin n))
    (hsafe : ∀ σ' : Schedule n,
      ∃ d : Fin n → V,
        (∃ values : Finset V, values.card ≤ k ∧
          (∀ v ∈ values, ∃ j, inputs j = v) ∧
          ∀ i, d i ∈ values) ∧
        ∀ r v, P.execDecision inputs σ' r = some v → d (σ' r) = v) :
    ∃ values : Finset V, values.card ≤ k ∧
      (∀ v ∈ values, ∃ j, inputs j = v) ∧
      ∀ i v,
        EmittedDecision.mk i v ∈
          (SnapshotToWeaklySynchronous.snapshotRun (compileProgram P)
            (SnapshotToWeaklySynchronous.SnapshotConfig.init (compileProgram P) inputs)
            actors).decisions →
        v ∈ values := by
  rcases compiled_prefix_decisions_in_replay P hn inputs actors with ⟨σ', hreplay⟩
  rcases hsafe σ' with ⟨d, ⟨values, hcard, hvalid, hmemd⟩, hdec⟩
  refine ⟨values, hcard, hvalid, ?_⟩
  intro i v hmem
  rcases hreplay i v hmem with ⟨r, hr_act, hr_dec⟩
  have hdv : d i = v := by
    rw [← hr_act]
    exact hdec r v hr_dec
  rw [← hdv]
  exact hmemd i

/-- Complete progress transfer from `ReadWriteSetAgreement.ScheduledSolution P hk` to the
compiled snapshot program `compileProgram P`. -/
theorem compiled_progress_of_scheduledSolution
    {k : Nat} {hk : 0 < k}
    (sol : ReadWriteSetAgreement.ScheduledSolution P hk) :
    ∀ (inputs : Fin n → V) (σ : Schedule n) (stopped : Finset (Fin n)),
      stopped.card ≤ k → (∀ i, i ∉ stopped → Cofinal σ i) →
      ∀ i, Cofinal σ i → ∃ r v,
        EmittedDecision.mk i v ∈
          (SnapshotToWeaklySynchronous.snapshotRun (compileProgram P)
            (SnapshotToWeaklySynchronous.SnapshotConfig.init (compileProgram P) inputs)
            (ReadWriteWaitFree.Schedule.take σ r)).decisions := by
  intro inputs σ stopped hcard hcof i hi
  have hcof' : ∀ j, j ∉ stopped → Cofinal (originalSchedule P inputs σ) j :=
    fun j hj => (originalSchedule_cofinal_iff P inputs σ j).mpr (hcof j hj)
  have hi' : Cofinal (originalSchedule P inputs σ) i :=
    (originalSchedule_cofinal_iff P inputs σ i).mpr hi
  rcases sol.progress inputs (originalSchedule P inputs σ) stopped hcard hcof' i hi' with
    ⟨r, hr_act, v, hr_dec⟩
  refine ⟨((orderedOriginalEvents P inputs σ) r).time + 1, v, ?_⟩
  exact replay_decision_imp_snapshot_mem P inputs σ r i v hr_act hr_dec

/-- Assembles `SnapshotToWeaklySynchronous.SnapshotSolution (compileProgram P) k` from
`ReadWriteSetAgreement.ScheduledSolution P hk` once the source `kAgreementMapping`
allowed-vector predicate is unpacked into its `k`-bounded valid range `values : Finset V`. -/
theorem compiled_snapshotSolution_of_decision_vectors
    {k : Nat} {hk : 0 < k} (hn : 0 < n)
    (sol : ReadWriteSetAgreement.ScheduledSolution P hk)
    (hsafe : ∀ (inputs : Fin n → V) (σ' : Schedule n),
      ∃ d : Fin n → V,
        (∃ values : Finset V, values.card ≤ k ∧
          (∀ v ∈ values, ∃ j, inputs j = v) ∧
          ∀ i, d i ∈ values) ∧
        ∀ r v, P.execDecision inputs σ' r = some v → d (σ' r) = v) :
    SnapshotToWeaklySynchronous.SnapshotSolution (compileProgram P) k :=
  { safety := fun inputs actors =>
      compiled_safety_of_decision_vector P hn k inputs actors (hsafe inputs)
    progress := compiled_progress_of_scheduledSolution P sol }

/-- The register compiler preserves the scheduled safety and progress contract. -/
theorem compiled_snapshotSolution
    {k : Nat} {hk : 0 < k} (hn : 0 < n)
    (sol : ReadWriteSetAgreement.ScheduledSolution P hk) :
    SnapshotToWeaklySynchronous.SnapshotSolution (compileProgram P) k := by
  refine compiled_snapshotSolution_of_decision_vectors P hn sol ?_
  intro inputs σ
  obtain ⟨d, allowed, decisions⟩ := sol.safety inputs σ
  obtain ⟨valid, few⟩ := allowed
  refine ⟨d, ⟨SetAgreement.vectorImage d, few, ?_, ?_⟩, decisions⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := SetAgreement.mem_vectorImage.mp hv
    obtain ⟨j, eq⟩ := valid i
    exact ⟨j, eq.symm⟩
  · intro i
    exact SetAgreement.mem_vectorImage.mpr ⟨i, rfl⟩

/-- Even a source no-op uses a scan and advances the compiled actor's local state. -/
theorem compileProgram_op_ne_noop (i : Fin n) (st : CompiledLocal n Addr Val Local) :
    (compileProgram P).op i st ≠ .noop := by
  change compileOp P i st ≠ .noop
  cases hp : st.pending with
  | some pw => simp [compileOp, hp]
  | none => cases hop : P.stepOp i st.localState <;> simp [compileOp, hp, hop]

end DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot

import DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound
import DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping

/-!
# Decision computability in a crash-prone asynchronous network

This reduction uses the separate-action FIFO execution model. Arguments about
the compiled program apply to arbitrary decision mappings over fixed input
ports, including runs in which a process stops after emitting its decision.
-/

namespace DistributedAlgorithms.IOA.AsyncDecisionComputability

open AsyncSetAgreementLowerBound
open SharedMemory.SetAgreement (DecisionMapping)
open SharedMemory.ReadWriteDecisionMapping
  (DiffersAtOne DiffersAtMostOne VectorGraphConnected)

variable {n : Nat} {M V State : Type}

/-- The observed partial decisions must extend to an allowed full output vector.
Progress is required only of correct processes in admissible executions. -/
structure Solves (D : DecisionMapping n V) (net : AsyncNetProtocol n M V State)
    (f : Nat) : Prop where
  safety : ∀ u exec, net.LegalExec u exec →
    ∃ y, D.allowed u y ∧ ∀ t i v, net.execDecisionAt u exec t = some (i, v) → y i = v
  progress : ∀ u exec, net.LegalExec u exec → AtMostKCrashes f exec →
    ProcessFair exec → net.DeliveryFair u exec →
    ∀ i, ¬ CrashedIn exec i → ∃ t v, net.execDecisionAt u exec t = some (i, v)

/-- Compile any one-crash FIFO decision task to atomic read/write memory.
The same allowed vector completes the observed decisions, with actor identities
unchanged. A cofinal actor stays correct in the fair network projection. -/
theorem compile_solves {D : DecisionMapping n V} {net : AsyncNetProtocol n M V State}
    (hn : 0 < n) (h : Solves D net 1) :
    SharedMemory.ReadWriteDecisionMapping.ScheduledSolution D (compileNetToRW net hn) := by
  constructor
  · intro u σ
    obtain ⟨exec, legal, obs⟩ := fifo_projection net hn u σ
    obtain ⟨y, allowed, decisions⟩ := h.safety u exec legal
    refine ⟨y, allowed, ?_⟩
    intro t v decision
    obtain ⟨k, hk⟩ := (obs (σ t) v).mp ⟨t, rfl, decision⟩
    exact decisions k (σ t) v hk
  · intro u σ stopped card cofinal i hi
    obtain ⟨exec, legal, crashes, fair, deliver, crash, obs⟩ :=
      fair_fifo_projection net hn u σ stopped card cofinal
    have correct : ¬ CrashedIn exec i := fun hc => (crash i).mp hc hi
    obtain ⟨t, v, ht⟩ := h.progress u exec legal crashes fair deliver i correct
    obtain ⟨r, hr, decision⟩ := (obs i v).mpr ⟨t, ht⟩
    exact ⟨r, hr, v, decision⟩

/-- Lynch §21.7's necessary condition in the separate-action FIFO model.
Both conclusions hold on a single nonempty submapping of the task. -/
theorem connected_submapping_of_one_crash_solution
    {D : DecisionMapping n V} {net : AsyncNetProtocol n M V State}
    (hn : 0 < n) (h : Solves D net 1) :
    ∃ D' : DecisionMapping n V,
      (∀ u y, D'.allowed u y → D.allowed u y) ∧
      (∀ u u', DiffersAtOne u u' →
        ∃ y y', D'.allowed u y ∧ D'.allowed u' y' ∧ DiffersAtMostOne y y') ∧
      (∀ u, VectorGraphConnected (D'.allowed u)) :=
  SharedMemory.ReadWriteDecisionMapping.scheduled_theorem_12_15 D _
    (compile_solves hn h)

/-! ## Atomic fan-out broadcast -/

/-- A broadcast emits one payload to every port in a single local step.
A later crash leaves the enqueued occurrences intact. -/
inductive BroadcastOp (M V State : Type)
  | broadcast (msg : M) (next : State)
  | decide (value : V) (next : State)
  | internal (next : State)

structure BroadcastProtocol (n : Nat) (M V State : Type) where
  initState : Fin n → V → State
  onRecv : Fin n → State → Fin n → M → State
  stepOp : Fin n → State → BroadcastOp M V State

/-- Atomic fan-out in the existing finite-batch network. The channel to
the sender itself uses the same delivery discipline as other channels. -/
def BroadcastProtocol.toFIFO (P : BroadcastProtocol n M V State) :
    AsyncNetProtocol n M V State where
  initState := P.initState
  onRecv := P.onRecv
  stepOp i state :=
    match P.stepOp i state with
    | .broadcast m next => .send ((List.finRange n).map fun j => (j, m)) next
    | .decide v next => .decide v next
    | .internal next => .send [] next

private theorem msgsFor_finRange (dst : Fin n) (m : M) :
    msgsFor dst ((List.finRange n).map fun j => (j, m)) = [m] := by
  unfold msgsFor
  rw [List.filterMap_map]
  change ((List.finRange n).filterMap fun j => if j = dst then some m else none) = [m]
  have singleton (l : List (Fin n)) (nd : l.Nodup) (mem : dst ∈ l) :
      (l.filterMap fun j => if j = dst then some m else none) = [m] := by
    induction l with
    | nil => simp at mem
    | cons j rest ih =>
      obtain ⟨fresh, ndRest⟩ := List.nodup_cons.mp nd
      by_cases same : j = dst
      · subst j
        have empty (k : Fin n) (hk : k ∈ rest) :
            (if k = dst then some m else none) = none := by
          by_cases eq : k = dst
          · subst k
            exact (fresh hk).elim
          · simp [eq]
        simp [List.filterMap_eq_nil_iff.mpr empty]
      · have inRest := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
        simpa [same] using ih ndRest inRest
  exact singleton _ (List.nodup_finRange n) (List.mem_finRange dst)

/-- Every broadcast appends exactly one occurrence to each receiver's queue. -/
theorem BroadcastProtocol.broadcast_queues (P : BroadcastProtocol n M V State)
    (c : NetConfig n M State) (src dst : Fin n) (m : M) (next : State)
    (alive : c.crashed src = false)
    (broadcast : P.stepOp src (c.locals src) = .broadcast m next) :
    ((P.toFIFO).stepConfig c (.proc src)).queues (src, dst) = c.queues (src, dst) ++ [m] := by
  simp [AsyncNetProtocol.stepConfig, BroadcastProtocol.toFIFO, alive, broadcast, msgsFor_finRange]

/-- Under full FIFO delivery fairness, every live atomic broadcast at step `t`
reaches the head of each destination queue at a strictly later delivery step `k`,
with `m` at the head of channel `(src, dst)` and delivery ordinal equal to
`deliveredCount exec src dst t` plus the pre-broadcast queue length. -/
theorem BroadcastProtocol.broadcast_eventually_delivered
    (P : BroadcastProtocol n M V State)
    (u : Fin n → V) (exec : Nat → NetStep n)
    (fair : P.toFIFO.DeliveryFair u exec)
    (t : Nat) (src : Fin n) (m : M) (next : State)
    (step : exec t = .proc src)
    (alive : (P.toFIFO.execConfig u exec t).crashed src = false)
    (broadcast : P.stepOp src ((P.toFIFO.execConfig u exec t).locals src) = .broadcast m next) :
    ∀ dst : Fin n,
      ∃ k : Nat,
        t < k ∧
        exec k = .deliver src dst ∧
        ((P.toFIFO.execConfig u exec k).queues (src, dst)).head? = some m ∧
        deliveredCount exec src dst k =
          deliveredCount exec src dst t +
            ((P.toFIFO.execConfig u exec t).queues (src, dst)).length := by
  intro dst
  have hq :
      (P.toFIFO.execConfig u exec (t + 1)).queues (src, dst) =
        (P.toFIFO.execConfig u exec t).queues (src, dst) ++ [m] := by
    change (P.toFIFO.stepConfig (P.toFIFO.execConfig u exec t) (exec t)).queues (src, dst) = _
    rw [step]
    exact P.broadcast_queues (P.toFIFO.execConfig u exec t) src dst m next alive broadcast
  have hp :
      ((P.toFIFO.execConfig u exec t).queues (src, dst)).length <
        ((P.toFIFO.execConfig u exec (t + 1)).queues (src, dst)).length := by
    rw [hq, List.length_append]
    exact Nat.lt_succ_self _
  have hat :
      ((P.toFIFO.execConfig u exec (t + 1)).queues (src, dst))[
        ((P.toFIFO.execConfig u exec t).queues (src, dst)).length]'hp = m := by
    have hget : ∀ (l₁ l₂ : List M) (h : l₁ = l₂) (i : Nat) (hi : i < l₁.length),
        l₁[i]'hi = l₂[i]'(h ▸ hi) := by
      intro _ _ h _ _
      cases h
      rfl
    have getElem_append_singleton (l : List M) (h : l.length < (l ++ [m]).length) :
        (l ++ [m])[l.length]'h = m := by
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih (Nat.lt_of_succ_lt_succ h)
    rw [hget _ _ hq _ hp]
    exact getElem_append_singleton _ _
  have hcount :
      deliveredCount exec src dst (t + 1) = deliveredCount exec src dst t := by
    simp [deliveredCount, step]
  obtain ⟨k, hk, hdeliver, hord, hhead⟩ :=
    fair src dst (t + 1) ((P.toFIFO.execConfig u exec t).queues (src, dst)).length hp
  exact ⟨k, hk, hdeliver, hat ▸ hhead, hcount ▸ hord⟩

/-- The computability condition applies to the atomic fan-out specialization,
with no separate bound on batch size beyond its fixed finite population. -/
theorem connected_submapping_of_broadcast_solution
    {D : DecisionMapping n V} {P : BroadcastProtocol n M V State}
    (hn : 0 < n) (h : Solves D P.toFIFO 1) :
    ∃ D' : DecisionMapping n V,
      (∀ u y, D'.allowed u y → D.allowed u y) ∧
      (∀ u u', DiffersAtOne u u' →
        ∃ y y', D'.allowed u y ∧ D'.allowed u' y' ∧ DiffersAtMostOne y y') ∧
      (∀ u, VectorGraphConnected (D'.allowed u)) :=
  connected_submapping_of_one_crash_solution hn h

end DistributedAlgorithms.IOA.AsyncDecisionComputability

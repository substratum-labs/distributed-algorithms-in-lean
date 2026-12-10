import DistributedAlgorithms.IOA.AsyncGHSTimeBound
import DistributedAlgorithms.IOA.AsyncGHSWireTimeBound
import DistributedAlgorithms.IOA.AsyncGHSFullMessageBoundGlobal
import DistributedAlgorithms.IOA.AsyncGHSLeaderElection

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph
open scoped NNReal

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

section TimedGlobal

variable [Countable Node] [Countable Port]
variable {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}

omit [Countable Node] [Countable Port] in
/-- Any packet currently buffered on wire `p` at state `n` was physically sent
in the prefix `[0, n)`, so `(wirePackets (r.stateAt n) p).length` is at most
`Nat.card (PhysicalPacketSends r n)`. -/
private theorem wire_length_le_physical_packet_sends
    (run : r.IsExecution (network W.toLinks)) (p : Port) (n : Nat) :
    (wirePackets (r.stateAt n) p).length ≤ Nat.card (PhysicalPacketSends r n) := by
  classical
  induction n with
  | zero =>
    have h0 : wirePackets (r.stateAt 0) p = [] := run.1 (.inr p)
    simp [h0]
  | succ k ih =>
    have : Fintype (PhysicalPacketSends r k) := by unfold PhysicalPacketSends; infer_instance
    have : Fintype (PhysicalPacketSends r (k + 1)) := by unfold PhysicalPacketSends; infer_instance
    have hSub : Nat.card (PhysicalPacketSends r k) ≤ Nat.card (PhysicalPacketSends r (k + 1)) := by
      let f : PhysicalPacketSends r k → PhysicalPacketSends r (k + 1) :=
        fun x => ⟨Fin.castSucc x.1, x.2⟩
      exact Nat.card_le_card_of_injective f (fun a b hab =>
        Subtype.ext (Fin.ext (congrArg (fun x => x.1.1) hab)))
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp only [Path.stateAt, hEv]
      rw [hEq]; exact ih.trans hSub
    | some ap =>
      rcases ap with ⟨act, t⟩
      have hPost : r.stateAt (k + 1) = t := by simp only [Path.stateAt, hEv]
      rw [hPost]
      have hPart : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
          (r.stateAt k (.inr p)) act (t (.inr p)) := (run.2 k act t hEv).2 (.inr p)
      unfold Participates at hPart; split at hPart
      · have hEq : wirePackets t p = wirePackets (r.stateAt k) p := hPart
        rw [hEq]; exact ih.trans hSub
      · cases act with
        | send q m =>
          by_cases hEqP : q = p
          · subst hEqP
            have hStep : wirePackets t q = wirePackets (r.stateAt k) q ++ [m] := by
              simpa [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single,
                SerialFIFO.channel] using hPart
            rw [hStep, List.length_append, List.length_singleton]
            let g : PhysicalPacketSends r k ⊕ Unit → PhysicalPacketSends r (k + 1)
              | .inl x => ⟨Fin.castSucc x.1, x.2⟩
              | .inr () => ⟨Fin.last k, q, m, t, hEv⟩
            have hInjG : Function.Injective g := by
              intro a b hab
              cases a with
              | inl x =>
                cases b with
                | inl y => exact congrArg Sum.inl (Subtype.ext (Fin.ext (congrArg (fun z => z.1.1) hab)))
                | inr _ =>
                  have hVal : x.1.val = k := congrArg (fun z => z.1.1) hab
                  omega
              | inr _ =>
                cases b with
                | inl y =>
                  have hVal : k = y.1.val := congrArg (fun z => z.1.1) hab
                  omega
                | inr _ => rfl
            have hCard := Nat.card_le_card_of_injective g hInjG
            rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hCard
            exact (Nat.add_le_add_right ih 1).trans hCard
          · exfalso
            simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single,
              SerialFIFO.channel, hEqP] at hPart
        | receive q m =>
          by_cases hEqP : q = p
          · subst hEqP
            have hStep : wirePackets (r.stateAt k) q = m :: wirePackets t q := by
              simpa [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single,
                SerialFIFO.channel] using hPart
            have hLen : (wirePackets t q).length ≤ (wirePackets (r.stateAt k) q).length := by
              rw [hStep]; simp
            exact hLen.trans (ih.trans hSub)
          · exfalso
            simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single,
              SerialFIFO.channel, hEqP] at hPart
        | internal _ _ | invoke _ _ | respond _ _ | stop _ =>
          exfalso
          simp [LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single,
            SerialFIFO.channel] at hPart

/-- **Global wire queue bound**: in any live non-halted fair execution of GHS on
a finite graph with distinct edge weights and unique oriented ports, every
directed wire FIFO length at every step `n` is uniformly bounded by the global
§15.5.6 message bound `5 * (N * ⌊log₂ N⌋) + N + 2 * (N - 1) + 2 * |Port|`. -/
theorem ghs_wire_length_le_message_bound_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (noHalt : ∀ j i, (r.stateAt j (.inl i)).phase ≠ .halted)
    (p : Port) (n : Nat) :
    (wirePackets (r.stateAt n) p).length ≤
      5 * (Fintype.card Node * Nat.log 2 (Fintype.card Node)) +
      Fintype.card Node + 2 * (Fintype.card Node - 1) + 2 * Fintype.card Port :=
  (wire_length_le_physical_packet_sends fair.1 p n).trans
    (physical_packets_le_five_n_log_n_of_no_halt_global fair minimum distinct onePort live noHalt n)

/-- **Uniform static single-hop send-and-deliver deadline**: eliminates the
dynamic `(wirePackets (r.stateAt j1) p).length` factor from
`ghs_head_send_and_deliver_deadline` via the preceding GHS lemma (`5N log N + 2|E|`), bounding
every outbox-head transmission and FIFO wire delivery by
`time n + ell.val + (M + 1) • d.val`. -/
theorem ghs_uniform_hop_send_and_deliver_deadline_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (noHalt : ∀ j i, (r.stateAt j (.inl i)).phase ≠ .halted)
    {n : Nat} {p : Port} {packet : Packet} {tail} {ell d : Duration}
    (sendCap : bound (sendTask W.toLinks p) = some ell)
    (wireCap : bound (wireDeliveryTask W.toLinks p) = some d)
    (head : (r.stateAt n (.inl (W.source p))).outbox = (p, packet) :: tail) :
    let M := 5 * (Fintype.card Node * Nat.log 2 (Fintype.card Node)) +
      Fintype.card Node + 2 * (Fintype.card Node - 1) + 2 * Fintype.card Port
    ∃ j1 ≥ n, ∃ t1, r.events.get? j1 = some (.send p packet, t1) ∧
      time (j1 + 1) ≤ time n + ell.val ∧
      ∃ j2 > j1, ∃ t2, r.events.get? j2 = some (.receive p packet, t2) ∧
        time (j2 + 1) ≤ time n + ell.val + (M + 1) • d.val := by
  dsimp only
  obtain ⟨j1, nj1, t1, ev1, due1, j2, j12, t2, ev2, due2⟩ :=
    ghs_head_send_and_deliver_deadline fair.1 clock sendCap wireCap
      (fun k _ => live k (W.source p)) head
  have hLen := ghs_wire_length_le_message_bound_global fair minimum distinct onePort live noHalt p j1
  refine ⟨j1, nj1, t1, ev1, due1, j2, j12, t2, ev2, ?_⟩
  exact due2.trans (add_le_add le_rfl (nsmul_le_nsmul_left zero_le (Nat.add_le_add_right hLen 1)))

omit [Countable Node] [Countable Port] in
/-- **Global MST & unique core-leader elapsed-time bound**: discharges
`BranchGraph` acyclicity unconditionally via the preceding GHS lemma (`branch_graph_le_mst_global`)
and upgrades `ghs_spanning_elapsed_bound` to exact MST agreement
`CompletedJoinGraph W r m = T` and unique core-edge leader election within
`time 0 + (Nat.log 2 (Fintype.card Node) + 1) • stepCap` under any per-level
latency bound `levelStep`. -/
theorem ghs_mst_and_core_leader_elapsed_bound_global
    [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (uid : Node → Nat) (uidInj : Function.Injective uid)
    (stepCap : ℝ≥0)
    (levelStep : ∀ l m,
      (∀ x, l ≤ completedLevels W r m x) →
      (CompletedJoinGraph W r m).Preconnected ∨
        ∃ m' ≥ m, time m' ≤ time m + stepCap ∧
          ((CompletedJoinGraph W r m').Preconnected ∨
            ∀ x, l + 1 ≤ completedLevels W r m' x)) :
    ∃ m, CompletedJoinGraph W r m = T ∧
      time m ≤ time 0 + (Nat.log 2 (Fintype.card Node) + 1) • stepCap ∧
      ∀ x0, 0 < completedLevels W r m x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r m x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r m x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  have hForest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic :=
    fun n => minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort n)
  obtain ⟨m, hSpan, hTime⟩ :=
    ghs_spanning_elapsed_bound (W := W) (r := r) (time := time) run hForest stepCap levelStep
  have hIncl : BranchGraph W (r.stateAt m) ≤ T :=
    branch_graph_le_mst_global run minimum distinct onePort m
  have hEqT : CompletedJoinGraph W r m = T :=
    completed_join_graph_eq_mst_of_spanning run minimum hIncl hSpan
  refine ⟨m, hEqT, hTime, fun x0 hPos => ?_⟩
  exact (spanning_mst_elects_unique_core_leader run uidInj minimum hIncl hSpan hPos).2

end TimedGlobal


end DistributedAlgorithms.GHS.Protocol


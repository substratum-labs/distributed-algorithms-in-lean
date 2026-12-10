import DistributedAlgorithms.IOA.AsyncGHSFairMinimumFrontier
import DistributedAlgorithms.IOA.AsyncGHSFullMessageBound

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem unbounded_changeRoot_has_strict_seq
    {p : Port} (unbounded : UnboundedChangeRootOn r p) :
    ∃ seq : Nat → Nat, StrictMono seq ∧
      ∀ k : Nat, ∃ t, r.events.get? (seq k) = some (.send p .changeRoot,t) := by
  classical
  let step (b : Nat) : Nat := (unbounded b).choose
  have stepGe (b : Nat) : b ≤ step b := (unbounded b).choose_spec.1
  have stepEv (b : Nat) : ∃ t, r.events.get? (step b) = some (.send p .changeRoot,t) :=
    (unbounded b).choose_spec.2
  let seq : Nat → Nat := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  have stepLt : ∀ k, seq k < seq (k + 1) := fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (seq k)) (stepGe (seq k + 1))
  refine ⟨seq, strictMono_nat_of_lt_succ stepLt, ?_⟩
  intro k
  cases k with
  | zero => exact stepEv 0
  | succ k' => exact stepEv (seq k' + 1)

/-- Rules out `UnboundedChangeRootOn r p` whenever `BranchGraph` stays acyclic,
installed levels are bounded by `completedLevels`, and each node sends at most
one `ChangeRoot` per distinct installed level (`0 .. Nat.log 2 N`). -/
theorem not_unbounded_changeRoot_of_one_per_level [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    (upper : ∀ n x, (r.stateAt n (.inl x)).level ≤ completedLevels W r n x)
    (onePerLevel : ∀ a b, a < b → ∀ p q t u,
      W.source p = W.source q →
      r.events.get? a = some (.send p .changeRoot,t) →
      r.events.get? b = some (.send q .changeRoot,u) →
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level)
    {p : Port} :
    ¬ UnboundedChangeRootOn r p := by
  intro unbounded
  let L := Nat.log 2 (Fintype.card Node)
  obtain ⟨seq,mono,sends⟩ := unbounded_changeRoot_has_strict_seq unbounded
  let levelOf (idx : Fin (L + 2)) : Fin (L + 1) :=
    ⟨(r.stateAt (seq idx.val) (.inl (W.source p))).level, by
      have hLe := installed_level_le_log2_card run (seq idx.val) (forest (seq idx.val))
        (upper (seq idx.val) (W.source p))
      omega⟩
  have inj : Function.Injective levelOf := by
    intro a b eq
    have sameLev : (r.stateAt (seq a.val) (.inl (W.source p))).level =
        (r.stateAt (seq b.val) (.inl (W.source p))).level :=
      congrArg Fin.val eq
    obtain ⟨tA,evA⟩ := sends a.val
    obtain ⟨tB,evB⟩ := sends b.val
    rcases lt_trichotomy a.val b.val with lt | eqIdx | gt
    · have strict := onePerLevel (seq a.val) (seq b.val) (mono lt) p p tA tB rfl evA evB
      omega
    · exact Fin.ext eqIdx
    · have strict := onePerLevel (seq b.val) (seq a.val) (mono gt) p p tB tA rfl evB evA
      omega
  have cardLe := Fintype.card_le_of_injective levelOf inj
  simp only [Fintype.card_fin] at cardLe
  omega

section Fair

variable [Countable Node] [Countable Port]

/-- Eliminates the reciprocal `ChangeRoot` loop disjunct from
`fair_execution_connected_or_minimum_quiet_frontier_or_reciprocal` whenever
each node sends at most one `ChangeRoot` per distinct installed level: a
certified, woken, eventually-aligned fair connected execution with no
premature halt either reaches a spanning `CompletedJoinGraph` or enters a
quiet aligned state with a minimum-level component that has a `Basic` exit
and no outgoing `Branch` marks. -/
theorem fair_execution_connected_or_minimum_quiet_frontier
    [Fintype Node] [Finite Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k, BoundaryCertificate W r k)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    (alignedEventually : ∃ a, ∀ k ≥ a, ∀ i,
      (r.stateAt k (.inl i)).level = completedLevels W r k i)
    (haltImpliesConnected : ∀ k i, (r.stateAt k (.inl i)).phase = .halted →
      (CompletedJoinGraph W r k).Preconnected)
    (oneChangeRootPerLevel : ∀ a b, a < b → ∀ p q t u,
      W.source p = W.source q →
      r.events.get? a = some (.send p .changeRoot,t) →
      r.events.get? b = some (.send q .changeRoot,u) →
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level) :
    (∃ k, (CompletedJoinGraph W r k).Preconnected) ∨
      ∃ n i e,
        (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m,t)) ∧
        (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m,t)) ∧
        (∀ x p m, (p,m) ∈ (r.stateAt n (.inl x)).inbox →
          DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m) ∧
        (∀ x, (r.stateAt n (.inl x)).level = completedLevels W r n x) ∧
        (∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level) ∧
        (¬ ∃ p, (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
          ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
          HasBranch (r.stateAt n) (W.source p) p) ∧
        (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
        (r.stateAt n (.inl (W.source e))).status e = .basic := by
  rcases fair_execution_connected_or_minimum_quiet_frontier_or_reciprocal
      fair networkConnected distinct onePort live certified woken alignedEventually
      haltImpliesConnected with
    connected | ⟨_,p,_,unbounded,_⟩ | quiet
  · exact Or.inl connected
  · obtain ⟨T,minimum⟩ := GHS.exists_minimum_tree networkConnected W.edgeWeight
    have forest k : (BranchGraph W (r.stateAt k)).IsAcyclic :=
      minimum.1.2.isAcyclic.anti (branch_graph_le_minimum_tree_of_certified_staging fair.1 minimum distinct
        (fun j _ e tag action state event absent queued missing =>
          ((certified j).staging e tag ⟨action,state,event,absent,queued,missing⟩).1))
    exact (not_unbounded_changeRoot_of_one_per_level fair.1 forest
      (fun n x => (certified n).upper x) oneChangeRootPerLevel unbounded).elim
  · exact Or.inr quiet

end Fair


end DistributedAlgorithms.GHS.Protocol


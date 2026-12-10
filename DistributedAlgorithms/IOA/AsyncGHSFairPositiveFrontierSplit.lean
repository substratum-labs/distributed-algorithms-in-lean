import DistributedAlgorithms.IOA.AsyncGHSFairPositiveFrontier
import DistributedAlgorithms.IOA.AsyncGHSQuietMinimumSearch

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

section Fair

variable [Countable Node] [Countable Port]

/-- Splits the positive-level quiet minimum frontier of
`fair_execution_connected_or_positive_quiet_frontier` into three sharp
residual cases:
1. a prior local level drop `LevelDropsBetween r x 0 n`;
2. an epoch obstruction (`parent = some p` or a late installation on either
   endpoint of an undebited searching `Initiate` inside `i`'s component)
   via `quiet_minimum_component_search_requires_epoch_obstruction`;
3. an all-settled positive-level minimum component
   (`∀ x, Reachable i x → phase = .settled`) with a `.basic` exit `e`. -/
theorem fair_execution_connected_or_split_positive_quiet_frontier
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
        (∀ x, (r.stateAt n (.inl x)).phase ≠ .asleep) ∧
        (∀ x p m, (p,m) ∈ (r.stateAt n (.inl x)).inbox →
          DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m) ∧
        (∀ x, (r.stateAt n (.inl x)).level = completedLevels W r n x) ∧
        (∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level) ∧
        0 < (r.stateAt n (.inl i)).level ∧
        (∃ core birth, LogicalParticipationCore W r n i core birth) ∧
        (¬ ∃ p, (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
          ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
          HasBranch (r.stateAt n) (W.source p) p) ∧
        (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
        (r.stateAt n (.inl (W.source e))).status e = .basic ∧
        ((∃ x, LevelDropsBetween r x 0 n) ∨
          (∃ p a d j l f t v labels,
            (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
            (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
            (r.stateAt n (.inl (W.source p))).phase = .searching ∧ a < d ∧ d < j ∧ j < n ∧
            r.events.get? a = some (.send p (.initiate l f .searching),t) ∧
            WireOccurrenceMatch r p a d ∧
            r.events.get? j = some (.internal (W.target p) (),v) ∧
            inboxOccurrences W.toLinks r (W.target p) j =
              (d,W.reverse p,.initiate l f .searching) :: labels ∧
            (∀ h < n, ∀ (debit : ReportDebitOccurrence W.toLinks r (W.source p) h)
              (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a) ∧
            ((r.stateAt a (.inl (W.source p))).parent = some p ∨
              (∃ h, a ≤ h ∧ h < n ∧ ∃ q, InstallsOn r (W.source p) h q) ∨
              (∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.target p) h q))) ∨
          (∀ x, (CompletedJoinGraph W r n).Reachable i x →
            (r.stateAt n (.inl x)).phase = .settled)) := by
  by_cases connected : ∃ k, (CompletedJoinGraph W r k).Preconnected
  · exact Or.inl connected
  rcases fair_execution_connected_or_positive_quiet_frontier fair networkConnected distinct onePort
      live certified woken alignedEventually haltImpliesConnected oneChangeRootPerLevel with
    conn | ⟨n,i,e,noSend,noRecv,awakeN,deferred,aligned,minimal,posLev,hasCore,unmarked,
      inside,outside,basic⟩
  · exact Or.inl conn
  refine Or.inr ⟨n,i,e,noSend,noRecv,awakeN,deferred,aligned,minimal,posLev,hasCore,unmarked,
    inside,outside,basic,?_⟩
  by_cases hasDrop : ∃ x, LevelDropsBetween r x 0 n
  · exact Or.inl hasDrop
  push Not at hasDrop
  by_cases hasSearcher : ∃ x, (CompletedJoinGraph W r n).Reachable i x ∧
      (r.stateAt n (.inl x)).phase = .searching
  · obtain ⟨T,minimum⟩ := GHS.exists_minimum_tree networkConnected W.edgeWeight
    have forestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
      minimum.1.2.isAcyclic.anti (branch_graph_le_minimum_tree_of_certified_staging fair.1 minimum distinct
        (fun j _ e' tag action state event absent queued missing =>
          ((certified j).staging e' tag ⟨action,state,event,absent,queued,missing⟩).1))
    exact Or.inr (Or.inl (quiet_minimum_component_search_requires_epoch_obstruction fair distinct onePort
      noRecv noSend live (fun k _ => certified k) forestN hasDrop aligned deferred minimal hasSearcher))
  · push Not at hasSearcher
    refine Or.inr (Or.inr fun x reach => ?_)
    have notAsleep := awakeN x
    have notSearching := hasSearcher x reach
    have notHalted : (r.stateAt n (.inl x)).phase ≠ .halted :=
      fun halted => connected ⟨n, haltImpliesConnected n x halted⟩
    cases h : (r.stateAt n (.inl x)).phase with
    | asleep => exact (notAsleep h).elim
    | searching => exact (notSearching h).elim
    | settled => rfl
    | halted => exact (notHalted h).elim

end Fair


end DistributedAlgorithms.GHS.Protocol


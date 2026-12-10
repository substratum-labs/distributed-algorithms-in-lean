import DistributedAlgorithms.IOA.AsyncGHSFairPositiveFrontierSplit
import DistributedAlgorithms.IOA.AsyncGHSSettledQuietCoreBridge
import DistributedAlgorithms.IOA.AsyncGHSCoreReportOutcome

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Combines `fair_execution_connected_or_split_positive_quiet_frontier`,
`settled_quiet_core_birth_has_report_or_reinstall`,
`quiet_nonsearching_report_serviced`,
`parent_report_service_halts_or_sends_followBest`, and `halted_phase_persists`
to refine the all-settled positive-level quiet minimum frontier.

In the all-settled branch, the core birth's physical `.searching` `Initiate`
installs at `W.source core` at `j < n`. Either `W.source core` undergoes a
strictly later `Initiate` installation `h` (`j < h < n`), or `W.source core`
stays steady (`NoInstallation` after `j`) and sends a physical `Report w` on
`core` at `s < n` that is delivered and serviced non-deferringly at
`W.target core` at `j' < n`:
- the halt outcome (`w = none ∧ bestWeight = none`) is **impossible**
  (contradicts `allSettled` via `halted_phase_persists`),
- leaving only: (a) non-parent debit at `W.target core`, (b) winning parent
  report (`WinningParentReportAt`) with a physical `.changeRoot`/`.connect`
  send before `n`, or (c) non-winning parent report (`improves = false`) where
  at least one of `w` or `bestWeight` is finite (`∃ wt, w = some wt ∨ bestWeight = some wt`). -/
theorem fair_execution_connected_or_refined_quiet_frontier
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
            (r.stateAt n (.inl (W.source p))).phase = .searching ∧
            a < d ∧ d < j ∧ j < n ∧
            r.events.get? a = some (.send p (.initiate l f .searching),t) ∧
            WireOccurrenceMatch r p a d ∧
            r.events.get? j = some (.internal (W.target p) (),v) ∧
            inboxOccurrences W.toLinks r (W.target p) j =
              (d,W.reverse p,.initiate l f .searching) :: labels ∧
            (∀ h < n, ∀ debit : ReportDebitOccurrence W.toLinks r (W.source p) h,
              ∀ epoch : DebitRequestEpoch debit, epoch.requestSend ≠ a) ∧
            ((r.stateAt a (.inl (W.source p))).parent = some p ∨
              (∃ h, a ≤ h ∧ h < n ∧ ∃ q, InstallsOn r (W.source p) h q) ∨
              (∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.target p) h q))) ∨
          (∃ core birth, LogicalParticipationCore W r n i core birth ∧
            (∀ x, (CompletedJoinGraph W r n).Reachable i x →
              (r.stateAt n (.inl x)).phase = .settled) ∧
            ∃ a d j tx rx v tail,
              let announced := (r.stateAt birth (.inl (W.target core))).level + 1
              birth < a ∧ a < d ∧ d < j ∧ j < n ∧
              r.events.get? a =
                some (.send (W.reverse core) (.initiate announced (W.weight core) .searching),tx) ∧
              r.events.get? d =
                some (.receive (W.reverse core) (.initiate announced (W.weight core) .searching),rx) ∧
              WireOccurrenceMatch r (W.reverse core) a d ∧
              r.events.get? j = some (.internal (W.source core) (),v) ∧
              (r.stateAt j (.inl (W.source core))).inbox =
                (core,.initiate announced (W.weight core) .searching) :: tail ∧
              ((∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.source core) h q) ∨
               (NoInstallation r (W.source core) (j+1) n ∧
                ∃ s d' j' w z rx' u' tail',
                  j < s ∧ s < d' ∧ d' < j' ∧ j' < n ∧
                  r.events.get? s = some (.send core (.report w),z) ∧
                  r.events.get? d' = some (.receive core (.report w),rx') ∧
                  r.events.get? j' = some (.internal (W.target core) (),u') ∧
                  (r.stateAt j' (.inl (W.target core))).inbox =
                    (W.reverse core,.report w) :: tail' ∧
                  ((r.stateAt j' (.inl (W.target core))).parent ≠ some (W.reverse core) ∨
                   ((r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core) ∧
                    (r.stateAt j' (.inl (W.target core))).phase ≠ .searching ∧
                    ((WinningParentReportAt r (W.target core) j' ∧
                        ∃ s' < n, j' < s' ∧ ∃ p' z',
                          r.events.get? s' = some (.send p' .changeRoot,z') ∨
                          ∃ l', r.events.get? s' = some (.send p' (.connect l'),z')) ∨
                     (improves (r.stateAt j' (.inl (W.target core))).bestWeight w = false ∧
                      ∃ wt, w = some wt ∨
                        (r.stateAt j' (.inl (W.target core))).bestWeight = some wt)))))))) := by
  rcases fair_execution_connected_or_split_positive_quiet_frontier fair networkConnected distinct onePort
      live certified woken alignedEventually haltImpliesConnected oneChangeRootPerLevel with
    conn | ⟨n,i,e,noSend,noRecv,awakeN,deferred,aligned,minimal,posLev,⟨core,birth,coreWitness⟩,
      unmarked,inside,outside,basic,branch⟩
  · exact Or.inl conn
  refine Or.inr ⟨n,i,e,noSend,noRecv,awakeN,deferred,aligned,minimal,posLev,
    unmarked,inside,outside,basic,?_⟩
  rcases branch with drop | searchObs | allSettled
  · exact Or.inl drop
  · exact Or.inr (Or.inl searchObs)
  · obtain ⟨T,minimum⟩ := GHS.exists_minimum_tree networkConnected W.edgeWeight
    have forestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
      minimum.1.2.isAcyclic.anti (branch_graph_le_minimum_tree_of_certified_staging fair.1 minimum distinct
        (fun j _ e' tag action state event absent queued missing =>
          ((certified j).staging e' tag ⟨action,state,event,absent,queued,missing⟩).1))
    obtain ⟨_,_,a,d,j,tx,rx,v,tail,ba,ad,dj,jn,evA,evD,wm,evJ,headJ,repOrReinst⟩ :=
      settled_quiet_core_birth_has_report_or_reinstall fair distinct onePort
        noSend noRecv live (fun k _ => certified k) forestN deferred coreWitness allSettled
    refine Or.inr (Or.inr ⟨core,birth,coreWitness,allSettled,
      a,d,j,tx,rx,v,tail,ba,ad,dj,jn,evA,evD,wm,evJ,headJ,?_⟩)
    rcases repOrReinst with ⟨steady,s,sn,js,w,z,sentRep⟩ | lateReinst
    · refine Or.inr ⟨steady,?_⟩
      have reachTgt : (CompletedJoinGraph W r n).Reachable i (W.target core) :=
        coreWitness.attached.trans (coreWitness.origin.edge_after coreWitness.earlier).reachable
      have settledTgt : (r.stateAt n (.inl (W.target core))).phase = .settled :=
        allSettled (W.target core) reachTgt
      have notSearchTgt : (r.stateAt n (.inl (W.target core))).phase ≠ .searching := by
        rw [settledTgt]; decide
      obtain ⟨d',j',rx',u',tail',sd',d'j',j'n,evD',evJ',headJ',nonDefer⟩ :=
        quiet_nonsearching_report_serviced fair noRecv deferred notSearchTgt sentRep
      refine ⟨s,d',j',w,z,rx',u',tail',js,sd',d'j',j'n,sentRep,evD',evJ',headJ',?_⟩
      by_cases parEq : (r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core)
      · have notSearchJ' : (r.stateAt j' (.inl (W.target core))).phase ≠ .searching :=
          nonDefer.resolve_left (not_not.mpr parEq)
        refine Or.inr ⟨parEq,notSearchJ',?_⟩
        obtain ⟨onImp,onNone⟩ :=
          parent_report_service_halts_or_sends_followBest fair noSend live evJ' headJ' parEq notSearchJ'
        cases imp : improves (r.stateAt j' (.inl (W.target core))).bestWeight w with
        | true => exact Or.inl (onImp imp)
        | false =>
          refine Or.inr ⟨rfl,?_⟩
          cases hw : w with
          | some wt => exact ⟨wt,Or.inl rfl⟩
          | none =>
            cases hbw : (r.stateAt j' (.inl (W.target core))).bestWeight with
            | some wt => exact ⟨wt,Or.inr rfl⟩
            | none =>
              have haltedJ' := onNone ⟨hw,hbw⟩
              have haltedN := halted_phase_persists fair.1 (Nat.succ_le_of_lt j'n) haltedJ'
              rw [settledTgt] at haltedN
              contradiction
      · exact Or.inl parEq
    · exact Or.inl lateReinst


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSSettledQuietParentForced

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Master V2 refinement of the positive-level quiet minimum frontier,
plugging `settled_quiet_core_birth_forces_parent_report_or_reinstall`,
`parent_report_service_halts_or_sends_followBest`, `halted_phase_persists`,
and `quiet_post_birth_winning_parent_report_has_strict_rank_join_or_obstruction`
into `fair_execution_connected_or_split_positive_quiet_frontier`.

In the all-settled branch, **both** the halt outcome (`w = none ∧ bestWeight = none`)
and the non-parent debit outcome (`parent ≠ some (W.reverse core)`) are
unconditionally eliminated, leaving only:
1. a strictly later `Initiate` installation `h` (`j < h < n`) on `W.source core`, or
2. `NoInstallation` on `W.source core` and a non-deferring **parent** `Report w`
   service at `j'` (`parent = some (W.reverse core)`, `phase ≠ .searching`) on
   `W.target core`, which either:
   - wins (`improves = true`), yielding a strictly unequal-rank fresh
     `JoinCompletedAt` (`j' ≤ r1 < n`) inside `i`'s component or a
     `bestHop = none` / `.rejected` obstruction, or
   - does not win (`improves = false`) with at least one finite weight
     (`∃ wt, w = some wt ∨ bestWeight = some wt`). -/
theorem fair_execution_connected_or_settled_quiet_master_v2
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
            ∃ a d j tx rx v ltail,
              let announced := (r.stateAt birth (.inl (W.target core))).level + 1
              birth < a ∧ a < d ∧ d < j ∧ j < n ∧
              r.events.get? a =
                some (.send (W.reverse core) (.initiate announced (W.weight core) .searching),tx) ∧
              r.events.get? d =
                some (.receive (W.reverse core) (.initiate announced (W.weight core) .searching),rx) ∧
              WireOccurrenceMatch r (W.reverse core) a d ∧
              r.events.get? j = some (.internal (W.source core) (),v) ∧
              inboxOccurrences W.toLinks r (W.source core) j =
                (d,core,.initiate announced (W.weight core) .searching) :: ltail ∧
              ((∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.source core) h q) ∨
               (NoInstallation r (W.source core) (j + 1) n ∧
                ∃ s d' j' w z rx' u' tail',
                  j < s ∧ s < d' ∧ d' < j' ∧ j' < n ∧
                  r.events.get? s = some (.send core (.report w),z) ∧
                  r.events.get? d' = some (.receive core (.report w),rx') ∧
                  r.events.get? j' = some (.internal (W.target core) (),u') ∧
                  (r.stateAt j' (.inl (W.target core))).inbox =
                    (W.reverse core,.report w) :: tail' ∧
                  (r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core) ∧
                  (r.stateAt j' (.inl (W.target core))).phase ≠ .searching ∧
                  (((∃ r1 e', j' ≤ r1 ∧ r1 < n ∧
                      JoinCompletedAt W.toLinks r e' r1 ∧
                      ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e') ∧
                      (CompletedJoinGraph W r n).Reachable i (W.source e') ∧
                      (CompletedJoinGraph W r n).Reachable i (W.target e') ∧
                      ((completedLevels W r r1 (W.source e') = completedLevels W r n i ∧
                        completedLevels W r r1 (W.target e') < completedLevels W r n i) ∨
                       (completedLevels W r r1 (W.target e') = completedLevels W r n i ∧
                        completedLevels W r r1 (W.source e') < completedLevels W r n i))) ∨
                    (∃ p' j'' u'' tail'', j' < j'' ∧ j'' < n ∧
                      r.events.get? j'' = some (.internal (W.target p') (),u'') ∧
                      (r.stateAt j'' (.inl (W.target p'))).inbox =
                        (W.reverse p',.changeRoot) :: tail'' ∧
                      (r.stateAt j'' (.inl (W.target p'))).bestHop = none ∧
                      (CompletedJoinGraph W r n).Reachable i (W.target p')) ∨
                    (∃ x j'' q u'', j' ≤ j'' ∧ j'' < n ∧
                      r.events.get? j'' = some (.internal x (),u'') ∧
                      (r.stateAt j'' (.inl x)).bestHop = some q ∧
                      (r.stateAt j'' (.inl x)).status q = .rejected ∧
                      (CompletedJoinGraph W r n).Reachable i x)) ∨
                   (improves (r.stateAt j' (.inl (W.target core))).bestWeight w = false ∧
                    ∃ wt, w = some wt ∨
                      (r.stateAt j' (.inl (W.target core))).bestWeight = some wt)))))) := by
  rcases fair_execution_connected_or_split_positive_quiet_frontier fair networkConnected distinct onePort
      live certified woken alignedEventually haltImpliesConnected oneChangeRootPerLevel with
    conn | ⟨n,i,e,noSend,noRecv,awakeN,deferred,aligned,minimal,posLev,⟨core,birth,cw⟩,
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
        (fun k _ e' tag action state event absent queued missing =>
          ((certified k).staging e' tag ⟨action,state,event,absent,queued,missing⟩).1))
    obtain ⟨a,d,j,tx,rx,v,ltail,ba,ad,dj,jn,evA,evD,wm,evJ,headOccJ,reinstOrParent⟩ :=
      settled_quiet_core_birth_forces_parent_report_or_reinstall fair distinct onePort
        noSend noRecv live (fun k _ => certified k) forestN deferred cw allSettled
    refine Or.inr (Or.inr ⟨core,birth,cw,allSettled,
      a,d,j,tx,rx,v,ltail,ba,ad,dj,jn,evA,evD,wm,evJ,headOccJ,?_⟩)
    rcases reinstOrParent with lateReinst | ⟨steady,s,d',j',w,z,rx',u',tail',
        js,sd',d'j',j'n,sentRep,evD',evJ',headJ',parEq,notSearch⟩
    · exact Or.inl lateReinst
    · refine Or.inr ⟨steady,s,d',j',w,z,rx',u',tail',js,sd',d'j',j'n,sentRep,evD',evJ',headJ',
        parEq,notSearch,?_⟩
      have reachTgt : (CompletedJoinGraph W r n).Reachable i (W.target core) :=
        cw.attached.trans (cw.origin.edge_after cw.earlier).reachable
      have settledTgt : (r.stateAt n (.inl (W.target core))).phase = .settled :=
        allSettled (W.target core) reachTgt
      have birthLtJ' : birth < j' :=
        ((((ba.trans ad).trans dj).trans js).trans sd').trans d'j'
      cases imp : improves (r.stateAt j' (.inl (W.target core))).bestWeight w with
      | true =>
        exact Or.inl (quiet_post_birth_winning_parent_report_has_strict_rank_join_or_obstruction
          fair onePort cw noSend noRecv live deferred unmarked forestN
          reachTgt birthLtJ' j'n evJ' headJ' parEq notSearch imp)
      | false =>
        refine Or.inr ⟨rfl,?_⟩
        cases hw : w with
        | some wt => exact ⟨wt,Or.inl rfl⟩
        | none =>
          cases hbw : (r.stateAt j' (.inl (W.target core))).bestWeight with
          | some wt => exact ⟨wt,Or.inr rfl⟩
          | none =>
            have haltedJ' := (parent_report_service_halts_or_sends_followBest fair noSend live
              evJ' headJ' parEq notSearch).2 ⟨hw,hbw⟩
            have haltedN := halted_phase_persists fair.1 (Nat.succ_le_of_lt j'n) haltedJ'
            rw [settledTgt] at haltedN
            contradiction


end DistributedAlgorithms.GHS.Protocol


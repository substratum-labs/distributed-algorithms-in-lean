import DistributedAlgorithms.IOA.AsyncGHSSettledQuietOutcome
import DistributedAlgorithms.IOA.AsyncGHSSettledQuietFollowBestWired

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Plugs `quiet_post_birth_winning_parent_report_has_strict_rank_join_or_obstruction`
into `fair_execution_connected_or_refined_quiet_frontier`: on the all-settled
positive-level quiet minimum frontier, the winning-parent-report arm
(`improves bestWeight w = true`) no longer stops at a `.changeRoot`/`.connect`
send, but collapses completely into either:
- a **strictly unequal-rank fresh `JoinCompletedAt`** (`j' ≤ r1 < n`) inside
  `i`'s `CompletedJoinGraph W r n` component (one endpoint at
  `completedLevels W r n i`, the other strictly below it),
- a `.changeRoot` service inside `i`'s component with `bestHop = none`, or
- an internal service inside `i`'s component with
  `bestHop = some q ∧ status q = .rejected`. -/
theorem fair_execution_connected_or_settled_quiet_master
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
                        (r.stateAt j' (.inl (W.target core))).bestWeight = some wt)))))))) := by
  rcases fair_execution_connected_or_refined_quiet_frontier fair networkConnected distinct onePort
      live certified woken alignedEventually haltImpliesConnected oneChangeRootPerLevel with
    conn | ⟨n,i,e,noSend,noRecv,awakeN,deferred,aligned,minimal,posLev,
      unmarked,inside,outside,basic,branch⟩
  · exact Or.inl conn
  refine Or.inr ⟨n,i,e,noSend,noRecv,awakeN,deferred,aligned,minimal,posLev,
    unmarked,inside,outside,basic,?_⟩
  rcases branch with drop | searchObs | ⟨core,birth,cw,allSettled,
      a,d,j,tx,rx,v,tail,ba,ad,dj,jn,evA,evD,wm,evJ,headJ,lateOrRep⟩
  · exact Or.inl drop
  · exact Or.inr (Or.inl searchObs)
  · refine Or.inr (Or.inr ⟨core,birth,cw,allSettled,
      a,d,j,tx,rx,v,tail,ba,ad,dj,jn,evA,evD,wm,evJ,headJ,?_⟩)
    rcases lateOrRep with lateReinst | ⟨steady,s,d',j',w,z,rx',u',tail',
        js,sd',d'j',j'n,sentRep,evD',evJ',headJ',outcome⟩
    · exact Or.inl lateReinst
    · refine Or.inr ⟨steady,s,d',j',w,z,rx',u',tail',js,sd',d'j',j'n,sentRep,evD',evJ',headJ',?_⟩
      rcases outcome with nonPar | ⟨parEq,notSearch,winBranch | nonWin⟩
      · exact Or.inl nonPar
      · refine Or.inr ⟨parEq,notSearch,Or.inl ?_⟩
        obtain ⟨T,minimum⟩ := GHS.exists_minimum_tree networkConnected W.edgeWeight
        have forestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
          minimum.1.2.isAcyclic.anti (branch_graph_le_minimum_tree_of_certified_staging fair.1 minimum distinct
            (fun k _ e' tag action state event absent queued missing =>
              ((certified k).staging e' tag ⟨action,state,event,absent,queued,missing⟩).1))
        have reachTgt : (CompletedJoinGraph W r n).Reachable i (W.target core) :=
          cw.attached.trans (cw.origin.edge_after cw.earlier).reachable
        have birthLtJ' : birth < j' :=
          ((((ba.trans ad).trans dj).trans js).trans sd').trans d'j'
        have wins : improves (r.stateAt j' (.inl (W.target core))).bestWeight w = true := by
          obtain ⟨p0,v0,t0,tail0,_,head0,_,_,imp0⟩ := winBranch.1
          rw [headJ'] at head0
          have ⟨⟨_,hv⟩,_⟩ : (W.reverse core = p0 ∧ w = v0) ∧ tail' = tail0 := by simpa using head0
          rwa [hv]
        exact quiet_post_birth_winning_parent_report_has_strict_rank_join_or_obstruction
          fair onePort cw noSend noRecv live deferred unmarked forestN
          reachTgt birthLtJ' j'n evJ' headJ' parEq notSearch wins
      · exact Or.inr ⟨parEq,notSearch,Or.inr nonWin⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchPaths
import DistributedAlgorithms.IOA.AsyncGHSCoreSeedOrder
import DistributedAlgorithms.IOA.AsyncGHSBranchParentCompletion

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A local Connect service and the installation it follows have
different packet heads, even if both are internal events. -/
theorem SearchReportFrontier.installation_before_local_service {anchor leaf root m tag tail}
    (front : SearchReportFrontier W r anchor leaf root m)
    (head : (r.stateAt front.completedAt (.inl (W.source front.parent))).inbox =
      (front.nextPort,.connect tag) :: tail) :
    front.snapshot.installed.installation < front.completedAt := by
  apply lt_of_le_of_ne front.notInInitialCut
  intro same
  obtain ⟨_,_,_,_,_,_,initialHead⟩ := front.snapshot.installed.actual
  rw [same,head] at initialHead
  cases (Prod.mk.inj (List.cons.inj initialHead).1).2

/-- At a frontier before the physical Report, the first completion
either happened at the next endpoint, happened after local search
settled, or issued a successor announcement at the local endpoint. -/
theorem SearchReportFrontier.completion_cases {anchor leaf root m}
    (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) :
    front.reportAt < front.completedAt ∨
      JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∨
      (front.completedAt < front.reportAt ∧
        JoinCompletedAt W.toLinks r (W.reverse front.nextPort) front.completedAt ∧
        (r.stateAt front.completedAt (.inl (W.source front.parent))).phase = .settled) ∨
      ∃ level, CoreAnnouncementAt W.toLinks r front.nextPort front.completedAt level := by
  have notReport {e} (completed : JoinCompletedAt W.toLinks r e front.completedAt) :
      front.completedAt ≠ front.reportAt := by
    obtain ⟨_,_,_,event,_,_⟩ := completed
    intro same
    rw [same] at event
    have actions := congrArg Prod.fst (Option.some.inj (front.snapshot.sent.symm.trans event))
    cases actions
  have different := front.complete.elim notReport notReport
  rcases lt_or_gt_of_ne different with early | late
  · rcases front.complete with opposite | localComplete
    · exact Or.inr (Or.inl opposite)
    have completed := localComplete
    obtain ⟨tag,t,tail,event,head,done⟩ := completed
    rw [W.target_reverse,front.owner] at event
    rw [W.target_reverse,W.reverse_reverse,front.owner] at head done
    have afterInstallation := front.installation_before_local_service head
    have sameEpoch : NoInstallation r (W.source front.parent) front.completedAt front.reportAt :=
      fun h ch hn => front.snapshot.installed.epoch h (afterInstallation.trans_le ch) hn
    have named := (metadata_preserved_without_installation run early.le sameEpoch).1.symm.trans
      front.snapshot.installed.coreAtObservation
    by_cases active : (r.stateAt front.completedAt (.inl (W.source front.parent))).phase = .searching
    · let receiver := W.source front.parent
      let localState : State Port := {r.stateAt front.completedAt (.inl receiver) with inbox := tail}
      let woken := wake (W.incident receiver) W.weight localState
      have awake : localState.phase ≠ .asleep := by
        change (r.stateAt front.completedAt (.inl receiver)).phase ≠ .asleep
        rw [active]
        decide
      have wakeSame : woken = localState := by
        unfold woken wake
        exact ite_eq_right awake
      have notStrict : ¬ tag < woken.level := by
        intro lower
        rw [wakeSame] at lower
        exact front.notAbsorbed ⟨afterInstallation,early,tag,front.snapshot.installed.core,t,tail,
          event,head,active,named,lower⟩
      change tag < woken.level ∨ woken.status front.nextPort ≠ .basic at done
      refine Or.inr (Or.inr (Or.inr ⟨woken.level+1,tag,tail,t,?_,?_,?_,?_,?_⟩))
      · simpa only [front.owner] using event
      · rw [front.owner]
        exact head
      · rw [front.owner]
        exact done.resolve_left notStrict
      · rw [front.owner]
        exact Nat.le_of_not_gt notStrict
      · rw [front.owner]
    · have notAsleep : (r.stateAt front.completedAt (.inl (W.source front.parent))).phase ≠ .asleep := by
        intro sleep
        have empty := sleeping_core_invariant.stateAt run _ _ sleep
        rw [named] at empty
        cases empty
      have notHalted : (r.stateAt front.completedAt (.inl (W.source front.parent))).phase ≠ .halted := by
        intro halted
        have later := halted_phase_persists run early.le halted
        rw [(sent_report_has_ready_minimum run front.snapshot.sent).2.2.2.1] at later
        cases later
      refine Or.inr (Or.inr (Or.inl ⟨early,localComplete,?_⟩))
      generalize (r.stateAt front.completedAt (.inl (W.source front.parent))).phase = phase at *
      cases phase <;> simp_all
  · exact Or.inl late

/-- A completed path to a still-crossing exit either yields a pending
Connect or an accepted contribution, or pinpoints the first uncovered
physical link and its completion. -/
theorem SearchingReportSnapshot.completed_path_exit_or_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {s t}, W.source s = W.source t → W.target s = W.target t → s = t)
    {anchor p q n root m j}
    (searchPath : CompletedSearchPath W r anchor p (W.source q))
    (snapshot : SearchingReportSnapshot W r p n root m)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (observed : m ≤ j)
    (linked : InitiatesUseCompletedLinks W r j)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h))
    (crossing : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt j) q ∨
      (∃ a < n, ∃ g, ∃ _exchange : AcceptExchange W.toLinks r a (W.source q) g,
        W.weight g ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight g) root m) ∨
      ∃ front : SearchReportFrontier W r anchor (W.source q) root m, front.reportAt ≤ n ∧
        snapshot.installed.installation ≤ front.snapshot.installed.installation ∧
        (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
          (W.source p) (W.source front.parent) ∧
        (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
          (r.stateAt n (.inl (W.source p))).level := by
  have nj := snapshot.returned.ordered.trans observed
  rcases snapshot.follow_completed_path_or_frontier run distinct onePort searchPath forest
      (fun h hn => linked h (hn.trans_le nj)) counts origins with
    ⟨b,bn,e,owner,⟨leaf⟩⟩ | ⟨front,prior,earlier,connected,level⟩
  · rcases leaf.returned.searching_report_covers_completed_exit run distinct leaf.sent leaf.installed
      leaf.searching owner.symm observed linked crossing with pending | ⟨a,ab,g,exchange,bound,contribution⟩
    · exact Or.inl pending
    · exact Or.inr (Or.inl ⟨a,ab.trans_le bn,g,exchange,bound,contribution⟩)
  · exact Or.inr (Or.inr ⟨front,prior,earlier,connected,level⟩)


end DistributedAlgorithms.GHS.Protocol


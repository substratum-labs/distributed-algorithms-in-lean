import DistributedAlgorithms.IOA.AsyncGHSInitialCompletedSideCoverage
import DistributedAlgorithms.IOA.AsyncGHSReciprocalSearchingReports

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An actual searching epoch and the physical Report through which
its contributions reach the designated snapshot. -/
structure SearchingReportSnapshot (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (p : Port)
    (n : Nat) (root : Node) (m : Nat) where
  value : Option Nat
  sendState : Config Node Port
  sent : r.events.get? n = some (.send p (.report value),sendState)
  installed : ParentInstallation W.toLinks r n p
  searching : installed.mode = .searching
  returned : ReportReturnPath W.toLinks r (W.source p) n root m

omit [DecidableEq Node] in
/-- The first completion of a physical link, in whichever direction
actually completed. -/
theorem completed_edge_has_first_service {e j}
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (edge : (CompletedJoinGraph W r j).Adj (W.source e) (W.target e)) :
    ∃ h < j, ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) ∧
      (JoinCompletedAt W.toLinks r e h ∨ JoinCompletedAt W.toLinks r (W.reverse e) h) := by
  classical
  have directions {k} (connected : (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)) :
      ∃ h < k, JoinCompletedAt W.toLinks r e h ∨ JoinCompletedAt W.toLinks r (W.reverse e) h := by
    rcases connected with ⟨q,src,dst,h,hk,done⟩ | ⟨q,src,dst,h,hk,done⟩
    · have same := onePort src dst
      exact ⟨h,hk,Or.inl (same ▸ done)⟩
    · have same := onePort (src.trans (W.source_reverse e).symm)
        (dst.trans (W.target_reverse e).symm)
      exact ⟨h,hk,Or.inr (same ▸ done)⟩
  let finishes := fun h => JoinCompletedAt W.toLinks r e h ∨
    JoinCompletedAt W.toLinks r (W.reverse e) h
  obtain ⟨h,hj,complete⟩ := directions edge
  have existsCompletion : ∃ k, finishes k := ⟨h,complete⟩
  refine ⟨Nat.find existsCompletion,(Nat.find_min' existsCompletion complete).trans_lt hj,
    ?_,Nat.find_spec existsCompletion⟩
  intro old
  obtain ⟨k,earlier,done⟩ := directions old
  exact Nat.find_min existsCompletion earlier done

/-- A strict absorption on this output port was handled by the local
process while the actual Report's searching epoch was still active. -/
def SearchingReportSnapshot.AbsorbsOn {p n root m}
    (snapshot : SearchingReportSnapshot W r p n root m) (e : Port) (h : Nat) : Prop :=
  snapshot.installed.installation < h ∧ h < n ∧
    ∃ tag core state tail,
      r.events.get? h = some (.internal (W.source p) (),state) ∧
      (r.stateAt h (.inl (W.source p))).inbox = (e,.connect tag) :: tail ∧
      (r.stateAt h (.inl (W.source p))).phase = .searching ∧
      (r.stateAt h (.inl (W.source p))).core = some core ∧
      tag < (r.stateAt h (.inl (W.source p))).level

/-- Both sources of a counted child request recover a physical child
Report in its latest searching epoch. Its installation is later
and its physical send is earlier than the parent’s. -/
theorem SearchingReportSnapshot.child_on_completed_or_absorbed_port {p n root m e}
    (snapshot : SearchingReportSnapshot W r p n root m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {s t}, W.source s = W.source t → W.target s = W.target t → s = t)
    (owner : W.source e = W.source p) (other : e ≠ p)
    (covered : (CompletedJoinGraph W r snapshot.installed.installation).Adj
      (W.source e) (W.target e) ∨ ∃ h, snapshot.AbsorbsOn e h)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ b < n, ∃ child : SearchingReportSnapshot W r (W.reverse e) b root m,
      snapshot.installed.installation < child.installed.installation ∧
      (r.stateAt b (.inl (W.source (W.reverse e)))).level =
        (r.stateAt n (.inl (W.source p))).level := by
  have extract {d} (dn : d < n) (origin : CountedDebitOrigin W.toLinks r (W.source p) d)
      (port : origin.debit.port = e)
      (requestAfter : snapshot.installed.installation < origin.epoch.requestSend)
      (requestBefore : origin.epoch.requestSend < n)
      (path : ReportReturnPath W.toLinks r (W.target e) origin.debit.sentAt root m) :
      ∃ b < n, ∃ child : SearchingReportSnapshot W r (W.reverse e) b root m,
        snapshot.installed.installation < child.installed.installation ∧
      (r.stateAt b (.inl (W.source (W.reverse e)))).level =
        (r.stateAt n (.inl (W.source p))).level := by
    subst e
    obtain ⟨child,installs,mode⟩ := origin.searching_child_report_installation run
    have earlier := (origin.debit.sendBeforeDelivery.trans origin.debit.deliveryBeforeService).trans dn
    refine ⟨origin.debit.sentAt,earlier,⟨origin.debit.value,origin.debit.sentState,
      origin.debit.sendEvent,child,mode,?_⟩,?_⟩
    · rw [W.source_reverse]
      exact path
    · refine ⟨?_,?_⟩
      · rw [installs]
        exact requestAfter.trans (origin.epoch.beforeDelivery.trans origin.epoch.beforeInstallation)
      let epoch := origin.epoch
      obtain ⟨_,_,_,_,exactSend,_,sentLevel⟩ := origin.counted
      have same := congrArg Prod.fst (Option.some.inj (epoch.sendEvent.symm.trans exactSend))
      have actualLevel := (Packet.initiate.inj (PointToPoint.Action.send.inj same).2).1.trans sentLevel
      have beforeReport := (metadata_preserved_without_installation run requestBefore.le
        (fun j aj jn => snapshot.installed.epoch j (requestAfter.trans_le aj) jn)).2.1
      have raw := (inbox_occurrences_erase W.toLinks run (W.target origin.debit.port) epoch.installation).symm
      rw [epoch.installationHead,List.map_cons] at raw
      have next : r.stateAt (epoch.installation+1) = epoch.installedState := by
        simp only [Path.stateAt,epoch.installationEvent]
      have atChild : (r.stateAt (epoch.installation+1) (.inl (W.target origin.debit.port))).level =
          epoch.level := by
        rw [next,service_head_effect run.2 epoch.installationEvent raw,dispatch_initiate_sets_level]
      have childLevel := (metadata_preserved_without_installation run epoch.beforeReport epoch.stable).2.1
      rw [W.source_reverse]
      exact childLevel.trans (atChild.trans (actualLevel.trans beforeReport.symm))
  rcases covered with first | ⟨h,after,before,tag,core,state,tail,event,head,phase,named,lower⟩
  · obtain ⟨_,after,an,d,dn,origin,sendAt,port,_,path⟩ :=
      snapshot.returned.searching_report_completed_neighbor_returns run distinct onePort
        snapshot.sent snapshot.installed snapshot.searching owner other first forest linked counts origins
    exact extract dn origin port (sendAt.symm ▸ after) (sendAt.symm ▸ an) path
  · have uninterrupted : NoInstallation r (W.source p) (h+1) n :=
      fun k hk kn => snapshot.installed.epoch k (after.trans_le (Nat.le_of_succ_le hk)) kn
    obtain ⟨_,afterAbsorb,an,d,dn,origin,sendAt,port,_,path⟩ :=
      snapshot.returned.searching_report_absorbed_child_returns run snapshot.sent owner event head
        phase named lower before uninterrupted counts origins
    exact extract dn origin port (sendAt.symm ▸ (after.trans afterAbsorb)) (sendAt.symm ▸ an) path

/-- An exact boundary of Report coverage. Along the specified path,
the next link was not yet completed at the last verified reporter's
installation and does not complete by an in-epoch searching absorption
at the first physical completion. -/
structure SearchReportFrontier (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (anchor : Nat)
    (leaf root : Node) (m : Nat) where
  parent : Port
  nextPort : Port
  reportAt : Nat
  snapshot : SearchingReportSnapshot W r parent reportAt root m
  owner : W.source nextPort = W.source parent
  other : nextPort ≠ parent
  rest : CompletedSearchPath W r anchor (W.reverse nextPort) leaf
  completedAt : Nat
  beforeAnchor : completedAt < anchor
  notInInitialCut : snapshot.installed.installation ≤ completedAt
  fresh : ¬ (CompletedJoinGraph W r completedAt).Adj (W.source nextPort) (W.target nextPort)
  complete : JoinCompletedAt W.toLinks r nextPort completedAt ∨
    JoinCompletedAt W.toLinks r (W.reverse nextPort) completedAt
  notAbsorbed : ¬ snapshot.AbsorbsOn nextPort completedAt

/-- Follow a finite physical path using the actual recursive counted
search, including links first absorbed during search. The only
obstruction is an exact first completion at the next uncovered edge.
The preceding completed path already connects the original reporter to
the last covered reporter at its installation. -/
theorem SearchingReportSnapshot.follow_completed_path_with_order_or_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {s t}, W.source s = W.source t → W.target s = W.target t → s = t)
    {anchor p leaf} (searchPath : CompletedSearchPath W r anchor p leaf)
    {n root m} (snapshot : SearchingReportSnapshot W r p n root m)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    (∃ b ≤ n, ∃ q, W.source q = leaf ∧ ∃ report : SearchingReportSnapshot W r q b root m,
      snapshot.installed.installation ≤ report.installed.installation ∧
      (r.stateAt b (.inl (W.source q))).level = (r.stateAt n (.inl (W.source p))).level) ∨
      ∃ front : SearchReportFrontier W r anchor leaf root m, front.reportAt ≤ n ∧
        snapshot.installed.installation ≤ front.snapshot.installed.installation ∧
        (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
          (W.source p) (W.source front.parent) ∧
        (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
          (r.stateAt n (.inl (W.source p))).level := by
  classical
  induction searchPath generalizing n with
  | here p => exact Or.inl ⟨n,le_rfl,p,rfl,snapshot,le_rfl,rfl⟩
  | @child p e x owner other completed rest ih =>
    have advance (covered : (CompletedJoinGraph W r snapshot.installed.installation).Adj
        (W.source e) (W.target e) ∨ ∃ h, snapshot.AbsorbsOn e h) :
        (∃ b ≤ n, ∃ q, W.source q = x ∧ ∃ report : SearchingReportSnapshot W r q b root m,
          snapshot.installed.installation ≤ report.installed.installation ∧
          (r.stateAt b (.inl (W.source q))).level = (r.stateAt n (.inl (W.source p))).level) ∨
          ∃ front : SearchReportFrontier W r anchor x root m, front.reportAt ≤ n ∧
            snapshot.installed.installation ≤ front.snapshot.installed.installation ∧
            (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
              (W.source p) (W.source front.parent) ∧
            (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
              (r.stateAt n (.inl (W.source p))).level := by
      obtain ⟨b,bn,child,ordered,childLevel⟩ := snapshot.child_on_completed_or_absorbed_port
        run distinct onePort owner other covered forest linked counts origins
      rcases ih child (forest.anti (branch_graph_mono W run.2 bn.le))
        (fun j jb => linked j (jb.trans bn)) (fun j jb => counts j (jb.trans bn))
        (fun actor j jb => origins actor j (jb.trans bn)) with ⟨c,cb,q,source,report,installBefore,sameLevel⟩ | ⟨front,fb,installBefore,reaches,sameLevel⟩
      · exact Or.inl ⟨c,cb.trans bn.le,q,source,report,
          ordered.le.trans installBefore,sameLevel.trans childLevel⟩
      · have joined := child.installed.completed_parent_link (fun j jb => linked j (jb.trans bn))
        have present := completed_join_graph_mono W installBefore joined
        rw [W.target_reverse,owner] at present
        exact Or.inr ⟨front,fb.trans bn.le,ordered.le.trans installBefore,
          present.symm.reachable.trans reaches,sameLevel.trans childLevel⟩
    by_cases initial : (CompletedJoinGraph W r snapshot.installed.installation).Adj
      (W.source e) (W.target e)
    · exact advance (Or.inl initial)
    · obtain ⟨h,before,fresh,complete⟩ := completed_edge_has_first_service onePort completed
      by_cases absorbs : snapshot.AbsorbsOn e h
      · exact advance (Or.inr ⟨h,absorbs⟩)
      · have later : snapshot.installed.installation ≤ h := by
          apply Nat.le_of_not_gt
          intro early
          exact initial (complete.elim (fun step => Or.inl ⟨e,rfl,rfl,h,early,step⟩)
            (fun step => Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,h,early,step⟩))
        exact Or.inr ⟨⟨p,e,n,snapshot,owner,other,rest,h,before,later,fresh,complete,absorbs⟩,
          le_rfl,le_rfl,Reachable.refl _,rfl⟩

/-- Project the report or frontier without the leaf epoch ordering. -/
theorem SearchingReportSnapshot.follow_completed_path_or_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {s t}, W.source s = W.source t → W.target s = W.target t → s = t)
    {anchor p leaf} (searchPath : CompletedSearchPath W r anchor p leaf)
    {n root m} (snapshot : SearchingReportSnapshot W r p n root m)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    (∃ b ≤ n, ∃ q, W.source q = leaf ∧ Nonempty (SearchingReportSnapshot W r q b root m)) ∨
      ∃ front : SearchReportFrontier W r anchor leaf root m, front.reportAt ≤ n ∧
        snapshot.installed.installation ≤ front.snapshot.installed.installation ∧
        (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
          (W.source p) (W.source front.parent) ∧
        (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
          (r.stateAt n (.inl (W.source p))).level := by
  rcases snapshot.follow_completed_path_with_order_or_frontier run distinct onePort
    searchPath forest linked counts origins with ⟨b,bn,q,source,report,_,_⟩ | frontier
  · exact Or.inl ⟨b,bn,q,source,⟨report⟩⟩
  · exact Or.inr frontier


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSSearchReportChildren
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem completed_receive_marks_branch {ports : List Port} {weight : Port → Nat}
    {s : State Port} {p tag}
    (complete : CompletedConnect ports weight s p tag)
    (unrejected : s.status p ≠ .rejected) :
    (receiveConnect ports weight s p tag).status p = .branch := by
  have woken : (wake ports weight s).status p ≠ .rejected := by
    unfold wake
    split
    · split
      · exact unrejected
      · rename_i q _
        by_cases same : p = q
        · subst q
          simp [select,emit]
        · simpa [select,emit,same] using unrejected
    · exact unrejected
  unfold receiveConnect
  dsimp only
  split
  · split
    · simp [select]
    · split <;> simp [select,emit]
  · rename_i notLower
    have nonbasic := complete.resolve_left notLower
    rw [ite_eq_right nonbasic]
    cases mark : (wake ports weight s).status p with
    | basic => exact (nonbasic mark).elim
    | branch => exact mark
    | rejected => exact (woken mark).elim

private theorem fresh_completed_join_marks_both_ends
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {k e}
    (done : JoinCompletedAt W.toLinks r e k)
    (fresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r k) :
    HasBranch (r.stateAt (k+1)) (W.source e) e ∧
      HasBranch (r.stateAt (k+1)) (W.target e) (W.reverse e) := by
  have noRejection := (first_completed_edge_cannot_have_prior_rejection W run distinct
    le_rfl done fresh forest linked).2
  refine ⟨branch_persists run.2 (Nat.le_succ k) (done.sender_branch run),?_⟩
  obtain ⟨tag,t,tail,event,head,completed⟩ := done
  have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
  unfold HasBranch
  rw [post,service_head_effect run.2 event head]
  exact completed_receive_marks_branch completed noRejection

/-- Any completed link in the forest has both actual Branch marks.
Consider the earlier of its two possible directed completions and
use rejection exclusion before that first join. -/
theorem completed_link_marks_both_ends
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n e} (edge : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) :
    HasBranch (r.stateAt n) (W.source e) e ∧
      HasBranch (r.stateAt n) (W.target e) (W.reverse e) := by
  classical
  let completed := fun j => JoinCompletedAt W.toLinks r e j ∨ JoinCompletedAt W.toLinks r (W.reverse e) j
  have hasEvent {b} (edge : (CompletedJoinGraph W r b).Adj (W.source e) (W.target e)) :
      ∃ j < b, completed j := by
    rcases edge with ⟨p,source,target,j,jb,done⟩ | ⟨p,source,target,j,jb,done⟩
    · exact ⟨j,jb,Or.inl (onePort source target ▸ done)⟩
    · have same : p = W.reverse e :=
        onePort (source.trans (W.source_reverse e).symm) (target.trans (W.target_reverse e).symm)
      exact ⟨j,jb,Or.inr (same ▸ done)⟩
  obtain ⟨j,jn,done⟩ := hasEvent edge
  let existsEvent : ∃ k, completed k := ⟨j,done⟩
  let k := Nat.find existsEvent
  have kn : k < n := (Nat.find_min' existsEvent done).trans_lt jn
  have fresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) := by
    intro prior
    obtain ⟨h,hk,earlier⟩ := hasEvent prior
    exact (Nat.find_min existsEvent hk) earlier
  have beforeForest := forest.anti (branch_graph_mono W run.2 kn.le)
  have beforeLinked : InitiatesUseCompletedLinks W r k := fun h hk => linked h (hk.trans kn)
  have marks : HasBranch (r.stateAt (k+1)) (W.source e) e ∧
      HasBranch (r.stateAt (k+1)) (W.target e) (W.reverse e) := by
    rcases Nat.find_spec existsEvent with forward | reverse
    · exact fresh_completed_join_marks_both_ends run distinct forward fresh beforeForest beforeLinked
    · have reverseFresh : ¬ (CompletedJoinGraph W r k).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
        rw [W.source_reverse,W.target_reverse]
        exact fun adj => fresh adj.symm
      obtain ⟨right,left⟩ :=
        fresh_completed_join_marks_both_ends run distinct reverse reverseFresh beforeForest beforeLinked
      simpa only [W.source_reverse,W.target_reverse,W.reverse_reverse] using And.intro left right
  exact ⟨branch_persists run.2 kn marks.1,branch_persists run.2 kn marks.2⟩

/-- In a searching Report epoch, each nonparent neighbor already
connected by a completed link at installation has an exact child
return to the Report snapshot and onward along its return path. -/
theorem ReportReturnPath.searching_report_completed_neighbor_returns
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n root m p e value t} (path : ReportReturnPath W.toLinks r (W.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (installed : ParentInstallation W.toLinks r n p) (searching : installed.mode = .searching)
    (owner : W.source e = W.source p) (other : e ≠ p)
    (edge : (CompletedJoinGraph W r installed.installation).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ a, installed.installation < a ∧ a < n ∧ ∃ d < n,
      ∃ origin : CountedDebitOrigin W.toLinks r (W.source p) d, origin.epoch.requestSend = a ∧
        origin.debit.port = e ∧ origin.epoch.mode = .searching ∧
        ReportReturnPath W.toLinks r (W.target e) origin.debit.sentAt root m := by
  have earlier := installed.installedBeforeObservation
  have marks := completed_link_marks_both_ends run distinct onePort edge
    (forest.anti (branch_graph_mono W run.2 earlier.le)) (fun j before => linked j (before.trans earlier))
  have sourceMark : HasBranch (r.stateAt installed.installation) (W.source p) e := by
    simpa only [owner] using marks.1
  exact path.searching_report_initial_child_returns run sent installed searching owner other sourceMark counts origins


end DistributedAlgorithms.GHS.Protocol


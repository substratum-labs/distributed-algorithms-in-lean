import DistributedAlgorithms.IOA.AsyncGHSCertifiedCompletedJoins
import DistributedAlgorithms.IOA.AsyncGHSCorelessCompletedLinks
import DistributedAlgorithms.IOA.AsyncGHSRejectedAnnouncement
import DistributedAlgorithms.IOA.AsyncGHSSuccessorReportCases
import DistributedAlgorithms.IOA.AsyncGHSChangeRootOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem sleeping_node_has_no_completed_link
    (run : r.IsExecution (network W.toLinks)) {k i v}
    (sleeping : (r.stateAt k (.inl i)).phase = .asleep) :
    ¬ (CompletedJoinGraph W r k).Adj i v := by
  have basic := (sleeping_quiet_at run k i sleeping).2.2
  have coreless := sleeping_core_invariant.stateAt run k i sleeping
  rintro (⟨e,src,dst,j,jk,done⟩ | ⟨e,src,dst,j,jk,done⟩)
  · have marked := branch_persists run.2 jk.le (done.sender_branch run)
    unfold HasBranch at marked
    rw [src,basic] at marked
    cases marked
  · have noneThere : (r.stateAt k (.inl (W.target e))).core = none := by
      rw [dst]
      exact coreless
    have marked := coreless_completed_receiver_marked run done jk noneThere
    unfold HasBranch at marked
    rw [dst,basic] at marked
    cases marked

private theorem isolated_reachable_eq {V : Type} {H : SimpleGraph V} {x y : V}
    (isolated : ∀ u, ¬ H.Adj x u) (path : H.Reachable x y) : y = x := by
  obtain ⟨walk⟩ := path
  cases walk with
  | nil => rfl
  | cons adj _ => exact (isolated _ adj).elim

omit [DecidableEq Node] in
private theorem isolated_wake_port_is_minimum_exit {k p}
    (isolated : ∀ v, ¬ (CompletedJoinGraph W r k).Adj (W.source p) v)
    (choice : least W.weight (W.incident (W.source p)) = some p) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r k)
      (W.source p) (W.target p) := by
  have edge : W.graph.Adj (W.source p) (W.target p) := (W.adjacent_iff ..).2 ⟨p,rfl,rfl⟩
  have singleton {v} := @isolated_reachable_eq _ _ _ v isolated
  refine ⟨edge,fun reaches => edge.ne (singleton reaches).symm,?_⟩
  intro u v inside _ neighbor
  obtain rfl := singleton inside
  obtain ⟨q,src,dst⟩ := (W.adjacent_iff ..).1 neighbor
  have minimal := (least_spec W.weight choice).2 q ((W.incident_exact ..).2 src)
  rw [W.correct_weight,W.correct_weight,src,dst] at minimal
  exact minimal

/-- At a first successor-producing completion, earlier sends with
selected exits supply both certificates. A sleeping receiver supplies
the minimum exit of its own singleton by the wake rule. -/
theorem certify_successor_of_supported_connects
    (run : r.IsExecution (network W.toLinks)) {k p level}
    (announcement : CoreAnnouncementAt W.toLinks r p k level)
    (fresh : ¬ (CompletedJoinGraph W r k).Adj (W.source p) (W.target p))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r k)
    (supported : ∀ a < k, ∀ e tag t, r.events.get? a = some (.send e (.connect tag),t) →
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e))
    (previous : ∀ j < k, ∀ e, JoinCompletedAt W.toLinks r e j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r j e) :
    CompletedJoinCertificate W r k (W.reverse p) := by
  have minimumFromSend {a e tag t} (ak : a < k)
      (sent : r.events.get? a = some (.send e (.connect tag),t))
      (missing : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)) :
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r k) (W.source e) (W.target e) :=
    (pending_minimum_and_level_survive_certified_interval W distinct ak.le
      (supported a ak e tag t sent (fun present => missing (completed_join_graph_mono W ak.le present)))
      missing (fun j _ jk => previous j jk)).1
  have incoming : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r k)
      (W.source (W.reverse p)) (W.target (W.reverse p)) := by
    obtain ⟨_,_,_,_,head,_,_,_⟩ := announcement
    obtain ⟨_,a,ak,_,sent,_,_⟩ :=
      inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
    apply minimumFromSend ak sent
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  have outgoing : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r k)
      (W.source p) (W.target p) := by
    rcases announcement.prestate_cases run with marked | ⟨rejected,_⟩ | ⟨_,asleep,choice,_⟩
    · obtain ⟨a,ak,_,_,sent⟩ := announcement.branch_prestate_has_earlier_connect run marked
      exact minimumFromSend ak sent fresh
    · exact (announcement.not_rejected_of_completed_initiates W run distinct onePort
        forest linked rejected).elim
    · exact isolated_wake_port_is_minimum_exit
        (fun _ => sleeping_node_has_no_completed_link run asleep) choice
  refine ⟨fun _ => incoming,fun _ => ?_⟩
  simpa only [W.source_reverse,W.target_reverse] using outgoing

/-- With the Branch-forest and completed-Initiate premises, a missing
join certificate forces an earlier Connect on a still uncompleted link
whose minimum exit or advertised logical level has no certificate. -/
theorem missing_join_certificate_requires_unsupported_connect
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ∃ j < n, ∃ e, JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      ¬ CompletedJoinCertificate W r j e) :
    ∃ a < n, ∃ e tag t, r.events.get? a = some (.send e (.connect tag),t) ∧
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) ∧
        ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
          (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e)) := by
  classical
  by_contra missing
  have supported {a e tag t} (an : a < n)
      (sent : r.events.get? a = some (.send e (.connect tag),t))
      (uncompleted : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e)) :
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
        tag = completedLevels W r a (W.source e) := by
    by_contra absent
    exact missing ⟨a,an,e,tag,t,sent,uncompleted,absent⟩
  obtain ⟨k,kn,e,completed,fresh,missingCertificate,previous,⟨level,announcement⟩ |
      ⟨tag,a,d,t,u,ad,dk,sent,received,wire,unsupported⟩⟩ :=
    first_uncertified_completed_join_has_announcement_or_unsupported_send run distinct bounded failure
  · have reversedFresh : ¬ (CompletedJoinGraph W r k).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
      rw [W.source_reverse,W.target_reverse]
      exact fun edge => fresh edge.symm
    have priorForest := forest.anti (branch_graph_mono W run.2 kn.le)
    have priorLinked : InitiatesUseCompletedLinks W r k := fun j jk => linked j (jk.trans kn)
    have actual := certify_successor_of_supported_connects run announcement reversedFresh distinct
      onePort priorForest priorLinked (fun a ak p tag t sent absent => (supported (ak.trans kn) sent absent).1)
      previous
    rw [W.reverse_reverse] at actual
    exact missingCertificate actual
  · have ak := ad.trans dk
    exact unsupported (supported (ak.trans kn) sent
      (fun edge => fresh (completed_join_graph_mono W ak.le edge)))

omit [DecidableEq Node] in
private theorem isolated_completed_vertex_level_zero {k x}
    (isolated : ∀ v, ¬ (CompletedJoinGraph W r k).Adj x v) :
    completedLevels W r k x = 0 := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    have oldIsolated (v : Node) : ¬ (CompletedJoinGraph W r k).Adj x v :=
      fun edge => isolated v (completed_join_graph_mono W (Nat.le_succ k) edge)
    rcases completed_join_graph_step W (r := r) (n := k) with same | ⟨e,done,fresh,step⟩
    · rw [completedLevels_at_unchanged_graph W same]
      exact ih oldIsolated
    · rw [completedLevels_at_fresh_join W done fresh]
      have edge : (CompletedJoinGraph W r (k+1)).Adj (W.source e) (W.target e) :=
        Or.inl ⟨e,rfl,rfl,k,Nat.lt_succ_self k,done⟩
      have outside : ¬ ((CompletedJoinGraph W r k).Reachable (W.source e) x ∨
          (CompletedJoinGraph W r k).Reachable (W.target e) x) := by
        rintro (left | right)
        · have same := isolated_reachable_eq oldIsolated left.symm
          rw [same] at edge
          exact isolated _ edge
        · have same := isolated_reachable_eq oldIsolated right.symm
          rw [same] at edge
          exact isolated _ edge.symm
      simp only [joinedLevels,ite_eq_right outside,ih oldIsolated]

/-- A wake stages the minimum exit of an isolated, level-zero
completed fragment already at the staging event. -/
theorem wake_staging_has_cut_certificate
    (run : r.IsExecution (network W.toLinks)) {a e tag}
    (wake : WakeConnect (W.incident (W.source e)) W.weight (r.stateAt a (.inl (W.source e))) e tag) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
      tag = completedLevels W r a (W.source e) := by
  have isolated (v : Node) : ¬ (CompletedJoinGraph W r a).Adj (W.source e) v :=
    sleeping_node_has_no_completed_link run wake.1
  exact ⟨isolated_wake_port_is_minimum_exit isolated wake.2.1,
    wake.2.2.trans (isolated_completed_vertex_level_zero isolated).symm⟩

/-- A real level-zero Connect on an as yet uncompleted link is
supported by the minimum wake exit of its singleton fragment. -/
theorem zero_connect_on_uncompleted_link_has_certificate
    (run : r.IsExecution (network W.toLinks)) {a e t}
    (sent : r.events.get? a = some (.send e (.connect 0),t))
    (uncompleted : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e)) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
      0 = completedLevels W r a (W.source e) := by
  have coreless : (r.stateAt a (.inl (W.source e))).core = none := by
    cases found : (r.stateAt a (.inl (W.source e))).core with
    | none => rfl
    | some name =>
      have positive := (stored_core_has_seed run found).positive_level_and_edge.1
      exact (positive.ne' (sent_connect_advertises_level run sent).symm).elim
  have marked := sent_connect_has_branch run sent
  have isolated (v : Node) : ¬ (CompletedJoinGraph W r a).Adj (W.source e) v := by
    intro edge
    have same := coreless_completed_neighbor_is_wake_target W run coreless marked edge
    exact uncompleted (same ▸ edge)
  exact ⟨isolated_wake_port_is_minimum_exit isolated (coreless_branch_is_wake_choice run coreless marked),
    (isolated_completed_vertex_level_zero isolated).symm⟩

/-- The first bad completion ultimately exposes a positive-level
Connect with a real predecessor winning Report. Wake selections
on still-uncompleted links already have both required certificates. -/
theorem missing_join_certificate_requires_unsupported_winning_report_connect
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ∃ j < n, ∃ e, JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      ¬ CompletedJoinCertificate W r j e) :
    ∃ a < n, ∃ e tag t, 0 < tag ∧ r.events.get? a = some (.send e (.connect tag),t) ∧
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) ∧
        ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
          (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e)) ∧
        ∃ i j, j < a ∧ WinningParentReportAt r i j := by
  obtain ⟨a,an,e,tag,t,sent,uncompleted,unsupported⟩ :=
    missing_join_certificate_requires_unsupported_connect run distinct onePort bounded forest linked failure
  have positive : 0 < tag := by
    by_contra! zero
    have same : tag = 0 := Nat.eq_zero_of_le_zero zero
    subst tag
    exact unsupported (zero_connect_on_uncompleted_link_has_certificate run sent uncompleted)
  rcases sent_connect_has_wake_or_winning_report run sent with ⟨_,_,wake⟩ | origin
  · exact (positive.ne' wake.2.2).elim
  · exact ⟨a,an,e,tag,t,positive,sent,uncompleted,unsupported,origin⟩


end DistributedAlgorithms.GHS.Protocol


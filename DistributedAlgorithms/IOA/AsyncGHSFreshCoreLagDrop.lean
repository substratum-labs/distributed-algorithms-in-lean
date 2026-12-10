import DistributedAlgorithms.IOA.AsyncGHSPhysicalRankOrigin
import DistributedAlgorithms.IOA.AsyncGHSCompletedRankOrigin
import DistributedAlgorithms.IOA.AsyncGHSRejectedAnnouncement

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem awake_of_positive_completed_rank
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h x} (positive : 0 < completedLevels W r h x)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h) :
    (r.stateAt h (.inl x)).phase ≠ .asleep := by
  intro asleep
  have quiet := (sleeping_quiet_at run h x asleep).2.2
  have isolated {y} (edge : (CompletedJoinGraph W r h).Adj x y) : False := by
    have oriented : ∃ port, W.source port = x ∧ W.target port = y := by
      rcases edge with ⟨port,source,target,_⟩ | ⟨port,source,target,_⟩
      · exact ⟨port,source,target⟩
      · exact ⟨W.reverse port,(W.source_reverse port).trans target,
          (W.target_reverse port).trans source⟩
    obtain ⟨port,source,target⟩ := oriented
    have marked := (completed_link_marks_both_ends run distinct onePort
      (show (CompletedJoinGraph W r h).Adj (W.source port) (W.target port) by rwa [source,target])
      forest linked).1
    unfold HasBranch at marked
    rw [source,quiet] at marked
    cases marked
  obtain ⟨core,birth,born,origin,attached⟩ := positive_completed_rank_has_origin h x positive
  obtain ⟨path⟩ := attached
  cases path with
  | nil => exact isolated (origin.edge_after born)
  | cons edge _ => exact isolated edge

/-- A lagging receiver cannot produce a fresh successor announcement
without a prior installed-level drop. Its already-Branch port carries
a physically sent Connect whose certified tag is the receiver's
completed rank at this first completion. -/
theorem CoreAnnouncementAt.fresh_receiver_lag_requires_prior_drop
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h n p level} (hn : h < n)
    (announcement : CoreAnnouncementAt W.toLinks r p h level)
    (lag : (r.stateAt h (.inl (W.source p))).level < completedLevels W r h (W.source p))
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ j < n, BoundaryCertificate W r j) :
    ∃ a < h, ∃ tag t, r.events.get? a = some (.send p (.connect tag),t) ∧
      tag = completedLevels W r h (W.source p) ∧
      ∃ z, a ≤ z ∧ z < h ∧
        (r.stateAt (z+1) (.inl (W.source p))).level <
          (r.stateAt z (.inl (W.source p))).level := by
  let x := W.source p
  have forestAtH := forest.anti (branch_graph_mono W run.2 hn.le)
  have good : InitiatesUseCompletedLinks W r h := fun j jh => (earlier j (jh.trans hn)).completedInitiate
  have awake := awake_of_positive_completed_rank run distinct onePort (Nat.zero_lt_of_lt lag) forestAtH good
  have notRejected := announcement.not_rejected_of_completed_initiates W run distinct onePort forestAtH good
  obtain ⟨_,rest,v,event,_,marked,_,_⟩ := announcement
  have wakeSame : wake (W.incident x) W.weight {r.stateAt h (.inl x) with inbox := rest} =
      {r.stateAt h (.inl x) with inbox := rest} := by
    unfold wake
    exact ite_eq_right awake
  change (wake (W.incident x) W.weight {r.stateAt h (.inl x) with inbox := rest}).status p ≠ .basic at marked
  have markedBefore := marked
  rw [wakeSame] at markedBefore
  have branch : HasBranch (r.stateAt h) x p := by
    unfold HasBranch
    cases shape : (r.stateAt h (.inl x)).status p with
    | basic => exact (markedBefore shape).elim
    | branch => rfl
    | rejected => exact (notRejected shape).elim
  have notFinished : PendingJoin W.toLinks (r.stateAt h) p := by
    rcases branch_has_pending_or_completed_join run branch with pending | forward | backward
    · exact pending
    · exact (fresh (Or.inl ⟨p,rfl,rfl,forward⟩)).elim
    · exact (fresh (Or.inr ⟨W.reverse p,W.source_reverse p,W.target_reverse p,backward⟩)).elim
  have physical : ∃ a < h, ∃ tag t, r.events.get? a = some (.send p (.connect tag),t) := by
    obtain ⟨tag,queued | wire | inbox⟩ := notFinished
    · have part : Participates (process W.toLinks x) (r.stateAt h (.inl x)) (.internal x ()) (v (.inl x)) :=
        (run.2 h _ v event).2 (.inl x)
      have move : localStep W.toLinks x (r.stateAt h (.inl x)) (.internal x ()) (v (.inl x)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
      exact (List.not_mem_nil (move.2.2.2.2.1 ▸ queued)).elim
    · obtain ⟨a,ah,t,sent⟩ := wire_packet_has_prior_send run wire
      exact ⟨a,ah,tag,t,sent⟩
    · obtain ⟨_,a,ah,t,sent,_,_⟩ := inbox_connect_has_level_witness run inbox
      rw [W.reverse_reverse] at sent
      exact ⟨a,ah,tag,t,sent⟩
  obtain ⟨a,ah,tag,t,sent⟩ := physical
  have missing : ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) :=
    fun edge => fresh (completed_join_graph_mono W ah.le edge)
  have staging j (jh : j < h) e tag action state atEvent absent queued openLink :=
    (earlier j (jh.trans hn)).staging e tag ⟨action,state,atEvent,absent,queued,openLink⟩
  have joined := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun j jh => (earlier j (jh.trans hn)).upper) forestAtH good staging
  obtain ⟨minimum,rankAtSend⟩ := physical_connect_certified_from_earlier_staging
    run distinct sent missing
    (fun j ja => staging j (ja.trans ah) p)
    (fun j ja => joined j (ja.trans ah))
  obtain ⟨_,rankSame⟩ := pending_minimum_and_level_survive_certified_interval W distinct ah.le
    minimum fresh (fun j _ jh => joined j jh)
  have rank := rankSame.trans rankAtSend.symm
  refine ⟨a,ah,tag,t,sent,rank.symm,?_⟩
  have levelAtSend := sent_connect_advertises_level run sent
  by_contra! nondecrease
  have ordered (j : Nat) (aj : a ≤ j) (jh : j ≤ h) :
      (r.stateAt a (.inl x)).level ≤ (r.stateAt j (.inl x)).level := by
    induction aj with
    | refl => exact le_rfl
    | @step k ak ih =>
      exact (ih ((Nat.le_succ k).trans jh)).trans
        (nondecrease k ak (Nat.lt_of_succ_le jh))
  exact lag.not_ge (rank.trans_le (levelAtSend.trans_le (ordered h ah.le le_rfl)))


end DistributedAlgorithms.GHS.Protocol


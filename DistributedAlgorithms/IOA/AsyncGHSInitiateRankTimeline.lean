import DistributedAlgorithms.IOA.AsyncGHSInstalledLogicalCoreMatch
import DistributedAlgorithms.IOA.AsyncGHSReciprocalRankRiseEvent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- A completed component first exceeds a threshold at a fresh Connect
completion touching the component. -/
theorem first_completed_rank_above_has_join {start finish x threshold}
    (below : completedLevels W r start x ≤ threshold)
    (above : threshold < completedLevels W r finish x) :
    ∃ j, start ≤ j ∧ j < finish ∧
      completedLevels W r j x ≤ threshold ∧
      threshold < completedLevels W r (j+1) x ∧
      ∃ e, JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        ((CompletedJoinGraph W r j).Reachable (W.source e) x ∨
          (CompletedJoinGraph W r j).Reachable (W.target e) x) := by
  classical
  let exceeds := fun n => start < n ∧ threshold < completedLevels W r n x
  have after : start < finish := by
    by_contra! reversed
    exact (not_lt_of_ge ((completedLevels_mono W reversed x).trans below)) above
  have existsCrossing : ∃ n, exceeds n := ⟨finish,after,above⟩
  obtain ⟨h,crosses⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt ((Nat.zero_le start).trans_lt (Nat.find_spec existsCrossing).1))
  have firstAbove := (Nat.find_spec existsCrossing).2
  have fromStart := (Nat.find_spec existsCrossing).1
  have bounded := Nat.find_min' existsCrossing (show exceeds finish from ⟨after,above⟩)
  rw [crosses] at firstAbove fromStart bounded
  have before : completedLevels W r h x ≤ threshold := by
    by_contra! high
    have strictly : start < h := by
      apply lt_of_le_of_ne (Nat.le_of_lt_succ fromStart)
      intro same
      exact (not_lt_of_ge below) (same.symm ▸ high)
    exact Nat.find_min existsCrossing (by omega : h < Nat.find existsCrossing) ⟨strictly,high⟩
  refine ⟨h,by omega,by omega,before,firstAbove,?_⟩
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨e,completed,fresh,_⟩
  · have equal := congrFun (completedLevels_at_unchanged_graph W unchanged) x
    exact (not_lt_of_ge (equal.trans_le before) firstAbove).elim
  · refine ⟨e,completed,fresh,?_⟩
    by_contra outside
    have equal : completedLevels W r (h+1) x = completedLevels W r h x := by
      rw [completedLevels_at_fresh_join W completed fresh]
      exact ite_eq_right outside
    exact (not_lt_of_ge (equal.trans_le before) firstAbove).elim

/-- An Initiate behind the receiver's completed rank was already behind
at its exact FIFO send, or its tag was crossed by a later completed
Connect before the head was served. -/
theorem stale_initiate_has_send_lag_or_completed_rank_crossing
    (run : r.IsExecution (network W.toLinks))
    {n i p l f m tail}
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (linked : InitiatesUseCompletedLinks W r n)
    (obsolete : l < completedLevels W r n i) :
    ∃ k d, k < d ∧ d < n ∧
      ∃ u v labels, inboxOccurrences W.toLinks r i n = (d,p,.initiate l f m) :: labels ∧
        r.events.get? k = some (.send (W.reverse p) (.initiate l f m),u) ∧
        r.events.get? d = some (.receive (W.reverse p) (.initiate l f m),v) ∧
        WireOccurrenceMatch r (W.reverse p) k d ∧
        ((l < completedLevels W r k (W.target p) ∧
          (r.stateAt k (.inl (W.target p))).level < completedLevels W r k (W.target p)) ∨
          ∃ j, k < j ∧ j < n ∧ completedLevels W r j i ≤ l ∧
            l < completedLevels W r (j+1) i ∧
            ∃ e, JoinCompletedAt W.toLinks r e j ∧
              ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
              ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
                (CompletedJoinGraph W r j).Reachable (W.target e) i)) := by
  obtain ⟨d,dn,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨k,kd,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have link := linked k (kd.trans dn) (W.reverse p) l f m u sent
  rw [W.source_reverse,W.target_reverse,owner] at link
  have same := completedLevels_eq_of_reachable W link.reachable
  refine ⟨k,d,kd,dn,u,v,labels,labeled,sent,received,ordinal,?_⟩
  by_cases already : l < completedLevels W r k i
  · have sender := sent_initiate_has_sender_level_or_successor run sent
    dsimp only at sender
    rw [W.source_reverse] at sender
    rw [← same] at already
    exact Or.inl ⟨already,by omega⟩
  · obtain ⟨j,kj,jn,below,above,e,completed,fresh,touches⟩ :=
      first_completed_rank_above_has_join (Nat.le_of_not_gt already) obsolete
    have strictly : k < j := by
      apply lt_of_le_of_ne kj
      intro equal
      subst j
      obtain ⟨_,_,_,service,_,_⟩ := completed
      rw [sent] at service
      have impossible := congrArg Prod.fst (Option.some.inj service)
      cases impossible
    exact Or.inr ⟨j,strictly,jn,below,above,e,completed,fresh,touches⟩

/-- A service above the completed rank violates the installed-level
upper bound at its very next boundary. -/
theorem high_initiate_violates_next_rank_upper
    (run : r.IsExecution (network W.toLinks))
    {n i p l f m t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (high : completedLevels W r n i < l) :
    completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level := by
  have unchanged := completed_graph_unchanged_at_initiate_installation (W := W) event head
  have same := congrFun (completedLevels_at_unchanged_graph W unchanged) i
  have after : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
  rw [same,after,service_head_effect run.2 event head,dispatch_initiate_sets_level]
  exact high


end DistributedAlgorithms.GHS.Protocol


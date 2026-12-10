import DistributedAlgorithms.IOA.AsyncGHSPendingReciprocalLiveRise
import DistributedAlgorithms.IOA.AsyncGHSFreshCoreLagDrop

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Repeatedly tracing an over-high physical Connect through its
earlier live Accept rise eventually reaches a core-overlap service
whose request fits the receiving installed level. The terminal edge
stays in the component of the original overlap after that overlap. -/
theorem FirstCoreOverlap.has_fitting_earlier_service
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n bound p q} (bn : bound ≤ n)
    (overlap : FirstCoreOverlap W r p q bound)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (noDrop : ∀ k < n, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    ∃ c d limit, ∃ terminal : FirstCoreOverlap W r c d limit,
      limit ≤ bound ∧ terminal.service ≤ overlap.service ∧
      (CompletedJoinGraph W r (overlap.service+1)).Reachable (W.source overlap.port) (W.source terminal.port) ∧
      (CompletedJoinGraph W r (overlap.service+1)).Reachable (W.source overlap.port) (W.target terminal.port) ∧
      ∃ join : CertifiedOverlapConnect W r terminal.port terminal.service,
        join.tag ≤ (r.stateAt terminal.service (.inl (W.target terminal.port))).level := by
  suffices descend : ∀ service bound p q, ∀ overlap : FirstCoreOverlap W r p q bound,
      overlap.service = service → bound ≤ n →
      ∃ c d limit, ∃ terminal : FirstCoreOverlap W r c d limit,
        limit ≤ bound ∧ terminal.service ≤ overlap.service ∧
        (CompletedJoinGraph W r (overlap.service+1)).Reachable (W.source overlap.port) (W.source terminal.port) ∧
        (CompletedJoinGraph W r (overlap.service+1)).Reachable (W.source overlap.port) (W.target terminal.port) ∧
        ∃ join : CertifiedOverlapConnect W r terminal.port terminal.service,
          join.tag ≤ (r.stateAt terminal.service (.inl (W.target terminal.port))).level by
    exact descend overlap.service bound p q overlap rfl bn
  intro service
  induction service using Nat.strong_induction_on with
  | ind service ih =>
    intro bound p q overlap serviceEq bn
    have sn := overlap.before.trans_le bn
    obtain ⟨join⟩ := overlap.certified_physical_connect run distinct onePort
      (forest.anti (branch_graph_mono W run.2 bn)) (fun k kb => earlier k (kb.trans_le bn))
    by_cases fits : join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level
    · have edge : (CompletedJoinGraph W r (overlap.service+1)).Adj
          (W.source overlap.port) (W.target overlap.port) :=
        Or.inl ⟨overlap.port,rfl,rfl,overlap.service,Nat.lt_succ_self _,overlap.completed⟩
      exact ⟨p,q,bound,overlap,le_rfl,le_rfl,Reachable.refl _,edge.reachable,join,fits⟩
    · have forestAtService := forest.anti (branch_graph_mono W run.2 sn.le)
      have noEarlierDrop k (ks : k < overlap.service) := noDrop k (ks.trans sn)
      have high := Nat.lt_of_not_ge fits
      obtain ⟨stage,sa,_,_,_,_,accept,acceptStage,_,_,_,_,_,exchange,low,⟨rise⟩⟩ :=
        join.overhigh_before_drop_has_live_rank_rise run distinct overlap.completed overlap.fresh forestAtService
          (fun k ks => earlier k (ks.trans sn)) noEarlierDrop high
      have acceptBefore := acceptStage.trans (sa.trans (join.beforeDelivery.trans join.beforeService))
      obtain ⟨_,_,_,p',q',_,_,inner,earlierService,inside,_⟩ :=
        rise.has_earlier_overlap_between_distinct_cores run distinct onePort exchange acceptBefore
          (low.trans_lt high) (fun k ks => (earlier k (ks.trans sn)).completedInitiate)
          noEarlierDrop forestAtService
      have installBefore := (Nat.succ_le_of_lt rise.beforeAccept).trans_lt acceptBefore
      obtain ⟨c,d,limit,terminal,limitBefore,terminalBefore,reachesSource,reachesTarget,certificate,fit⟩ :=
        ih inner.service (serviceEq ▸ earlierService) (rise.installation+1) p' q' inner rfl
          ((installBefore.trans sn).le)
      have later : inner.service+1 ≤ overlap.service+1 := Nat.succ_le_succ earlierService.le
      have mono := completed_join_graph_mono W later (r := r)
      have attached := inside.mono (completed_join_graph_mono W (Nat.le_succ _) (r := r))
      exact ⟨c,d,limit,terminal,limitBefore.trans (installBefore.trans overlap.before).le,
        terminalBefore.trans earlierService.le,attached.trans (reachesSource.mono mono),
        attached.trans (reachesTarget.mono mono),certificate,fit⟩

/-- Before the first level drop, a fitting overlap is a strict
absorption or an equal-rank core birth. In the equal installed-level
case, a larger logical receiving rank would force an earlier drop. -/
theorem FirstCoreOverlap.fitting_service_is_absorption_or_equal_rank_birth
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n bound p q} (bn : bound ≤ n)
    (overlap : FirstCoreOverlap W r p q bound)
    (join : CertifiedOverlapConnect W r overlap.port overlap.service)
    (fits : join.tag ≤ (r.stateAt overlap.service (.inl (W.target overlap.port))).level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (noDrop : ∀ k < n, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    (join.tag < (r.stateAt overlap.service (.inl (W.target overlap.port))).level ∧
      completedLevels W r overlap.service (W.source overlap.port) <
        completedLevels W r overlap.service (W.target overlap.port)) ∨
      CompletedRankOrigin W r overlap.port overlap.service (join.tag+1) := by
  let e := overlap.port
  let h := overlap.service
  have hn := overlap.before.trans_le bn
  have upper := (earlier h hn).upper (W.target e)
  rcases lt_or_eq_of_le fits with strict | equal
  · exact Or.inl ⟨strict,join.serviceRank.symm.trans_lt (strict.trans_le upper)⟩
  have completion := overlap.completed
  obtain ⟨tag,u,tail,event,head,done⟩ := completion
  have sameTag : tag = join.tag :=
    Packet.connect.inj (Prod.mk.inj (List.cons.inj (head.symm.trans join.head)).1).2
  subst tag
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (s := {r.stateAt h (.inl (W.target e)) with inbox := tail})
    (ports := W.incident (W.target e)) (w := W.weight)
    (fun asleep => coreless_level_invariant.stateAt run h _
      (sleeping_core_invariant.stateAt run h _ asleep))
  have atTag : (wake (W.incident (W.target e)) W.weight
      {r.stateAt h (.inl (W.target e)) with inbox := tail}).level = join.tag :=
    wakeLevel.trans equal.symm
  have marked := done.resolve_left (by rw [atTag]; exact Nat.lt_irrefl _)
  have announced : CoreAnnouncementAt W.toLinks r (W.reverse e) h (join.tag+1) := by
    unfold CoreAnnouncementAt
    rw [W.source_reverse]
    exact ⟨join.tag,tail,u,event,head,marked,atTag.le,congrArg (· + 1) atTag.symm⟩
  have exactLevel : (r.stateAt h (.inl (W.target e))).level = completedLevels W r h (W.target e) := by
    apply le_antisymm upper
    by_contra! lag
    have missing : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
      rw [W.source_reverse,W.target_reverse]
      exact fun edge => overlap.fresh edge.symm
    have localLag : (r.stateAt h (.inl (W.source (W.reverse e)))).level <
        completedLevels W r h (W.source (W.reverse e)) := by
      rwa [W.source_reverse]
    obtain ⟨_,_,_,_,_,_,z,_,zh,drop⟩ := announced.fresh_receiver_lag_requires_prior_drop
      run distinct onePort hn localLag missing forest earlier
    exact (noDrop z (zh.trans hn) _).not_gt drop
  exact Or.inr ⟨overlap.completed,overlap.fresh,
    join.serviceRank.symm.trans (equal.trans exactLevel),congrArg (· + 1) join.serviceRank⟩

/-- The strict reciprocal request has an earlier physically fitting
core overlap inside its own component, before the actual Accept that
selected this request's link. -/
theorem strict_first_completion_reciprocal_send_has_fitting_core_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h n a e incoming tag t u tail}
    (hn : h < n) (an : a < n)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (event : r.events.get? h = some (.internal (W.target e) (),t))
    (head : (r.stateAt h (.inl (W.target e))).inbox = (W.reverse e,.connect incoming) :: tail)
    (lower : incoming < (r.stateAt h (.inl (W.target e))).level)
    (reciprocal : r.events.get? a = some (.send (W.reverse e) (.connect tag),u))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (noDrop : ∀ k < h, ∀ i,
      (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    ∃ accept afterAccept acceptTail,
      accept < a ∧ a < h ∧
      r.events.get? accept = some (.internal (W.source (W.reverse e)) (),afterAccept) ∧
      (r.stateAt accept (.inl (W.source (W.reverse e)))).inbox = (W.reverse e,.accept) :: acceptTail ∧
      ∃ c d bound, ∃ terminal : FirstCoreOverlap W r c d bound,
        terminal.service < accept ∧
        (CompletedJoinGraph W r h).Reachable (W.target e) (W.source terminal.port) ∧
        (CompletedJoinGraph W r h).Reachable (W.target e) (W.target terminal.port) ∧
        ∃ join : CertifiedOverlapConnect W r terminal.port terminal.service,
          (join.tag < (r.stateAt terminal.service (.inl (W.target terminal.port))).level ∧
            completedLevels W r terminal.service (W.source terminal.port) <
              completedLevels W r terminal.service (W.target terminal.port)) ∨
            CompletedRankOrigin W r terminal.port terminal.service (join.tag+1) := by
  obtain ⟨ah,stage,sa,_,_,_,_,accept,as',afterAccept,acceptTail,acceptEvent,acceptHead,_,_,rise,
    _,_,_,p,q,_,_,overlap,oa,sourceSide,_⟩ :=
    strict_first_completion_reciprocal_send_has_prior_core_overlap run distinct onePort
      hn an fresh event head lower reciprocal forest earlier noDrop
  have riseBefore := (Nat.succ_le_of_lt rise.beforeAccept).trans (as'.trans (sa.trans ah)).le
  have localForest := forest.anti (branch_graph_mono W run.2 hn.le)
  have prefixCerts : ∀ k < h, BoundaryCertificate W r k := fun k kh => earlier k (kh.trans hn)
  obtain ⟨c,d,bound,terminal,boundBefore,serviceBefore,fromSource,toTarget,join,fit⟩ :=
    overlap.has_fitting_earlier_service run distinct onePort riseBefore localForest prefixCerts noDrop
  have stepBefore := (Nat.succ_le_of_lt oa).trans (as'.trans (sa.trans ah)).le
  have classification := terminal.fitting_service_is_absorption_or_equal_rank_birth run distinct onePort
    (boundBefore.trans riseBefore) join fit localForest prefixCerts noDrop
  exact ⟨accept,afterAccept,acceptTail,as'.trans sa,ah,acceptEvent,acceptHead,c,d,bound,terminal,
    serviceBefore.trans_lt oa,sourceSide.trans (fromSource.mono (completed_join_graph_mono W stepBefore)),
    sourceSide.trans (toTarget.mono (completed_join_graph_mono W stepBefore)),join,classification⟩


end DistributedAlgorithms.GHS.Protocol


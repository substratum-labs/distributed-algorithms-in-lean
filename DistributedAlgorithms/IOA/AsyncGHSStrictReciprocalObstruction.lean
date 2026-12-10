import DistributedAlgorithms.IOA.AsyncGHSReciprocalAbsorptionTag
import DistributedAlgorithms.IOA.AsyncGHSAbsorbingConnectOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- When the first completion strictly absorbs a lower Connect, the
higher endpoint's own reciprocal request was staged while the lower
endpoint still had insufficient level for that tag at observation.
Its exact older Accept exchange therefore exposes a drop or a stale
probe already carried through a settled installation. -/
theorem strict_first_completion_reciprocal_send_has_prior_obstruction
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
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    a < h ∧ completedLevels W r h (W.target e) = tag ∧
      (r.stateAt h (.inl (W.source e))).level < tag ∧
      ∃ stage < a, ∃ action after,
        FreshConnectStaging W r (W.reverse e) tag stage ∧
        r.events.get? stage = some (action,after) ∧
        (W.reverse e,Packet.connect tag) ∈ (after (.inl (W.target e))).outbox ∧
        JoinLevelObstruction W.toLinks r (W.reverse e) tag stage h := by
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (s := {r.stateAt h (.inl (W.target e)) with inbox := tail})
    (ports := W.incident (W.target e)) (w := W.weight)
    (fun asleep => coreless_level_invariant.stateAt run h _
      (sleeping_core_invariant.stateAt run h _ asleep))
  have completed : JoinCompletedAt W.toLinks r e h := ⟨incoming,t,tail,event,head,Or.inl (by rwa [wakeLevel])⟩
  have ah : a < h := connect_send_precedes_strict_absorption_on_port run reciprocal
    (by rw [W.source_reverse]; exact event)
    (by rw [W.source_reverse]; exact head)
    (by rw [W.source_reverse]; exact lower)
  obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort hn completed fresh forest earlier
  have tagEq : incoming = cert.tag :=
    Packet.connect.inj (Prod.mk.inj (List.cons.inj (head.symm.trans cert.head)).1).2
  obtain ⟨_,_,_,rank⟩ := reciprocal_send_tag_at_first_completion run distinct onePort
    reciprocal an completed hn fresh forest earlier
  have receiverLow : (r.stateAt h (.inl (W.source e))).level < tag := by
    have sourceBound := (earlier h hn).upper (W.source e)
    rw [← cert.serviceRank,← tagEq] at sourceBound
    exact sourceBound.trans_lt (lower.trans_le (((earlier h hn).upper (W.target e)).trans_eq rank))
  refine ⟨ah,rank,receiverLow,?_⟩
  obtain ⟨stage,sa,action,after,snapshot,absent,window⟩ := sent_connect_has_staging_snapshot run reciprocal
  have afterStage : r.stateAt (stage+1) = after := by simp only [Path.stateAt,snapshot]
  have queued := afterStage ▸ (window (stage+1) (Nat.lt_succ_self stage) sa).1
  have sh := sa.trans ah
  have forestAtH := forest.anti (branch_graph_mono W run.2 hn.le)
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k (kh.trans hn)).completedInitiate
  have notRejected := (first_completed_edge_cannot_have_prior_rejection W run distinct
    sh.le completed fresh forestAtH linked).2
  have notSelected := connect_generation_requires_unselected run snapshot absent queued
  have basic : (r.stateAt stage (.inl (W.source (W.reverse e)))).status (W.reverse e) = .basic := by
    rw [W.source_reverse] at notSelected ⊢
    cases mark : (r.stateAt stage (.inl (W.target e))).status (W.reverse e) with
    | basic => rfl
    | branch => exact (notSelected mark).elim
    | rejected => exact (notRejected mark).elim
  have missing : ¬ (CompletedJoinGraph W r stage).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun adjacent => fresh (completed_join_graph_mono W sh.le adjacent.symm)
  have tooHigh : (r.stateAt h (.inl (W.target (W.reverse e)))).level < tag := by
    rw [W.target_reverse]
    exact receiverLow
  have obstruction := (staged_basic_connect_level_or_stale_probe W run snapshot sh.le absent queued basic
    (fun k ks => (earlier k (ks.trans_lt (sh.trans hn))).counts)).resolve_left (not_le_of_gt tooHigh)
  have queuedAtReceiver :
      (W.reverse e,Packet.connect tag) ∈ (after (.inl (W.target e))).outbox := by
    rw [← W.source_reverse]
    exact queued
  exact ⟨stage,sa,action,after,⟨action,after,snapshot,absent,queued,missing⟩,
    snapshot,queuedAtReceiver,obstruction⟩


end DistributedAlgorithms.GHS.Protocol


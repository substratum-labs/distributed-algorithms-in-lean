import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept
import DistributedAlgorithms.IOA.AsyncGHSSuccessorReportCases
import DistributedAlgorithms.IOA.AsyncGHSBranchGraph

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A chronological history of completed Initiates above a threshold.
The first hop is the actual successor announcement at the threshold.
Each subsequent physical send follows completion of the previous hop.
Every service retains its exact delivery label. -/
inductive LevelSeedAncestry (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (threshold : Nat) :
    Nat → Node → Prop
  | seed {p s a d j f mode u v w tail labels} :
      s < a → a < d → d < j → CoreAnnouncementAt G r p s threshold →
      r.events.get? a = some (.send p (.initiate threshold f mode),u) →
      r.events.get? d = some (.receive p (.initiate threshold f mode),v) →
      WireOccurrenceMatch r p a d →
      r.events.get? j = some (.internal (G.target p) (),w) →
      (r.stateAt j (.inl (G.target p))).inbox = (G.reverse p,.initiate threshold f mode) :: tail →
      inboxDeliveryLabels G r (G.target p) j = d :: labels →
      LevelSeedAncestry G r threshold (j+1) (G.target p)
  | forward {p b a d j l f mode u v w tail labels} :
      LevelSeedAncestry G r threshold b (G.source p) →
      b ≤ a → a < d → d < j → threshold ≤ l →
      r.events.get? a = some (.send p (.initiate l f mode),u) →
      r.events.get? d = some (.receive p (.initiate l f mode),v) →
      WireOccurrenceMatch r p a d →
      r.events.get? j = some (.internal (G.target p) (),w) →
      (r.stateAt j (.inl (G.target p))).inbox = (G.reverse p,.initiate l f mode) :: tail →
      inboxDeliveryLabels G r (G.target p) j = d :: labels →
      LevelSeedAncestry G r threshold (j+1) (G.target p)

/-- Every positive level threshold actually reached traces through
completed FIFO hops to a real successor announcement at precisely
that threshold, with each earlier hop completed before the next send.
No monotone-level assumption is required. -/
theorem level_at_least_has_seed_ancestry (run : r.IsExecution (network G))
    {k : Nat} (positive : 0 < k) (n : Nat) (i : Node)
    (above : k ≤ (r.stateAt n (.inl i)).level) :
    ∃ b ≤ n, LevelSeedAncestry G r k b i := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have initialLevel : (r.stateAt 0 (.inl i)).level = 0 := by
      change (r.start (.inl i)).level = 0
      rw [show r.start (.inl i) = initial from run.1 (.inl i)]
      rfl
    obtain ⟨j,_,jn,_,w,q,l,f,mode,tail,handler,head,_,rank⟩ :=
      level_threshold_crossing_has_initiate run (Nat.zero_le n) (by rwa [initialLevel]) above
    obtain ⟨d,dj,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery G run head
    obtain ⟨a,ad,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
    have occurrence := inbox_occurrence_label_is_delivery G
      (labeled.symm ▸ List.mem_cons_self ..)
    obtain ⟨_,x,eventAtD,target⟩ := occurrence
    rw [← target] at handler head ⊢
    have atHead : (r.stateAt j (.inl (G.target (G.reverse q)))).inbox =
        (G.reverse (G.reverse q),.initiate l f mode) :: tail := by
      rwa [G.reverse_reverse]
    have labelHead : inboxDeliveryLabels G r (G.target (G.reverse q)) j =
        d :: labels.map Prod.fst := by
      rw [target]
      simp [inboxDeliveryLabels,labeled]
    refine ⟨j+1,jn,?_⟩
    by_cases previous : k ≤ (r.stateAt a (.inl (G.source (G.reverse q)))).level
    · obtain ⟨b,ba,path⟩ := ih a ((ad.trans dj).trans jn) _ previous
      exact .forward path ba ad dj rank sent received ordinal handler atHead labelHead
    · have sourceRank := sent_initiate_has_sender_level_or_successor run sent
      rcases sourceRank with exactLevel | successor
      · omega
      · have equality : l = k := by omega
        obtain ⟨s,sa,announcement⟩ := successor_initiate_send_has_actual_announcement run sent successor
        rw [equality] at announcement sent received atHead
        exact .seed sa ad dj announcement sent received ordinal handler atHead labelHead

theorem LevelSeedAncestry.connects_announcement
    {threshold b i} (path : LevelSeedAncestry G r threshold b i) :
    ∃ p s, s < b ∧ CoreAnnouncementAt G r p s threshold ∧
      InitiatedConnected G r b (G.source p) i := by
  induction path with
  | @seed p s a d j _ _ _ _ _ _ _ stageBefore sentBefore deliveryBefore announcement sent _ _ _ _ _ =>
    have sendBound := sentBefore.trans (deliveryBefore.trans (Nat.lt_succ_self j))
    exact ⟨p,s,stageBefore.trans sendBound,announcement,.rel _ _ ⟨p,rfl,rfl,a,sendBound,_,_,_,_,sent⟩⟩
  | @forward p b a d j _ _ _ _ _ _ _ _ _ ready sentBefore deliveryBefore _ sent _ _ _ _ _ ih =>
    obtain ⟨q,s,earlier,announcement,previous⟩ := ih
    have sendBound := sentBefore.trans (deliveryBefore.trans (Nat.lt_succ_self j))
    have cutoff := ready.trans sendBound.le
    exact ⟨q,s,earlier.trans_le cutoff,announcement,.trans _ _ _
      (initiated_path_persists cutoff previous) (.rel _ _ ⟨p,rfl,rfl,a,sendBound,_,_,_,_,sent⟩)⟩

/-- Immediately in the actual Branch graph at observation, every
vertex across a positive level threshold is connected to an edge
which really announced the threshold. -/
theorem level_at_least_connects_threshold_announcement
    (W : WeightedLinks Node Port) (run : r.IsExecution (network W.toLinks))
    {k n : Nat} (positive : 0 < k) {i : Node}
    (above : k ≤ (r.stateAt n (.inl i)).level) :
    ∃ p s, s < n ∧ CoreAnnouncementAt W.toLinks r p s k ∧
      (BranchGraph W (r.stateAt n)).Reachable (W.source p) i := by
  obtain ⟨b,bn,path⟩ := level_at_least_has_seed_ancestry run positive n i above
  obtain ⟨p,s,earlier,announcement,connected⟩ := path.connects_announcement
  exact ⟨p,s,earlier.trans_le bn,announcement,
    initiated_path_in_branch_graph W run (initiated_path_persists bn connected)⟩


end DistributedAlgorithms.GHS.Protocol


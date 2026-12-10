import DistributedAlgorithms.IOA.AsyncGHSConnectStall
import DistributedAlgorithms.IOA.AsyncGHSBranchSingleEdge
import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrences

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The recipient has consumed a real Connect from this directed wire. -/
abbrev JoinCompletedAt (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (e : Port) (j : Nat) : Prop :=
  ∃ l, ConnectCompletedAt G r (G.target e) (G.reverse e) l j

abbrev JoinCompletedBefore (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (e : Port) (n : Nat) : Prop :=
  ∃ j < n, JoinCompletedAt G r e j

/-- The directed request is still present in one of the three concrete
queues at the observation. -/
def PendingJoin (G : Links Node Port) (s : Config Node Port) (e : Port) : Prop :=
  ∃ l, (e,Packet.connect l) ∈ (s (.inl (G.source e))).outbox ∨
    Packet.connect l ∈ wirePackets s e ∨
    (G.reverse e,Packet.connect l) ∈ (s (.inl (G.target e))).inbox

/-- An absorption or successor announcement preserves its origin as a
mark on the sender side, even before the receiver's reply is sent. -/
theorem JoinCompletedAt.sender_branch (run : r.IsExecution (network G)) {e j}
    (completed : JoinCompletedAt G r e j) : HasBranch (r.stateAt j) (G.source e) e := by
  obtain ⟨l,t,tail,event,head,condition⟩ := completed
  have remote := (inbox_connect_has_remote_branch run j
    (head ▸ List.mem_cons_self ..)).2
  simpa only [G.target_reverse,G.reverse_reverse] using remote

theorem PendingJoin.sender_branch (run : r.IsExecution (network G)) {e n}
    (pending : PendingJoin G (r.stateAt n) e) : HasBranch (r.stateAt n) (G.source e) e := by
  obtain ⟨l,queued | wire | buffered⟩ := pending
  · exact network_connect_sound.stateAt run n (G.source e) e l queued
  · obtain ⟨a,earlier,t,sent⟩ := wire_packet_has_prior_send run wire
    exact branch_persists run.2 earlier.le (sent_connect_has_branch run sent)
  · simpa only [G.target_reverse,G.reverse_reverse] using
      (inbox_connect_has_remote_branch run n buffered).2

/-- A staged Connect is still pending, or has completed by the
observation. The chronology follows its physical FIFO send. -/
theorem staged_connect_pending_or_completed (run : r.IsExecution (network G))
    {e j n l} (before : j ≤ n)
    (queued : (e,Packet.connect l) ∈ (r.stateAt j (.inl (G.source e))).outbox) :
    PendingJoin G (r.stateAt n) e ∨ JoinCompletedBefore G r e n := by
  by_cases present : (e,Packet.connect l) ∈ (r.stateAt n (.inl (G.source e))).outbox
  · exact Or.inl ⟨l,Or.inl present⟩
  · obtain ⟨a,ja,an,t,sent⟩ := outgoing_disappearance_has_send run before queued present
    rcases sent_wire_ordinal_pending_or_delivered run sent an with wire |
      ⟨b,ab,bn,u,received,matched⟩
    · exact Or.inl ⟨l,Or.inr (Or.inl wire)⟩
    · rcases received_connect_pending_or_completed run received bn with buffered |
        ⟨c,bc,cn,v,tail,event,head,done⟩
      · exact Or.inl ⟨l,Or.inr (Or.inr buffered)⟩
      · exact Or.inr ⟨c,cn,l,v,tail,event,head,done⟩

/-- A sender-side Branch mark is backed by a pending request in that
direction or by an already completed request in one of the directions.
The reciprocal case arises when the marker's own handler absorbs. -/
theorem branch_has_pending_or_completed_join (run : r.IsExecution (network G))
    {e n} (mark : HasBranch (r.stateAt n) (G.source e) e) :
    PendingJoin G (r.stateAt n) e ∨ JoinCompletedBefore G r e n ∨
      JoinCompletedBefore G r (G.reverse e) n := by
  classical
  let marked (k : Nat) := HasBranch (r.stateAt k) (G.source e) e
  have existsMark : ∃ k, marked k := ⟨n,mark⟩
  have first : marked (Nat.find existsMark) := Nat.find_spec existsMark
  have prior : Nat.find existsMark ≤ n := Nat.find_min' existsMark mark
  cases begin : Nat.find existsMark with
  | zero =>
    have initialState : r.start (.inl (G.source e)) = initial := run.1 (.inl (G.source e))
    rw [begin] at first
    simp [marked,HasBranch,Path.stateAt,initialState,initial] at first
  | succ j =>
    rw [begin] at first prior
    have earlier : j < n := prior
    have old : ¬ marked j := Nat.find_min existsMark (by rw [begin]; exact Nat.lt_succ_self _)
    cases h : r.events.get? j with
    | none =>
      exact (old (by simpa only [marked,Path.stateAt,h] using first)).elim
    | some event =>
      obtain ⟨a,t⟩ := event
      have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,h]
      have new : HasBranch t (G.source e) e := post ▸ first
      rcases new_branch_stages_connect_or_absorbs run h old new with
        ⟨l,queued⟩ | ⟨l,tail,level,core,mode,action,head,lower,reply⟩
      · exact (staged_connect_pending_or_completed run prior (post.symm ▸ queued)).imp_right Or.inl
      · subst a
        refine Or.inr (Or.inr ⟨j,earlier,l,?_⟩)
        simpa only [G.target_reverse,G.reverse_reverse] using
          (show ConnectCompletedAt G r (G.source e) e l j from ⟨t,tail,h,head,Or.inl lower⟩)

/-- Graph of links on which at least one actual nondeferring
Connect service has completed. An outstanding request alone does
not join the abstract components. -/
def CompletedJoinGraph (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) : SimpleGraph Node where
  Adj x y :=
    (∃ e, W.source e = x ∧ W.target e = y ∧ JoinCompletedBefore W.toLinks r e n) ∨
    (∃ e, W.source e = y ∧ W.target e = x ∧ JoinCompletedBefore W.toLinks r e n)
  symm := by
    constructor
    intro x y h
    exact h.symm
  loopless := by
    constructor
    intro x h
    rcases h with ⟨e,source,target,_⟩ | ⟨e,source,target,_⟩ <;>
      exact ((W.adjacent_iff x x).mpr ⟨e,source,target⟩).ne rfl

omit [DecidableEq Node] in
theorem completed_join_graph_mono (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {a b} (ordered : a ≤ b) :
    CompletedJoinGraph W r a ≤ CompletedJoinGraph W r b := by
  intro x y edge
  rcases edge with ⟨e,source,target,j,first,complete⟩ | ⟨e,source,target,j,first,complete⟩
  · exact Or.inl ⟨e,source,target,j,first.trans_le ordered,complete⟩
  · exact Or.inr ⟨e,source,target,j,first.trans_le ordered,complete⟩

/-- Completed edges are already marked and the marks cannot disappear. -/
theorem completed_join_graph_le_branch (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks)) (n : Nat) :
    CompletedJoinGraph W r n ≤ BranchGraph W (r.stateAt n) := by
  intro x y edge
  rcases edge with ⟨e,rfl,rfl,j,earlier,complete⟩ | ⟨e,rfl,rfl,j,earlier,complete⟩
  · exact Or.inl ⟨e,rfl,rfl,branch_persists run.2 earlier.le (complete.sender_branch run)⟩
  · exact Or.inr ⟨e,rfl,rfl,branch_persists run.2 earlier.le (complete.sender_branch run)⟩

/-- The union of Branch marks consists exactly of the completed joins
and the physically pending requests, viewed as undirected edges. -/
theorem branch_adj_iff_join_completed_or_pending (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    {n x y} :
    (BranchGraph W (r.stateAt n)).Adj x y ↔
      (CompletedJoinGraph W r n).Adj x y ∨
        (∃ e, W.source e = x ∧ W.target e = y ∧ PendingJoin W.toLinks (r.stateAt n) e) ∨
        (∃ e, W.source e = y ∧ W.target e = x ∧ PendingJoin W.toLinks (r.stateAt n) e) := by
  have directed {e} (marked : HasBranch (r.stateAt n) (W.source e) e) :
      (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) ∨
        PendingJoin W.toLinks (r.stateAt n) e := by
    rcases branch_has_pending_or_completed_join run marked with pending | forward | backward
    · exact Or.inr pending
    · exact Or.inl (Or.inl ⟨e,rfl,rfl,forward⟩)
    · exact Or.inl (Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,backward⟩)
  constructor
  · rintro (⟨e,rfl,rfl,mark⟩ | ⟨e,rfl,rfl,mark⟩)
    · exact (directed mark).imp_right (fun pending => Or.inl ⟨e,rfl,rfl,pending⟩)
    · rcases directed mark with joined | pending
      · exact Or.inl joined.symm
      · exact Or.inr (Or.inr ⟨e,rfl,rfl,pending⟩)
  · rintro (joined | ⟨e,rfl,rfl,pending⟩ | ⟨e,rfl,rfl,pending⟩)
    · exact completed_join_graph_le_branch W run n joined
    · exact Or.inl ⟨e,rfl,rfl,pending.sender_branch run⟩
    · exact Or.inr ⟨e,rfl,rfl,pending.sender_branch run⟩

omit [DecidableEq Node] in
/-- No more than one wire completes at a single event index. This
does not identify opposite directions as two distinct undirected joins. -/
theorem completed_join_event_unique {e p j}
    (first : JoinCompletedAt G r e j) (second : JoinCompletedAt G r p j) : e = p := by
  obtain ⟨l,t,tail,event,head,done⟩ := first
  obtain ⟨l',u,rest,event',head',done'⟩ := second
  have sameAction := congrArg Prod.fst (Option.some.inj (event.symm.trans event'))
  have sameNode : G.target e = G.target p := (PointToPoint.Action.internal.inj sameAction).1
  rw [←sameNode] at head'
  have samePort := congrArg Prod.fst (List.cons.inj (head.symm.trans head')).1
  simpa only [G.reverse_reverse] using congrArg G.reverse samePort

omit [DecidableEq Node] in
/-- Every graph change is the first completed service on an undirected
edge, and every such service adds exactly that one edge. -/
theorem completed_join_graph_step (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {n} :
    CompletedJoinGraph W r (n+1) = CompletedJoinGraph W r n ∨
      ∃ e, JoinCompletedAt W.toLinks r e n ∧
        ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) ∧
        CompletedJoinGraph W r (n+1) = CompletedJoinGraph W r n ⊔ edge (W.source e) (W.target e) := by
  classical
  let old := CompletedJoinGraph W r n
  let new := CompletedJoinGraph W r (n+1)
  have persists : old ≤ new := completed_join_graph_mono W (Nat.le_succ n)
  have identifies {x y} (added : new.Adj x y) (missing : ¬ old.Adj x y) :
      ∃ e, (W.source e = x ∧ W.target e = y ∨ W.source e = y ∧ W.target e = x) ∧
        JoinCompletedAt W.toLinks r e n := by
    rcases added with ⟨e,source,target,j,prior,completed⟩ | ⟨e,source,target,j,prior,completed⟩
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ prior) with earlier | recent
      · exact (missing (Or.inl ⟨e,source,target,j,earlier,completed⟩)).elim
      · exact ⟨e,Or.inl ⟨source,target⟩,recent ▸ completed⟩
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ prior) with earlier | recent
      · exact (missing (Or.inr ⟨e,source,target,j,earlier,completed⟩)).elim
      · exact ⟨e,Or.inr ⟨source,target⟩,recent ▸ completed⟩
  by_cases fresh : ∃ e, JoinCompletedAt W.toLinks r e n ∧
      ¬ old.Adj (W.source e) (W.target e)
  · obtain ⟨e,complete,missing⟩ := fresh
    have joined : new.Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,n,Nat.lt_succ_self _,complete⟩
    have existsEdge : (edge (W.source e) (W.target e)).Adj (W.source e) (W.target e) :=
      (edge_adj ..).2 ⟨Or.inl ⟨rfl,rfl⟩,joined.ne⟩
    refine Or.inr ⟨e,complete,missing,le_antisymm ?_ (sup_le persists ((edge_le_iff (G := new)).2 (Or.inr joined)))⟩
    intro x y adjacent
    by_cases existing : old.Adj x y
    · exact Or.inl existing
    · obtain ⟨p,oriented,pComplete⟩ := identifies adjacent existing
      have equal := completed_join_event_unique pComplete complete
      subst p
      rcases oriented with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr existsEdge
      · exact Or.inr existsEdge.symm
  · refine Or.inl (le_antisymm ?_ persists)
    intro x y adjacent
    by_contra missing
    obtain ⟨p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,complete⟩ := identifies adjacent missing
    · exact fresh ⟨p,complete,missing⟩
    · exact fresh ⟨p,complete,fun reversed => missing reversed.symm⟩

/-- At the first completion of an undirected edge, the earlier completed
components at its endpoints are distinct whenever the actual Branch
prestate is a forest. The connecting edge was already marked at the
sender, but was absent from the completed graph. -/
theorem first_completed_join_connects_distinct_components (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    {e n} (complete : JoinCompletedAt W.toLinks r e n)
    (missing : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ¬ (CompletedJoinGraph W r n).Reachable (W.source e) (W.target e) := by
  let B := BranchGraph W (r.stateAt n)
  let H := CompletedJoinGraph W r n
  have branch : B.Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,complete.sender_branch run⟩
  have extended : H ⊔ edge (W.source e) (W.target e) ≤ B :=
    sup_le (completed_join_graph_le_branch W run n) ((edge_le_iff (G := B)).2 (Or.inr branch))
  have acyclic := forest.anti extended
  intro path
  exact ((isAcyclic_sup_fromEdgeSet_iff.mp acyclic).2 path).elim branch.ne missing

/-- The completing head is matched to its own physical send, whose tag
was the sender's local level at transmission. -/
theorem JoinCompletedAt.wire_origin (run : r.IsExecution (network G)) {e j}
    (completed : JoinCompletedAt G r e j) :
    ∃ l a d t u tail labels,
      a < d ∧ d < j ∧ r.events.get? a = some (.send e (.connect l),t) ∧
      r.events.get? d = some (.receive e (.connect l),u) ∧
      inboxOccurrences G r (G.target e) j = (d,G.reverse e,.connect l) :: labels ∧
      WireOccurrenceMatch r e a d ∧
      l = (r.stateAt a (.inl (G.source e))).level ∧
      (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.connect l) :: tail := by
  obtain ⟨l,t,tail,event,head,done⟩ := completed
  obtain ⟨d,dj,labels,u,occurrences,received⟩ := inbox_head_occurrence_has_delivery G run head
  rw [G.reverse_reverse] at received
  obtain ⟨a,ad,v,sent,ordinal⟩ := receive_has_wire_occurrence run received
  exact ⟨l,a,d,v,u,tail,labels,ad,dj,sent,received,occurrences,ordinal,sent_connect_advertises_level run sent,head⟩

/-- An actual commit exposes the same reply-generation witness used by
the physical implementation. Its handler distinguishes absorption
from a successor announcement according to its precise prestate. -/
theorem JoinCompletedAt.reply_origin (run : r.IsExecution (network G)) {e j}
    (completed : JoinCompletedAt G r e j) :
    ∃ l t tail level core mode,
      r.events.get? j = some (.internal (G.target e) (),t) ∧
      (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.connect l) :: tail ∧
      (G.reverse e,Packet.initiate level core mode) ∈ (t (.inl (G.target e))).outbox ∧
      InitiateOrigin (G.incident (G.target e)) G.weight
        {r.stateAt j (.inl (G.target e)) with inbox := tail} (G.reverse e) (.connect l)
        (G.reverse e) level core mode := by
  obtain ⟨l,t,tail,event,head,done⟩ := completed
  obtain ⟨level,core,mode,staged,origin⟩ := completed_connect_stages_reply run event head done
  exact ⟨l,t,tail,level,core,mode,event,head,staged,origin⟩

section Fair

variable [Countable Node] [Countable Port]

/-- A pending request with a ready port eventually joins under fair
transport and handling, provided the recipient remains nonhalted. -/
theorem fair_pending_ready_join_completes
    (fair : r.IsFairExecution (tasks G)) {e n}
    (pending : PendingJoin G (r.stateAt n) e)
    (ready : (r.stateAt n (.inl (G.target e))).status (G.reverse e) ≠ .basic)
    (senderLive : ∀ h ≥ n, (r.stateAt h (.inl (G.source e))).stopped = false)
    (receiverLive : ∀ h ≥ n, (r.stateAt h (.inl (G.target e))).stopped = false)
    (receiverActive : ∀ h ≥ n, (r.stateAt h (.inl (G.target e))).phase ≠ .halted) :
    ∃ b ≥ n, JoinCompletedBefore G r e b := by
  have finish {k l : Nat} (after : n ≤ k)
      (buffered : (G.reverse e,Packet.connect l) ∈ (r.stateAt k (.inl (G.target e))).inbox) :
      ∃ b ≥ n, JoinCompletedBefore G r e b := by
    obtain ⟨j,kj,t,tail,event,head,done⟩ := fair_buffered_connect_completes_at_nonbasic fair buffered
      (nonbasic_persists fair.1.2 after ready)
      (fun h later => receiverLive h (after.trans later))
      (fun h later => receiverActive h (after.trans later))
    exact ⟨j+1,(after.trans kj).trans (Nat.le_succ _),j,Nat.lt_succ_self _,l,t,tail,event,head,done⟩
  have delivered {d l : Nat} {u} (event : r.events.get? d = some (.receive e (.connect l),u)) :
      ∃ b ≥ n, JoinCompletedBefore G r e b := by
    let k := max n (d+1)
    have nk : n ≤ k := le_max_left ..
    have dk : d < k := (Nat.lt_succ_self _).trans_le (le_max_right ..)
    rcases received_connect_pending_or_completed fair.1 event dk with buffered |
      ⟨j,_,before,t,tail,service,head,done⟩
    · exact finish nk buffered
    · exact ⟨k,nk,j,before,l,t,tail,service,head,done⟩
  obtain ⟨l,queued | wire | buffered⟩ := pending
  · obtain ⟨_,flush⟩ := fair_live_outbox_flush fair senderLive
    obtain ⟨a,_,t,sent,d,_,u,event,_⟩ := flush.member_sent_and_received queued
    exact delivered event
  · obtain ⟨a,_,t,sent⟩ := wire_packet_has_prior_send fair.1 wire
    obtain ⟨d,_,u,event,_⟩ :=
      PointToPoint.network_send_eventually_received (endpoints G) (processTasks G) r e fair sent
    exact delivered event
  · exact finish le_rfl buffered

/-- Bilaterally marked links whose endpoints stay externally live and
nonhalted eventually appear in the completed graph. -/
theorem fair_bilateral_branch_eventually_commits (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (fair : r.IsFairExecution (tasks W.toLinks)) {e n}
    (left : HasBranch (r.stateAt n) (W.source e) e)
    (right : HasBranch (r.stateAt n) (W.target e) (W.reverse e))
    (live : ∀ h ≥ n, ∀ i, (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h ≥ n, ∀ i, i = W.source e ∨ i = W.target e →
      (r.stateAt h (.inl i)).phase ≠ .halted) :
    ∃ b ≥ n, (CompletedJoinGraph W r b).Adj (W.source e) (W.target e) := by
  rcases branch_has_pending_or_completed_join fair.1 left with pending | forward | backward
  · have ready : (r.stateAt n (.inl (W.target e))).status (W.reverse e) ≠ .basic :=
      fun basic => Status.noConfusion (right.symm.trans basic)
    obtain ⟨b,after,done⟩ := fair_pending_ready_join_completes fair pending ready
      (fun h later => live h later _) (fun h later => live h later _)
      (fun h later => active h later _ (Or.inr rfl))
    exact ⟨b,after,Or.inl ⟨e,rfl,rfl,done⟩⟩
  · exact ⟨n,le_rfl,Or.inl ⟨e,rfl,rfl,forward⟩⟩
  · exact ⟨n,le_rfl,Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,backward⟩⟩

end Fair


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSCompletedJoinGraph
import DistributedAlgorithms.IOA.AsyncGHSQuiescentInbox
import DistributedAlgorithms.IOA.AsyncGHSBranchCutBasic
import DistributedAlgorithms.IOA.AsyncGHSAcceptTraffic
import DistributedAlgorithms.IOA.AsyncGHSBestHopWitness

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem level_ordered_or_drops {i a n} (ordered : a ≤ n) :
    (r.stateAt a (.inl i)).level ≤ (r.stateAt n (.inl i)).level ∨
      LevelDropsBetween r i a n := by
  induction ordered with
  | refl => exact Or.inl le_rfl
  | @step k before ih =>
    rcases ih with monotone | ⟨j,aj,jk,drop⟩
    · rcases le_or_gt (r.stateAt k (.inl i)).level (r.stateAt (k+1) (.inl i)).level with
        steady | drop
      · exact Or.inl (monotone.trans steady)
      · exact Or.inr ⟨k,before,Nat.lt_succ_self k,drop⟩
    · exact Or.inr ⟨j,aj,jk.trans (Nat.lt_succ_self k),drop⟩

/-- The exact Test history of a Connect whose tag is too high for
the receiving observation. -/
def JoinLevelObstruction (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port)
    (l stage observation : Nat) : Prop :=
  ∃ j < stage, ∃ x : AcceptExchange G r j (G.source e) e,
    LevelDropsBetween r (G.target e) x.replyService observation ∨
    (x.testLevel < l ∧
      ∃ k, x.testSend ≤ k ∧ k < j ∧ ∃ u p tag core tail,
        r.events.get? k = some (.internal (G.source e) (),u) ∧
        (r.stateAt k (.inl (G.source e))).inbox = (p,.initiate tag core .settled) :: tail ∧
        (r.stateAt k (.inl (G.source e))).testing = some e)

/-- When a Connect was selected on a Basic port, its advertised level
cannot exceed a later receiving level unless the receiver's level
dropped or the sender inherited its exact Test through a settled
installation before servicing the Accept. -/
theorem staged_basic_connect_level_or_stale_probe
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {q a n e l t}
    (event : r.events.get? q = some (a,t)) (later : q ≤ n)
    (absent : (e,Packet.connect l) ∉ (r.stateAt q (.inl (W.source e))).outbox)
    (staged : (e,Packet.connect l) ∈ (t (.inl (W.source e))).outbox)
    (basic : (r.stateAt q (.inl (W.source e))).status e = .basic)
    (counts : ∀ k ≤ q, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    l ≤ (r.stateAt n (.inl (W.target e))).level ∨
      JoinLevelObstruction W.toLinks r e l q n := by
  have chosen (best : (r.stateAt q (.inl (W.source e))).bestHop = some e)
      (tag : l = (r.stateAt q (.inl (W.source e))).level) :
      l ≤ (r.stateAt n (.inl (W.target e))).level ∨ JoinLevelObstruction W.toLinks r e l q n := by
    obtain ⟨j,jq,u,tail,service,stable,accept | report⟩ := best_hop_has_uninterrupted_origin run best
    · have mem : (e,Packet.accept) ∈ (r.stateAt j (.inl (W.source e))).inbox :=
        accept.1 ▸ List.mem_cons_self ..
      have priorBasic : (r.stateAt j (.inl (W.source e))).status e = .basic := by
        by_contra nonbasic
        exact nonbasic_persists run.2 jq.le nonbasic basic
      obtain ⟨x,requires⟩ := buffered_basic_accept_tag_change_requires_settled run mem priorBasic
        (fun k kj => counts k (kj.trans jq.le))
      have tagAtAccept : l = (r.stateAt j (.inl (W.source e))).level :=
        tag.trans (metadata_preserved_without_installation run jq.le stable).2.1
      have prior : x.replyService < j := x.timeSend.trans (x.timeDelivery.trans x.timeBuffered)
      have replyLevel := wake_keeps_level_of_sleep_zero (ports := W.incident (W.target e))
        (w := W.weight) (s := {r.stateAt x.replyService (.inl (W.target e)) with inbox := x.replyTail})
        (fun sleeping => coreless_level_invariant.stateAt run x.replyService (W.target e)
          (sleeping_core_invariant.stateAt run x.replyService (W.target e) sleeping))
      have ready : x.testLevel ≤ (r.stateAt x.replyService (.inl (W.target e))).level :=
        replyLevel ▸ x.replyReady
      rcases level_ordered_or_drops (r := r) (i := W.target e) ((prior.trans jq).le.trans later) with
        conserved | dropped
      · by_cases bounded : l ≤ (r.stateAt n (.inl (W.target e))).level
        · exact Or.inl bounded
        · have stale : x.testLevel < l := (ready.trans conserved).trans_lt (Nat.lt_of_not_ge bounded)
          have changed : (r.stateAt j (.inl (W.source e))).level ≠ x.testLevel :=
            fun same => stale.ne (same.symm.trans tagAtAccept.symm)
          exact Or.inr ⟨j,jq,x,Or.inr ⟨stale,requires (Or.inl changed)⟩⟩
      · exact Or.inr ⟨j,jq,x,Or.inl dropped⟩
    · obtain ⟨v,head,nonparent,weight⟩ := report
      have nonbasic := inbox_report_uses_nonbasic_port run (head ▸ List.mem_cons_self ..)
      exact (nonbasic_persists run.2 jq.le nonbasic basic).elim
  rcases actual_connect_generation run event absent staged with ⟨_,wake⟩ |
    ⟨p,msg,tail,_,_,cause⟩
  · exact Or.inl (wake.2.2.symm ▸ Nat.zero_le _)
  · cases cause with
    | wakingConnect woke | wakingTest woke => exact Or.inl (woke.2.2.symm ▸ Nat.zero_le _)
    | parentReport route | changeRoot route => exact chosen route.1 route.2.2

/-- The relevant physical Initiate was a relay if no Connect had
completed on this undirected link at the later observation. -/
private theorem earlier_initiate_on_uncompleted_link_is_relay
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n p a l f mode t}
    (sent : r.events.get? a = some (.send p (.initiate l f mode),t)) (earlier : a < n)
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p)) :
    ∃ j < a, ∃ u q tail, q ≠ p ∧ r.events.get? j = some (.internal (W.source p) (),u) ∧
      (r.stateAt j (.inl (W.source p))).inbox = (q,.initiate l f mode) :: tail := by
  obtain ⟨j,ja,u,event,_,relay | ⟨tag,tail,head,done,_⟩⟩ := sent_initiate_handler_cases run sent
  · obtain ⟨_,q,tail,different,head⟩ := relay
    exact ⟨j,ja,u,q,tail,different,event,head⟩
  · apply (uncompleted (Or.inr ⟨W.reverse p,W.source_reverse p,W.target_reverse p,
        j,ja.trans earlier,tag,?_⟩)).elim
    simpa only [W.target_reverse,W.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source p) p tag j from ⟨u,tail,event,head,done⟩)

/-- In a Branch forest, an Initiate path between the endpoints of a
marked edge must use a physical Initiate across that very link. -/
private theorem initiated_connection_uses_branch_link
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e j n} (earlier : j ≤ n)
    (path : InitiatedConnected W.toLinks r j (W.source e) (W.target e))
    (branch : (BranchGraph W (r.stateAt n)).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ p, (p = e ∨ p = W.reverse e) ∧ ∃ a < j, ∃ l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode),t) := by
  classical
  let H := BranchGraph W (r.stateAt n)
  let C := H.deleteEdges {s(W.source e,W.target e)}
  have disconnected : ¬ C.Reachable (W.source e) (W.target e) :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) branch)
  by_contra! none
  apply disconnected
  suffices paths : ∀ {x y}, InitiatedConnected W.toLinks r j x y → C.Reachable x y from paths path
  intro x y traced
  induction traced with
  | rel x y relation =>
    have marked := branch_graph_mono W run.2 earlier (initiated_edge_in_branch_graph W run relation)
    apply (deleteEdges_adj.mpr ⟨marked,?_⟩).reachable
    intro edgeEquality
    obtain ⟨p,source,target,a,aj,l,f,mode,t,sent⟩ := relation
    have either : p = e ∨ p = W.reverse e := by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp edgeEquality) with ⟨sx,ty⟩ | ⟨sx,ty⟩
      · exact Or.inl (onePort (source.trans sx) (target.trans ty))
      · exact Or.inr (onePort (source.trans (sx.trans (W.source_reverse e).symm))
          (target.trans (ty.trans (W.target_reverse e).symm)))
    exact none p either a aj l f mode t sent
  | refl => exact Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- A rejected direction of a first completed link has already
carried a physical Initiate relay on that undirected link. The
actual rejection records the older episode and occurs after the
relay's physical send. -/
theorem rejected_direction_of_first_join_has_earlier_relay
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e h n} (ordered : h ≤ n)
    (rejected : (r.stateAt h (.inl (W.source e))).status e = .rejected)
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ k < h, ∃ p, (p = e ∨ p = W.reverse e) ∧ ∃ a < k, ∃ l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode),t) ∧
      ∃ j < a, ∃ u q tail, q ≠ p ∧ r.events.get? j = some (.internal (W.source p) (),u) ∧
        (r.stateAt j (.inl (W.source p))).inbox = (q,.initiate l f mode) :: tail := by
  obtain ⟨k,kh,t,msg,tail,event,_,head,cause⟩ := rejected_mark_has_basic_origin run rejected
  have path := rejection_service_already_connects_endpoints W run distinct ⟨t,event⟩ head cause
  have branch : (BranchGraph W (r.stateAt n)).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,complete.sender_branch run⟩
  have kn := kh.le.trans ordered
  obtain ⟨p,which,a,ak,l,f,mode,v,sent⟩ :=
    initiated_connection_uses_branch_link W run onePort kn path branch forest
  have absent : ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) := by
    rcases which with rfl | rfl
    · exact fresh
    · intro reverse
      simp only [W.source_reverse,W.target_reverse] at reverse
      exact fresh reverse.symm
  exact ⟨k,kh,p,which,a,ak,l,f,mode,v,sent,
    earlier_initiate_on_uncompleted_link_is_relay W run sent (ak.trans_le kn) absent⟩

/-- A first completed join whose tag is above the recipient's level
has a rejected staging port with a concrete prior opposite request,
or a concrete stale-probe obstruction. The opposite request was
still pending when the incoming Connect was staged. -/
theorem first_completed_join_level_or_obstruction
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n e} (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    ∃ l q a d t u stageAction stageState tail,
      q < a ∧ a < d ∧ d < n ∧
      r.events.get? q = some (stageAction,stageState) ∧
      (e,Packet.connect l) ∉ (r.stateAt q (.inl (W.source e))).outbox ∧
      (e,Packet.connect l) ∈ (stageState (.inl (W.source e))).outbox ∧
      r.events.get? a = some (.send e (.connect l),t) ∧
      r.events.get? d = some (.receive e (.connect l),u) ∧
      (r.stateAt n (.inl (W.target e))).inbox = (W.reverse e,.connect l) :: tail ∧
      (l ≤ (r.stateAt n (.inl (W.target e))).level ∨
        ((r.stateAt q (.inl (W.source e))).status e = .rejected ∧
          PendingJoin W.toLinks (r.stateAt q) (W.reverse e)) ∨
        JoinLevelObstruction W.toLinks r e l q n) := by
  obtain ⟨l,a,d,t,u,tail,_,ad,dn,sent,received,_,_,_,head⟩ := complete.wire_origin run
  obtain ⟨q,qa,stageAction,stageState,stage,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have post : r.stateAt (q+1) = stageState := by simp only [Path.stateAt,stage]
  have queued := post ▸ (window (q+1) (Nat.lt_succ_self q) qa).1
  refine ⟨l,q,a,d,t,u,stageAction,stageState,tail,qa,ad,dn,stage,absent,queued,sent,received,head,?_⟩
  have qn := (qa.trans (ad.trans dn)).le
  have localUnmarked : ¬ HasBranch (r.stateAt q) (W.source e) e :=
    connect_generation_requires_unselected run stage absent queued
  cases status : (r.stateAt q (.inl (W.source e))).status e with
  | basic =>
    exact (staged_basic_connect_level_or_stale_probe W run stage qn absent queued status
      (fun k kq => counts k (kq.trans qn))).imp_right Or.inr
  | branch => exact (localUnmarked status).elim
  | rejected =>
    have path := rejected_port_endpoints_branch_connected W run distinct status
    have opposite : HasBranch (r.stateAt q) (W.target e) (W.reverse e) := by
      by_contra unmarked
      exact later_mark_closes_branch_cycle W run.2 onePort path localUnmarked unmarked qn
        (Or.inl (complete.sender_branch run)) forest
    have reverse : HasBranch (r.stateAt q) (W.source (W.reverse e)) (W.reverse e) := by
      simpa only [W.source_reverse] using opposite
    rcases branch_has_pending_or_completed_join run reverse with pending | reversed | forward
    · exact Or.inr (Or.inl ⟨rfl,pending⟩)
    · exact (fresh ((completed_join_graph_mono W qn)
        (Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,reversed⟩))).elim
    · rw [W.reverse_reverse] at forward
      exact (fresh ((completed_join_graph_mono W qn) (Or.inl ⟨e,rfl,rfl,forward⟩))).elim


end DistributedAlgorithms.GHS.Protocol


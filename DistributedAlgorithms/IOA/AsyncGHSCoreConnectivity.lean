import DistributedAlgorithms.IOA.AsyncGHSCoreOrigin
import DistributedAlgorithms.IOA.AsyncGHSTestNamed
import DistributedAlgorithms.IOA.AsyncGHSTrafficView

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

/-- The directed edges that have physically sent an Initiate before an index.
Its equivalence closure is an auxiliary connectivity relation over history. -/
def InitiatedEdge (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) (i j : Node) : Prop :=
  ∃ e, G.source e = i ∧ G.target e = j ∧
    ∃ k < n, ∃ l f m t, r.events.get? k = some (.send e (.initiate l f m),t)

abbrev InitiatedConnected (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  Relation.EqvGen (InitiatedEdge G r n)

/-- A core name attaches a vertex to both endpoints of an actual weighted edge
whose weight is that name, using earlier Initiate transmissions. -/
def CoreAttached (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) (i : Node) (f : Nat) : Prop :=
  ∃ e, G.weight e = f ∧ InitiatedEdge G r n (G.source e) (G.target e) ∧
    InitiatedConnected G r n i (G.source e) ∧
    InitiatedConnected G r n i (G.target e)

variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem edge_mono {m n : Nat} (before : m ≤ n) :
    InitiatedEdge G r m ≤ InitiatedEdge G r n := by
  intro u v edge
  obtain ⟨e,src,dst,k,earlier,l,f,mode,t,sent⟩ := edge
  exact ⟨e,src,dst,k,earlier.trans_le before,l,f,mode,t,sent⟩

/-- Paths in the physical Initiate-send history persist as events are appended. -/
theorem initiated_path_persists {m n : Nat} {i j : Node} (before : m ≤ n)
    (connected : InitiatedConnected G r m i j) : InitiatedConnected G r n i j :=
  Relation.EqvGen.mono (edge_mono before) i j connected

private theorem CoreAttached.mono {m n : Nat} {i : Node} {f : Nat}
    (attached : CoreAttached G r m i f) (before : m ≤ n) : CoreAttached G r n i f := by
  obtain ⟨e,weight,edge,src,dst⟩ := attached
  exact ⟨e,weight,edge_mono before _ _ edge,initiated_path_persists before src,initiated_path_persists before dst⟩

private theorem CoreAttached.transfer {n : Nat} {i j : Node} {f : Nat}
    (attached : CoreAttached G r n j f) (connected : InitiatedConnected G r n i j) :
    CoreAttached G r n i f := by
  obtain ⟨e,weight,edge,src,dst⟩ := attached
  exact ⟨e,weight,edge,.trans _ _ _ connected src,.trans _ _ _ connected dst⟩

private theorem real_initiate_edge {n k : Nat} {e : Port} {l f : Nat} {m : Mode}
    {t : Config Node Port} (before : k < n)
    (sent : r.events.get? k = some (.send e (.initiate l f m),t)) :
    InitiatedEdge G r n (G.source e) (G.target e) :=
  ⟨e,rfl,rfl,k,before,l,f,m,t,sent⟩

private def StoredAnchors (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) : Prop :=
  ∀ i f, (r.stateAt n (.inl i)).core = some f → CoreAttached G r n i f

-- The original announcement has only been staged. Its own send will supply
-- the last edge of the attachment, while relays already have an attachment.
private def StagedAnchors (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) : Prop :=
  ∀ i e l f m, (e, Packet.initiate l f m) ∈ (r.stateAt n (.inl i)).outbox →
    CoreAttached G r n i f ∨ (G.source e = i ∧ G.weight e = f)

variable [DecidableEq Node] [DecidableEq Port]

private theorem inbox_initiate_attaches (run : r.IsExecution (network G))
    {n : Nat} (earlier : ∀ j < n, StagedAnchors G r j)
    {i p l f m} (mem : (p,Packet.initiate l f m) ∈ (r.stateAt n (.inl i)).inbox) :
    CoreAttached G r n i f := by
  obtain ⟨owner,k,receiveEarlier,t,received⟩ := inbox_packet_has_receive run n mem
  obtain ⟨j,sendEarlier,u,sent,_⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  have before := sendEarlier.trans receiveEarlier
  have edge := real_initiate_edge (G := G) before sent
  have connected : InitiatedConnected G r n (G.source (G.reverse p)) (G.target (G.reverse p)) :=
    .rel _ _ edge
  have target : G.target (G.reverse p) = i := (G.target_reverse p).trans owner
  rw [target] at connected
  rcases earlier j before _ _ _ _ _ (sent_packet_in_outbox run sent) with attached | ⟨_,name⟩
  · exact (attached.mono before.le).transfer (.symm _ _ connected)
  · exact ⟨G.reverse p,name,edge,.symm _ _ connected,target.symm ▸ Relation.EqvGen.refl i⟩

private theorem all_anchors (run : r.IsExecution (network G)) (n : Nat) :
    StoredAnchors G r n ∧ StagedAnchors G r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro i f stored
      cases n with
      | zero =>
        have init : r.start (.inl i) = initial := run.1 (.inl i)
        simp [Path.stateAt,init,initial] at stored
      | succ k =>
        have retain (old : (r.stateAt k (.inl i)).core = some f) :
            CoreAttached G r (k+1) i f :=
          ((ih k (Nat.lt_succ_self k)).1 i f old).mono (Nat.le_succ k)
        cases event : r.events.get? k with
        | none =>
          exact retain (by simpa only [Path.stateAt,event] using stored)
        | some hit =>
          obtain ⟨a,t⟩ := hit
          have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
            (run.2 k a t event).2 (.inl i)
          have present : (t (.inl i)).core = some f := by
            simpa only [Path.stateAt,event] using stored
          unfold Participates at part
          split at part
          · exact retain (part ▸ present)
          · obtain ⟨old,_⟩ | ⟨p,mode,tail,_,head⟩ :=
              (local_core_cases part (sleeping_core_invariant.stateAt run k i)).2 f present
            · exact retain old
            · exact (inbox_initiate_attaches run (fun j earlier => (ih j (earlier.trans
                (Nat.lt_succ_self k))).2) (head ▸ List.mem_cons_self ..)).mono (Nat.le_succ k)
    · intro i e l f m queued
      obtain ⟨j,previous,t,p,packet,tail,_,head,cause⟩ := queued_initiate_has_origin run n queued
      have mem : (p,packet) ∈ (r.stateAt j (.inl i)).inbox := head ▸ List.mem_cons_self ..
      cases cause with
      | forward =>
        exact Or.inl ((inbox_initiate_attaches run (fun k earlier =>
          (ih k (earlier.trans previous)).2) mem).mono previous.le)
      | absorb _ core =>
        have well : SleepingCore {r.stateAt j (.inl i) with inbox := tail} :=
          sleeping_core_invariant.stateAt run j i
        have earlier := (wake_stored_core well core).1
        exact Or.inl (((ih j previous).1 i _ earlier).mono previous.le)
      | announce =>
        exact Or.inr ⟨(inbox_packet_has_receive run j mem).1,rfl⟩

theorem stored_core_attached (run : r.IsExecution (network G)) {n i f}
    (stored : (r.stateAt n (.inl i)).core = some f) : CoreAttached G r n i f :=
  (all_anchors run n).1 i f stored

private theorem queued_test_attached (run : r.IsExecution (network G)) {n i e l f}
    (queued : (e,Packet.test l (some f)) ∈ (r.stateAt n (.inl i)).outbox) :
    CoreAttached G r n i f := by
  suffices all : ∀ tag, (e,Packet.test l tag) ∈ (r.stateAt n (.inl i)).outbox →
      ∀ name, tag = some name → CoreAttached G r n i name by
    exact all _ queued f rfl
  intro tag mem
  obtain ⟨j,previous,t,p,packet,tail,_,head,cause⟩ := pending_test_has_probe_origin run n mem
  cases cause with
  | initiate =>
    intro name eq
    cases eq
    exact (inbox_initiate_attaches run (fun k _ => (all_anchors run k).2)
      (head ▸ List.mem_cons_self ..)).mono previous.le
  | reject =>
    intro name eq
    exact (stored_core_attached run eq).mono previous.le
  | crossed =>
    intro name eq
    have well : SleepingCore {r.stateAt j (.inl i) with inbox := tail} :=
      sleeping_core_invariant.stateAt run j i
    exact (stored_core_attached run (wake_stored_core well eq).1).mono previous.le

/-- A Test in any of the three traffic stages retains an attachment of its
source to the core edge associated with the Test's advertised name. -/
theorem pending_test_source_attached (run : r.IsExecution (network G)) {n p l f}
    (pending : Packet.test l (some f) ∈ pendingOn G (r.stateAt n) p) :
    CoreAttached G r n (G.source p) f := by
  obtain ⟨j,before,queued⟩ := pending_packet_was_staged G run n pending
  exact (queued_test_attached run queued).mono before

omit [DecidableEq Node] [DecidableEq Port] in
private theorem attachments_share_edge (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {n i j f}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (left : CoreAttached W.toLinks r n i f) (right : CoreAttached W.toLinks r n j f) :
    InitiatedConnected W.toLinks r n i j := by
  obtain ⟨e,leq,_,src,_⟩ := left
  obtain ⟨p,peq,_,rsrc,rdst⟩ := right
  have edge (q : Port) : s(W.source q, W.target q) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩
  have same : s(W.source e,W.target e) = s(W.source p,W.target p) := by
    apply distinct (edge e) (edge p)
    rw [← W.correct_weight,← W.correct_weight,leq,peq]
  rcases Sym2.eq_iff.mp same with ⟨source,_⟩ | ⟨source,_⟩
  · exact .trans _ _ _ src (source.symm ▸ Relation.EqvGen.symm _ _ rsrc)
  · exact .trans _ _ _ src (source.symm ▸ Relation.EqvGen.symm _ _ rdst)

/-- A pending Test whose name matches its receiver joins vertices attached
to the same weighted edge. The path uses actual earlier Initiate sends. -/
theorem matching_test_endpoints_connected (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {n p l f}
    (pending : Packet.test l f ∈ pendingOn W.toLinks (r.stateAt n) p)
    (same : f = (r.stateAt n (.inl (W.target p))).core) :
    InitiatedConnected W.toLinks r n (W.source p) (W.target p) := by
  cases f with
  | none =>
    obtain ⟨j,_,queued⟩ := pending_packet_was_staged W.toLinks run n pending
    exact (queued_test_has_name run queued rfl).elim
  | some name =>
    exact attachments_share_edge W distinct (pending_test_source_attached run pending)
      (stored_core_attached run same.symm)

/-- An abstract partition that already includes every earlier Initiate
edge inherits matching-core Test membership. -/
theorem matching_test_same_fragment (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n p l f} {fragment : Node → Node}
    (edges : ∀ i j, InitiatedEdge W.toLinks r n i j → fragment i = fragment j)
    (pending : Packet.test l f ∈ pendingOn W.toLinks (r.stateAt n) p)
    (same : f = (r.stateAt n (.inl (W.target p))).core) :
    fragment (W.source p) = fragment (W.target p) := by
  have mapped {i j : Node} (connected : InitiatedConnected W.toLinks r n i j) :
      fragment i = fragment j := by
    induction connected with
    | rel i j edge => exact edges i j edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  exact mapped (matching_test_endpoints_connected W run distinct pending same)


end DistributedAlgorithms.GHS.Protocol


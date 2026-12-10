import DistributedAlgorithms.IOA.AsyncGHSOutboxTestOrder
import DistributedAlgorithms.IOA.AsyncGHSFirstCoreImportStaging

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Port] in
private theorem probe_appends_without_initiate
    (s : State Port) (ports : List Port) (weight : Port → Nat)
    (e : Port) (level core : Nat) (mode : Mode) :
    ∃ extra, (probe ports weight s).outbox = s.outbox ++ extra ∧
      (e,Packet.initiate level core mode) ∉ extra := by
  unfold probe
  split
  · unfold relayReport
    split
    · split
      · exact ⟨[],by simp,by simp⟩
      · rename_i port _
        exact ⟨[(port,.report s.bestWeight)],rfl,by simp⟩
    · exact ⟨[],by simp,by simp⟩
  · rename_i port _
    exact ⟨[(port,.test s.level s.core)],rfl,by simp⟩

private theorem forwarded_initiate_has_test_free_prefix
    {s : State Port} {ports : List Port} {weight : Port → Nat}
    {input e test : Port} {level name tag : Nat} {mode : Mode} {testCore : Option Nat}
    (empty : s.outbox = [])
    (queued : (e,Packet.initiate level name mode) ∈
        (receiveInitiate ports weight s input level name mode).outbox) :
    ∃ pre rest, (receiveInitiate ports weight s input level name mode).outbox =
        pre ++ (e,Packet.initiate level name mode) :: rest ∧
      (test,Packet.test tag testCore) ∉ pre := by
  let batch := (ports.filter fun p => p != input && s.status p == .branch).map
    (fun p => (p,Packet.initiate level name mode))
  have broadcast : ∃ suffix, (receiveInitiate ports weight s input level name mode).outbox =
        batch ++ suffix ∧ (e,Packet.initiate level name mode) ∉ suffix := by
    cases mode with
    | settled => exact ⟨[],by simp [receiveInitiate,batch,empty],by simp⟩
    | searching =>
      unfold receiveInitiate
      simp only [ite_true]
      obtain ⟨suffix,appended,noInit⟩ :=
        probe_appends_without_initiate _ ports weight e level name .searching
      exact ⟨suffix,by simpa [batch,empty] using appended,noInit⟩
  obtain ⟨suffix,outgoing,noInit⟩ := broadcast
  have inBatch : (e,Packet.initiate level name mode) ∈ batch := by
    rw [outgoing] at queued
    exact (List.mem_append.mp queued).resolve_right noInit
  obtain ⟨pre,rest,splitBatch⟩ := List.append_of_mem inBatch
  refine ⟨pre,rest ++ suffix,by rw [outgoing,splitBatch,List.append_assoc,List.cons_append],?_⟩
  intro bad
  have inWhole : (test,Packet.test tag testCore) ∈ batch :=
    splitBatch ▸ List.mem_append_left _ bad
  obtain ⟨x,_,clash⟩ := List.mem_map.mp inWhole
  cases (congrArg Prod.snd clash)

/-- Before the connecting service, a physical Test from the relaying
node cannot overtake its staged import. The prefix assumptions would
force that earlier outgoing Initiate to use an already completed cut. -/
theorem probe_before_preconnection_relay
    (run : r.IsExecution (network W.toLinks))
    {e input test : Port} {stage h a level name tag : Nat} {testCore : Option Nat}
    {mode : Mode} {t u : Config Node Port} {tail : List (Port × Packet)}
    (handled : r.events.get? stage = some (.internal (W.target e) (),t))
    (head : (r.stateAt stage (.inl (W.target e))).inbox = (input,.initiate level name mode) :: tail)
    (queued : (W.reverse e,Packet.initiate level name mode) ∈
      (r.stateAt (stage+1) (.inl (W.target e))).outbox)
    (sent : r.events.get? a = some (.send test (.test tag testCore),u))
    (sameNode : W.source test = W.target e)
    (testBeforeCut : a < h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h) :
    a < stage := by
  by_contra! stageLe
  have strict : stage < a := by
    apply lt_of_le_of_ne stageLe
    intro same
    rw [same] at handled
    have clash := congrArg Prod.fst (Option.some.inj (handled.symm.trans sent))
    cases clash
  have part : Participates (process W.toLinks (W.target e)) (r.stateAt stage (.inl (W.target e)))
      (.internal (W.target e) ()) (t (.inl (W.target e))) :=
    (run.2 stage _ t handled).2 (.inl (W.target e))
  have move : localStep W.toLinks (W.target e) (r.stateAt stage (.inl (W.target e)))
      (.internal (W.target e) ()) (t (.inl (W.target e))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have empty := move.2.2.2.2.1
  have post : r.stateAt (stage+1) = t := by simp only [Path.stateAt,handled]
  rw [post,service_head_effect run.2 handled head] at queued
  change (W.reverse e,Packet.initiate level name mode) ∈
    (receiveInitiate (W.incident (W.target e)) W.weight
      {r.stateAt stage (.inl (W.target e)) with inbox := tail} input level name mode).outbox at queued
  obtain ⟨pre,rest,prefixEq,noTest⟩ :=
    forwarded_initiate_has_test_free_prefix
      (s := {r.stateAt stage (.inl (W.target e)) with inbox := tail})
      (test := test) (tag := tag) (testCore := testCore) empty queued
  have start : (r.stateAt (stage+1) (.inl (W.source test))).outbox =
      pre ++ (W.reverse e,Packet.initiate level name mode) :: rest := by
    rw [sameNode,post,service_head_effect run.2 handled head]
    exact prefixEq
  have different : (test,Packet.test tag testCore) ≠ (W.reverse e,Packet.initiate level name mode) := by
    intro conflict
    cases (congrArg Prod.snd conflict)
  obtain ⟨b,_,ba,v,prior⟩ := queued_prefix_precedes_test run sent strict start noTest different
  have bh := ba.trans testBeforeCut
  have adjacent := completed_join_graph_mono W bh.le (linked b bh (W.reverse e) level name mode v prior)
  rw [W.source_reverse,W.target_reverse] at adjacent
  exact fresh adjacent.symm

/-- The import sender's preconnection Test is physically sent before
a preconnection relay. When the Test is live through the first
connection, the relay necessarily installs settled mode. -/
theorem FirstCoreEntryAcrossCut.early_relay_after_sender_probe
    (run : r.IsExecution (network W.toLinks))
    {e q test : Port} {h anchor observed core cutoff : Nat}
    (entry : FirstCoreEntryAcrossCut W r e anchor observed core)
    (orientation : q = e ∨ q = W.reverse e)
    (join : CertifiedOverlapConnect W r q h)
    (probe : LiveProbeBefore W.toLinks r test cutoff)
    (sameNode : W.source test = W.target e)
    (testBeforeCut : probe.sendAt < h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h)
    (counts : ∀ k ≤ h, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (after : h < entry.sendAt) :
    ∃ stage < entry.sendAt, ∃ state,
      r.events.get? stage = some (.internal (W.target e) (),state) ∧
      (h ≤ stage ∨ (stage < h ∧ q = W.reverse e ∧ join.sendAt < stage ∧
        probe.sendAt < stage ∧ (h ≤ cutoff → entry.mode = .settled))) := by
  obtain ⟨stage,before,state,handled,window,ordered⟩ :=
    entry.staging_at_or_after_cut_or_earlier_request run orientation join fresh linked after
  refine ⟨stage,before,state,handled,?_⟩
  rcases ordered with later | ⟨early,direction,prior,input,tail,_,atHead,_⟩
  · exact Or.inl later
  · have generated := window (stage+1) (Nat.lt_succ_self stage) before
    have probeFirst := probe_before_preconnection_relay run handled atHead generated
      probe.sent sameNode testBeforeCut fresh linked
    refine Or.inr ⟨early,direction,prior,probeFirst,?_⟩
    intro liveThroughCut
    cases mode : entry.mode with
    | settled => rfl
    | searching =>
      have live := probe.live stage probeFirst.le (early.trans_le liveThroughCut)
      rw [sameNode] at live
      rw [mode] at atHead
      have post : r.stateAt (stage+1) = state := by simp only [Path.stateAt,handled]
      have next := post ▸ counts (stage+1) early
      exact (((searching_initiate_preserves_iff_no_owned_slot W.toLinks run handled atHead
        (counts stage early.le)).1 next) test sameNode live).elim


end DistributedAlgorithms.GHS.Protocol


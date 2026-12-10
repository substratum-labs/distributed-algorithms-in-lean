import DistributedAlgorithms.IOA.AsyncGHSReportedProbeWindow

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A real local installation that starts a search. -/
def SearchingInstallationAt
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (stage : Nat) : Prop :=
  ∃ t p level core tail, r.events.get? stage = some (.internal i (),t) ∧
    (r.stateAt stage (.inl i)).inbox = (p,.initiate level core .searching) :: tail

/-- The last searching Initiate before a physical Test, including its
actual FIFO send and delivery. A later settled installation may occur
without starting a new search. -/
structure TestSearchOrigin (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (testSend : Nat) where
  installation : Nat
  input : Port
  level : Nat
  core : Nat
  tail : List (Port × Packet)
  installedState : Config Node Port
  sendAt : Nat
  deliverAt : Nat
  sendState : Config Node Port
  deliverState : Config Node Port
  sendBeforeDelivery : sendAt < deliverAt
  deliveryBeforeInstallation : deliverAt < installation
  installationBeforeTest : installation < testSend
  sent : r.events.get? sendAt =
    some (.send (G.reverse input) (.initiate level core .searching),sendState)
  delivered : r.events.get? deliverAt =
    some (.receive (G.reverse input) (.initiate level core .searching),deliverState)
  ordinal : WireOccurrenceMatch r (G.reverse input) sendAt deliverAt
  installed : r.events.get? installation = some (.internal i (),installedState)
  head : (r.stateAt installation (.inl i)).inbox = (input,.initiate level core .searching) :: tail
  latest : ∀ h, installation < h → h < testSend → ¬ SearchingInstallationAt r i h

theorem physical_test_has_latest_search_origin
    (run : r.IsExecution (network G)) {n e l f t}
    (test : r.events.get? n = some (.send e (.test l f),t))
    (counts : ∀ j < n, ProbeMessageInvariant G (r.stateAt j)) :
    Nonempty (TestSearchOrigin G r (G.source e) n) := by
  classical
  let i := G.source e
  have start : (r.stateAt 0 (.inl i)).testing = none := by
    have initialNode : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,initialNode,initial]
  have live := sent_test_matches_slot run test
  let atSearch := SearchingInstallationAt r i
  have found : ∃ h < n, atSearch h := by
    by_contra missing
    have empty := probe_slot_stays_empty_until_searching_installation run (Nat.zero_le n) start
      (fun j _ jn => counts j jn)
      (fun j _ jn t' p level core tail event head => missing ⟨j,jn,t',p,level,core,tail,event,head⟩)
    rw [empty] at live
    cases live
  obtain ⟨h,hn,occurs⟩ := found
  let installation := Nat.findGreatest atSearch (n-1)
  have installedBefore : installation < n := by
    have le := Nat.findGreatest_le (P := atSearch) (n-1)
    omega
  have latest (j : Nat) (after : installation < j) (jn : j < n) : ¬ SearchingInstallationAt r i j := by
    intro other
    exact (Nat.not_le_of_gt after) (Nat.le_findGreatest (Nat.le_sub_one_of_lt jn) other)
  obtain ⟨post,p,level,core,tail,event,head⟩ :=
    Nat.findGreatest_spec (Nat.le_sub_one_of_lt hn) occurs
  obtain ⟨d,dBefore,_,v,_,delivered⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a,aBefore,u,sent,ordinal⟩ := receive_has_wire_occurrence run delivered
  exact ⟨⟨installation,p,level,core,tail,post,a,d,u,v,aBefore,dBefore,installedBefore,
    sent,delivered,ordinal,event,head,latest⟩⟩

/-- Continuing occupancy on a real port excludes a new searching
installation throughout a prefix whose probe accounting still holds. -/
theorem live_probe_excludes_searching_installation
    (run : r.IsExecution (network G)) {e j}
    (live : (r.stateAt j (.inl (G.source e))).testing = some e)
    (before : ProbeMessageInvariant G (r.stateAt j))
    (after : ProbeMessageInvariant G (r.stateAt (j+1))) :
    ¬ SearchingInstallationAt r (G.source e) j := by
  rintro ⟨t,p,l,f,tail,event,head⟩
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have noSlot :=
    (searching_initiate_preserves_iff_no_owned_slot G run event head before).1 (post ▸ after)
  exact noSlot e rfl live

/-- A Report from a node with a continuous live Test cannot lie in
that Test's search epoch. Even Reports before the Test send must
precede its most recent searching installation. -/
theorem TestSearchOrigin.report_before_live_window_ends_precedes_search
    (run : r.IsExecution (network G)) {a b e tag old t}
    (test : r.events.get? a = some (.send e (.test tag old),t))
    (origin : TestSearchOrigin G r (G.source e) a)
    (live : ∀ h, a ≤ h → h ≤ b → (r.stateAt h (.inl (G.source e))).testing = some e)
    {j p value u} (report : r.events.get? j = some (.send p (.report value),u))
    (sameNode : G.source p = G.source e) (beforeEnd : j ≤ b)
    (counts : ∀ h, j < h → h < a → ProbeMessageInvariant G (r.stateAt h)) :
    j < origin.installation := by
  by_cases prior : j < a
  · obtain ⟨h,jh,ha,x,q,l,f,tail,event,head⟩ :=
      report_then_test_requires_searching_installation run prior report test sameNode.symm counts
    have byStart : h ≤ origin.installation := by
      by_contra! later
      have localHead : (r.stateAt h (.inl (G.source e))).inbox = (q,.initiate l f .searching) :: tail := by
        rw [← sameNode]
        exact head
      exact origin.latest h later ha ⟨x,q,l,f,tail,by simpa only [sameNode] using event,localHead⟩
    exact jh.trans_le byStart
  · have empty := (sent_report_has_ready_minimum run report).2.2.1
    rw [sameNode,live j (Nat.le_of_not_gt prior) beforeEnd] at empty
    cases empty


section MatchingFailure

variable {W : WeightedLinks Node Port}
variable {execution : Path (Config Node Port) (Action Node Port)}

/-- A matching-ready failure selects an actual live probe with a dated
search origin and an actual settled replacement. The selected requester
neither reports nor services a searching Initiate while that probe is
live. Its earlier Reports lie strictly before the probe's search. -/
theorem matching_ready_probe_failure_has_search_window
    (run : execution.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p l f tail t}
    (event : execution.events.get? n = some (.internal i (),t))
    (head : (execution.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (execution.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (execution.stateAt n (.inl i)).level)
    (same : f = (execution.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (execution.stateAt h))
    (linked : InitiatesUseCompletedLinks W execution n)
    (forest : (BranchGraph W (execution.stateAt n)).IsAcyclic)
    (earlier : ∀ h < n, BoundaryCertificate W execution h)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ e a old tag u, (e = p ∨ e = W.reverse p) ∧
      execution.events.get? a = some (.send e (.test tag (some old)),u) ∧
      ∃ k < n, ∃ core, ∃ entry : SettledProbeCoreEntry W.toLinks execution (W.source e) k core,
        ∃ origin : TestSearchOrigin W.toLinks execution (W.source e) a,
          a < k ∧ core ≠ old ∧
          (∀ h, a ≤ h → h ≤ k → (execution.stateAt h (.inl (W.source e))).testing = some e) ∧
          (∀ h, a ≤ h → h ≤ k → (execution.stateAt h (.inl (W.source e))).core = some old) ∧
          (∀ h, a ≤ h → h ≤ k → ¬ SearchingInstallationAt execution (W.source e) h) ∧
          (∀ h ≤ k, ∀ q value v, W.source q = W.source e →
            execution.events.get? h = some (.send q (.report value),v) → h < origin.installation) ∧
          ∃ oldEdge newEdge, W.weight oldEdge = old ∧ W.weight newEdge = core ∧
            ∃ overlap : FirstCoreOverlap W execution oldEdge newEdge (max a entry.sendAt),
              Nonempty (CertifiedOverlapConnect W execution overlap.port overlap.service) := by
  obtain ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,ak,changed,live,stays,oldEdge,newEdge,
    oldName,newName,overlap,_,_,certified⟩ :=
    matching_ready_probe_failure_has_live_certified_first_overlap run distinct onePort
      event head awake ready same counts linked forest earlier failure
  have an := ak.trans kn
  obtain ⟨origin⟩ := physical_test_has_latest_search_origin run sent
    (fun h ha => counts h (ha.trans an).le)
  refine ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,origin,ak,changed,live,stays,?_,?_,
    oldEdge,newEdge,oldName,newName,overlap,certified⟩
  · intro h ah hk
    exact live_probe_excludes_searching_installation run (live h ah hk)
      (counts h (hk.trans kn.le)) (counts (h+1) (Nat.succ_le_of_lt (hk.trans_lt kn)))
  · intro h hk q value v owner report
    exact origin.report_before_live_window_ends_precedes_search run sent live report owner hk
      (fun j _ ja => counts j (ja.trans an).le)

/-- Each crossed physical Test has its own search origin and a range
of continuously occupied slot states ending before the given event. -/
structure LiveProbeBefore (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (port : Port) (finish : Nat) where
  level : Nat
  core : Option Nat
  sendAt : Nat
  sendState : Config Node Port
  sent : r.events.get? sendAt = some (.send port (.test level core),sendState)
  origin : TestSearchOrigin G r (G.source port) sendAt
  before : sendAt < finish
  live : ∀ h, sendAt ≤ h → h < finish → (r.stateAt h (.inl (G.source port))).testing = some port

theorem LiveProbeBefore.report_precedes_search
    {net : Links Node Port} {trace : Path (Config Node Port) (Action Node Port)}
    (run : trace.IsExecution (network net)) {port finish}
    (probe : LiveProbeBefore net trace port finish)
    {h q value t} (report : trace.events.get? h = some (.send q (.report value),t))
    (sameNode : net.source q = net.source port) (before : h < finish)
    (counts : ∀ j, h < j → j < probe.sendAt → ProbeMessageInvariant net (trace.stateAt j)) :
    h < probe.origin.installation := by
  exact probe.origin.report_before_live_window_ends_precedes_search run probe.sent
    (fun j hj jn => probe.live j hj (jn.trans_lt (Nat.sub_one_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt probe.before)))))
    report sameNode (Nat.le_sub_one_of_lt before) counts

/-- Retain both crossed physical Test searches in the matching-ready
failure. The first sender's window reaches the earlier Accept service.
The opposite sender's window reaches the failing service. -/
theorem matching_ready_probe_failure_has_both_exact_search_windows
    (run : execution.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f tail t}
    (event : execution.events.get? n = some (.internal i (),t))
    (head : (execution.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (execution.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (execution.stateAt n (.inl i)).level)
    (same : f = (execution.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (execution.stateAt h))
    (linked : InitiatesUseCompletedLinks W execution n)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ j < n, ∃ forward : LiveProbeBefore W.toLinks execution (W.reverse p) j,
      ∃ backward : LiveProbeBefore W.toLinks execution p n,
        forward.level = l ∧ forward.core = f ∧ backward.sendAt < j ∧
        (∃ u rest, execution.events.get? j = some (.internal (W.target p) (),u) ∧
          (execution.stateAt j (.inl (W.target p))).inbox =
            (W.reverse p,.test backward.level backward.core) :: rest ∧
          (let woken := wake (W.incident (W.target p)) W.weight
            {execution.stateAt j (.inl (W.target p)) with inbox := rest}
           backward.level ≤ woken.level ∧ backward.core ≠ woken.core)) ∧
        ∃ first : ReadyTestOccurrence W.toLinks execution n,
          ∃ second : ReadyTestOccurrence W.toLinks execution j,
            first.wire = W.reverse p ∧ first.sentAt = forward.sendAt ∧
            first.level = forward.level ∧ first.core = forward.core ∧
            second.wire = p ∧ second.sentAt = backward.sendAt ∧
            second.level = backward.level ∧ second.core = backward.core := by
  obtain ⟨owner,_,_,_,_,_,_,_,_,_,_,_,foreign | matching⟩ :=
    ready_test_failure_has_rejection_or_old_accept run distinct event head awake ready counts linked failure
  · exact (foreign.1 same).elim
  · have readyAfterWake : l ≤ (wake (W.incident i) W.weight
        {execution.stateAt n (.inl i) with inbox := tail}).level := by
      simpa only [wake,ite_eq_right awake] using ready
    obtain ⟨a,_,u,_,_,_,sent,_,_,j,aj,jn,w,l',f',rest,b,c,x,_,
      service,earlierHead,bc,cj,backSent,_,_,guards,_,peerLive,localLive,_,first,second,
      firstWire,firstLevel,firstCore,firstSend,_,secondWire,secondLevel,secondCore,secondSend,_⟩ :=
      matching_ready_test_with_pending_accept_has_exact_occurrences run event head matching.2.1
        matching.2.2.1 readyAfterWake matching.2.2.2.2.2.1 counts
    have bj := bc.trans cj
    have peer : W.source (W.reverse p) = W.target p := W.source_reverse p
    obtain ⟨forwardOrigin⟩ := physical_test_has_latest_search_origin run sent
      (fun h ha => counts h (ha.trans (aj.trans jn)).le)
    obtain ⟨backwardOrigin⟩ := physical_test_has_latest_search_origin run backSent
      (fun h hb => counts h (hb.trans (bj.trans jn)).le)
    let forward : LiveProbeBefore W.toLinks execution (W.reverse p) j :=
      ⟨l,f,a,u,sent,forwardOrigin,aj,fun h ah hj => by rw [peer]; exact peerLive h ah hj⟩
    let backward : LiveProbeBefore W.toLinks execution p n :=
      ⟨l',f',b,x,backSent,backwardOrigin,bj.trans jn,fun h bh hn => by rw [owner]; exact localLive h bh hn⟩
    exact ⟨j,jn,forward,backward,rfl,rfl,bj,⟨w,rest,service,earlierHead,guards⟩,
      first,second,firstWire,firstSend,firstLevel,firstCore,secondWire,secondSend,secondLevel,secondCore⟩

theorem matching_ready_probe_failure_has_both_search_windows
    (run : execution.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f tail t}
    (event : execution.events.get? n = some (.internal i (),t))
    (head : (execution.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (execution.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (execution.stateAt n (.inl i)).level)
    (same : f = (execution.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (execution.stateAt h))
    (linked : InitiatesUseCompletedLinks W execution n)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ j < n, ∃ forward : LiveProbeBefore W.toLinks execution (W.reverse p) j,
      ∃ backward : LiveProbeBefore W.toLinks execution p n,
        forward.level = l ∧ forward.core = f ∧ backward.sendAt < j ∧
        ∃ u rest, execution.events.get? j = some (.internal (W.target p) (),u) ∧
          (execution.stateAt j (.inl (W.target p))).inbox =
            (W.reverse p,.test backward.level backward.core) :: rest ∧
          (let woken := wake (W.incident (W.target p)) W.weight
            {execution.stateAt j (.inl (W.target p)) with inbox := rest}
           backward.level ≤ woken.level ∧ backward.core ≠ woken.core) := by
  obtain ⟨j,jn,forward,backward,level,core,before,reply,_⟩ :=
    matching_ready_probe_failure_has_both_exact_search_windows run distinct event head
      awake ready same counts linked failure
  exact ⟨j,jn,forward,backward,level,core,before,reply⟩


end MatchingFailure


end DistributedAlgorithms.GHS.Protocol


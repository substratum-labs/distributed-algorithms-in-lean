import DistributedAlgorithms.IOA.AsyncGHSProbeCoreOverlap

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Both core edges already reach the installer by the later of the original
probe's send and the incoming settled wave's last send. The first completed
overlap is strictly before that later boundary. -/
theorem SettledProbeCoreEntry.first_overlap_ordered_by_test_send
    (run : r.IsExecution (network W.toLinks))
    {i k core a e l old t} (entry : SettledProbeCoreEntry W.toLinks r i k core)
    (test : r.events.get? a = some (.send e (.test l (some old)), t))
    (owner : W.source e = i) (ak : a < k)
    (original : (r.stateAt k (.inl i)).core = some old)
    (linked : InitiatesUseCompletedLinks W r k)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic) :
    ∃ oldEdge newEdge, W.weight oldEdge = old ∧ W.weight newEdge = core ∧ old ≠ core ∧
      ∃ overlap : FirstCoreOverlap W r oldEdge newEdge (max a entry.sendAt),
        (a ≤ overlap.service →
          (CompletedJoinGraph W r overlap.service).Adj (W.source oldEdge) (W.target oldEdge)) ∧
        (entry.sendAt ≤ overlap.service →
          (CompletedJoinGraph W r overlap.service).Adj (W.source newEdge) (W.target newEdge)) := by
  have named := (sent_test_has_current_metadata run test).2
  rw [owner] at named
  have newSendBefore := entry.beforeDelivery.trans entry.beforeInstallation
  have atSend : InitiatesUseCompletedLinks W r a := fun j ja => linked j (ja.trans ak)
  obtain ⟨oldEdge, oldWeight, oldLink, oldPath, _⟩ :=
    stored_core_in_completed_component W run atSend named
  obtain ⟨newEdge, newWeight, newLink, newPath⟩ :=
    sent_initiate_core_attached_to_receiver W run linked newSendBefore entry.sent
  have target : W.target (W.reverse entry.input) = i :=
    (W.target_reverse entry.input).trans entry.inputOwner
  rw [target] at newPath
  let last := max a entry.sendAt
  have upper : last ≤ k := max_le ak.le newSendBefore.le
  have oldGrowth := completed_join_graph_mono W (r := r) (le_max_left a entry.sendAt)
  have newGrowth := completed_join_graph_mono W (r := r) (le_max_right a entry.sendAt)
  have both : CoreEdgesTogether W (CompletedJoinGraph W r last) oldEdge newEdge :=
    ⟨oldGrowth oldLink, newGrowth newLink,
      (oldPath.mono oldGrowth).symm.trans (newPath.mono newGrowth)⟩
  obtain ⟨overlap⟩ := first_core_overlap_has_connect_completion W run
    (forest.anti (branch_graph_mono W run.2 upper)) both
  have different : old ≠ core := fun eq => entry.previous (by simpa only [eq] using original)
  exact ⟨oldEdge, newEdge, oldWeight, newWeight, different, overlap,
    fun earlier => completed_join_graph_mono W earlier oldLink,
    fun earlier => completed_join_graph_mono W earlier newLink⟩

/-- Retain the actual Connect that first brought the two core edges into a
common completed component, with the carried rank and source-side minimum
still valid at the input service. -/
structure CertifiedOverlapConnect (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (j : Nat) where
  tag : Nat
  sendAt : Nat
  deliverAt : Nat
  sendState : Config Node Port
  receiveState : Config Node Port
  serviceState : Config Node Port
  tail : List (Port × Packet)
  beforeDelivery : sendAt < deliverAt
  beforeService : deliverAt < j
  sent : r.events.get? sendAt = some (.send e (.connect tag), sendState)
  received : r.events.get? deliverAt = some (.receive e (.connect tag), receiveState)
  service : r.events.get? j = some (.internal (W.target e) (), serviceState)
  head : (r.stateAt j (.inl (W.target e))).inbox = (W.reverse e, .connect tag) :: tail
  ordinal : WireOccurrenceMatch r e sendAt deliverAt
  sendRank : tag = completedLevels W r sendAt (W.source e)
  serviceRank : tag = completedLevels W r j (W.source e)
  minimum : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j)
    (W.source e) (W.target e)
  completedCut : CompletedJoinCertificate W r j e

theorem certified_first_physical_connect
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n j e} (before : j < n) (done : JoinCompletedAt W.toLinks r e j)
    (unjoined : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    Nonempty (CertifiedOverlapConnect W r e j) := by
  have linked : InitiatesUseCompletedLinks W r n := fun k kn => (earlier k kn).completedInitiate
  have staged k (kn : k < n) e tag action state event old new unjoined :=
    (earlier k kn).staging e tag ⟨action, state, event, old, new, unjoined⟩
  have previous := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun k kn => (earlier k kn).upper) forest linked staged
  have completion := done
  obtain ⟨tag, t, tail, service, head, _⟩ := completion
  obtain ⟨d, dj, _, u, _, deliver⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  have received : r.events.get? d = some (.receive e (.connect tag), u) := by
    simpa only [W.toLinks.reverse_reverse] using deliver
  obtain ⟨a, ad, v, sent, ordinal⟩ := receive_has_wire_occurrence run received
  have aj := ad.trans dj
  have an := aj.trans before
  have fresh : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) :=
    fun edge => unjoined (completed_join_graph_mono W aj.le edge)
  obtain ⟨selected, sendRank⟩ := physical_connect_certified_from_earlier_staging run distinct sent fresh
    (fun k ka => staged k (ka.trans an) e)
    (fun k ka => previous k (ka.trans an))
  have real := sent_connect_advertises_level run sent
  obtain ⟨minimum, serviceRank⟩ := pending_connect_retains_certified_exit_and_tag run sent aj.le distinct
    selected (real.symm.trans sendRank) unjoined (fun k _ kj => previous k (kj.trans before))
  exact ⟨⟨tag, a, d, v, u, t, tail, ad, dj, sent, received, service, head, ordinal,
    sendRank, serviceRank.symm, minimum, previous _ before _ done unjoined⟩⟩

theorem FirstCoreOverlap.certified_physical_connect
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n p q} (overlap : FirstCoreOverlap W r p q n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    Nonempty (CertifiedOverlapConnect W r overlap.port overlap.service) :=
  certified_first_physical_connect run distinct onePort overlap.before overlap.completed overlap.fresh forest earlier

/-- A change of core while a specific physical Test's slot is live forces a
first settled core change, then an ordered and certified core-overlap join.
The old name is the one advertised by the physical Test itself. -/
theorem live_test_first_core_change_has_certified_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a n i p l old t}
    (test : r.events.get? a = some (.send p (.test l (some old)), t))
    (owner : W.source p = i) (ordered : a ≤ n)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (live : ∀ k, a ≤ k → k < n → (r.stateAt k (.inl i)).testing = some p)
    (changed : (r.stateAt n (.inl i)).core ≠ some old)
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ j < n, BoundaryCertificate W r j) :
    ∃ k < n, ∃ core, ∃ entry : SettledProbeCoreEntry W.toLinks r i k core,
      a < k ∧ core ≠ old ∧
      (∀ j, a ≤ j → j ≤ k → (r.stateAt j (.inl i)).core = some old) ∧
      ∃ oldEdge newEdge, W.weight oldEdge = old ∧ W.weight newEdge = core ∧
        ∃ overlap : FirstCoreOverlap W r oldEdge newEdge (max a entry.sendAt),
          (a ≤ overlap.service →
            (CompletedJoinGraph W r overlap.service).Adj (W.source oldEdge) (W.target oldEdge)) ∧
          (entry.sendAt ≤ overlap.service →
            (CompletedJoinGraph W r overlap.service).Adj (W.source newEdge) (W.target newEdge)) ∧
          Nonempty (CertifiedOverlapConnect W r overlap.port overlap.service) := by
  have advertised := (sent_test_has_current_metadata run test).2
  rw [owner] at advertised
  obtain ⟨k, core, ak, kn, different, stays, ⟨entry⟩⟩ :=
    first_live_probe_core_change_has_settled_wave run ordered owner counts live advertised changed
  have strict : a < k := by
    apply lt_of_le_of_ne ak
    intro eq
    have clash := test.symm.trans ((congrArg r.events.get? eq).trans entry.installation)
    cases clash
  have linkedAtInstall : InitiatesUseCompletedLinks W r k := fun j jk => linked j (jk.trans kn)
  have forestAtInstall := forest.anti (branch_graph_mono W run.2 kn.le)
  obtain ⟨oldEdge, newEdge, oldWeight, newWeight, _, overlap, oldPresent, newPresent⟩ :=
    entry.first_overlap_ordered_by_test_send run test owner strict (stays k ak le_rfl)
      linkedAtInstall forestAtInstall
  have bound : max a entry.sendAt ≤ n :=
    max_le (ak.trans kn.le) ((entry.beforeDelivery.trans entry.beforeInstallation).le.trans kn.le)
  have atOverlap := overlap.certified_physical_connect run distinct onePort
    (forest.anti (branch_graph_mono W run.2 bound)) (fun j jn => earlier j (jn.trans_le bound))
  exact ⟨k, kn, core, entry, strict, different, stays, oldEdge, newEdge, oldWeight, newWeight,
    overlap, oldPresent, newPresent, atOverlap⟩

/-- In a failing matching-core Test, choose one of the two exact physical
probes. Its first later core change has a certified overlap before the
later of that probe's send and the incoming settled wave's last send. -/
theorem matching_ready_probe_failure_has_live_certified_first_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ e a old tag u, (e = p ∨ e = W.reverse p) ∧
      r.events.get? a = some (.send e (.test tag (some old)), u) ∧
      ∃ k < n, ∃ core, ∃ entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core,
        a < k ∧ core ≠ old ∧
        (∀ h, a ≤ h → h ≤ k → (r.stateAt h (.inl (W.source e))).testing = some e) ∧
        (∀ h, a ≤ h → h ≤ k → (r.stateAt h (.inl (W.source e))).core = some old) ∧
        ∃ oldEdge newEdge, W.weight oldEdge = old ∧ W.weight newEdge = core ∧
          ∃ overlap : FirstCoreOverlap W r oldEdge newEdge (max a entry.sendAt),
            (a ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source oldEdge) (W.target oldEdge)) ∧
            (entry.sendAt ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source newEdge) (W.target newEdge)) ∧
            Nonempty (CertifiedOverlapConnect W r overlap.port overlap.service) := by
  obtain ⟨owner, _, _, _, _, _, _, _, _, _, _, _, foreign | matching⟩ :=
    ready_test_failure_has_rejection_or_old_accept run distinct event head awake ready counts linked failure
  · exact (foreign.1 same).elim
  · have initialReady : l ≤ (wake (W.incident i) W.weight
        {r.stateAt n (.inl i) with inbox := tail}).level := by
      simpa only [wake, ite_eq_right awake] using ready
    obtain ⟨a, _, u, _, _, _, sent, _, _, j, aj, jn, _, l', f', rest, b, c, x, _,
      _, _, bc, cj, sentBack, _, _, guards, _, peerLive, localLive, _⟩ :=
      matching_ready_test_with_pending_accept_has_settled_core_entry run event head matching.2.1
        matching.2.2.1 initialReady matching.2.2.2.2.2.1 counts
    have foreignAtReply : f' ≠ (r.stateAt j (.inl (W.target p))).core := by
      have wakeCore : (wake (W.incident (W.target p)) W.weight
          {r.stateAt j (.inl (W.target p)) with inbox := rest}).core =
            (r.stateAt j (.inl (W.target p))).core := by
        unfold wake
        split
        · split <;> rfl
        · rfl
      have different := guards.2
      rwa [wakeCore] at different
    by_cases stable : (r.stateAt j (.inl (W.target p))).core = f
    · cases named : f' with
      | none => exact (sent_test_has_name run b _ _ _ _ sentBack named).elim
      | some old =>
        have physical : r.events.get? b = some (.send p (.test l' (some old)), x) :=
          named ▸ sentBack
        have diff : (r.stateAt n (.inl (W.source p))).core ≠ some old := by
          rw [owner, ← same, ← stable, ← named]
          exact Ne.symm foreignAtReply
        have live (h : Nat) (bh : b ≤ h) (hn : h < n) :
            (r.stateAt h (.inl (W.source p))).testing = some p := by
          rw [owner]
          exact localLive h bh hn
        obtain ⟨k, kn, newCore, entry, facts⟩ :=
          live_test_first_core_change_has_certified_overlap run distinct onePort
            physical rfl (bc.trans (cj.trans jn)).le counts live diff linked forest earlier
        obtain ⟨strict,different,stays,overlap⟩ := facts
        exact ⟨p,b,old,l',x,Or.inl rfl,physical,k,kn,newCore,entry,strict,different,
          fun h bh hk => live h bh (hk.trans_lt kn),stays,overlap⟩
    · cases named : f with
      | none => exact (sent_test_has_name run a _ _ _ _ sent named).elim
      | some old =>
        have physical : r.events.get? a = some (.send (W.reverse p) (.test l (some old)), u) :=
          named ▸ sent
        have peer : W.source (W.reverse p) = W.target p := W.source_reverse p
        have diff : (r.stateAt j (.inl (W.source (W.reverse p)))).core ≠ some old := by
          rwa [peer, ← named]
        have live (h : Nat) (ah : a ≤ h) (hj : h < j) :
            (r.stateAt h (.inl (W.source (W.reverse p)))).testing = some (W.reverse p) := by
          rw [peer]
          exact peerLive h ah hj
        obtain ⟨k, kj, newCore, entry, facts⟩ :=
          live_test_first_core_change_has_certified_overlap run distinct onePort physical rfl aj.le
            (fun h hj => counts h (hj.trans jn.le)) live diff (fun h hj => linked h (hj.trans jn))
            (forest.anti (branch_graph_mono W run.2 jn.le)) (fun h hj => earlier h (hj.trans jn))
        obtain ⟨strict,different,stays,overlap⟩ := facts
        exact ⟨W.reverse p,a,old,l,u,Or.inr rfl,physical,k,kj.trans jn,newCore,entry,strict,different,
          fun h ah hk => live h ah (hk.trans_lt kj),stays,overlap⟩

/-- Project the certified overlap from the live-probe witness. -/
theorem matching_ready_probe_failure_has_certified_first_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ e a old tag u, (e = p ∨ e = W.reverse p) ∧
      r.events.get? a = some (.send e (.test tag (some old)), u) ∧
      ∃ k < n, ∃ core, ∃ entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core,
        a < k ∧ core ≠ old ∧
        (∀ h, a ≤ h → h ≤ k → (r.stateAt h (.inl (W.source e))).core = some old) ∧
        ∃ oldEdge newEdge, W.weight oldEdge = old ∧ W.weight newEdge = core ∧
          ∃ overlap : FirstCoreOverlap W r oldEdge newEdge (max a entry.sendAt),
            (a ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source oldEdge) (W.target oldEdge)) ∧
            (entry.sendAt ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source newEdge) (W.target newEdge)) ∧
            Nonempty (CertifiedOverlapConnect W r overlap.port overlap.service) := by
  obtain ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,strict,different,_,stays,overlap⟩ :=
    matching_ready_probe_failure_has_live_certified_first_overlap run distinct onePort event head awake
      ready same counts linked forest earlier failure
  exact ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,strict,different,stays,overlap⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSConnectProbeSafety
import DistributedAlgorithms.IOA.AsyncGHSReportRequestOrigin
import DistributedAlgorithms.IOA.AsyncGHSBestBasic

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem buffered_report_has_completed_local_port
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p value} (buffered : (p, Packet.report value) ∈ (r.stateAt n (.inl i)).inbox)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) :
    (r.stateAt n (.inl i)).status p = .branch := by
  obtain ⟨owner, a, d, j, b, mode, core, s, t, u, v, bj, ja, ad, dn, _, _, _, _, sent, _, _⟩ :=
    buffered_report_traces_to_parent_initiate run buffered
  have prior := bj.trans (ja.trans (ad.trans dn))
  have completed := completed_join_graph_mono W prior.le (linked b prior _ _ _ _ _ sent)
  have marked := (completed_link_marks_both_ends run distinct onePort completed forest linked).1
  change (r.stateAt n (.inl (W.source p))).status p = .branch at marked
  have here : W.source p = i := owner
  rwa [here] at marked

/-- A Rejected saved best hop contains no physical pending Test in its
outgoing direction. An older rejected best port cannot accumulate Tests.
A new one is either an idle Basic best port newly rejected by a Test,
or a port selected by a child Report. Under the completed-Initiate
prefix and Branch forest, buffered Reports use Branch ports. -/
theorem rejected_best_has_no_pending_test
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (n : Nat)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (e : Port)
    (best : (r.stateAt n (.inl (W.source e))).bestHop = some e)
    (rejected : (r.stateAt n (.inl (W.source e))).status e = .rejected) :
    countOn W.toLinks (r.stateAt n) e testPacket = 0 := by
  classical
  let G := W.toLinks
  induction n with
  | zero =>
    have initialized : r.start (.inl (W.source e)) = initial := run.1 (.inl (W.source e))
    simp [Path.stateAt, initialized, initial] at best
  | succ n ih =>
    have earlierCounts k (kn : k < n) := counts k (kn.trans (Nat.lt_succ_self n))
    have earlierForest : (BranchGraph W (r.stateAt n)).IsAcyclic :=
      forest.anti (branch_graph_mono W run.2 (Nat.le_succ n))
    have earlierLinked : InitiatesUseCompletedLinks W r n :=
      fun k kn => linked k (kn.trans (Nat.lt_succ_self n))
    cases event : r.events.get? n with
    | none =>
      simp only [Path.stateAt, event] at best rejected ⊢
      exact ih earlierForest earlierLinked earlierCounts best rejected
    | some hit =>
      obtain ⟨a, t⟩ := hit
      have next : r.stateAt (n+1) = t := by simp only [Path.stateAt, event]
      rw [next] at best rejected ⊢
      have marked : (t (.inl (G.source e))).status e ≠ .basic :=
        fun h => Status.noConfusion (rejected.symm.trans h)
      have decrease := test_count_nonincreasing_to_nonbasic (run.2 _ _ t event) e marked
      suffices empty : countOn G (r.stateAt n) e testPacket = 0 by
        rw [empty] at decrease
        exact Nat.eq_zero_of_le_zero decrease
      by_cases prior : (r.stateAt n (.inl (W.source e))).bestHop = some e ∧
          (r.stateAt n (.inl (W.source e))).status e = .rejected
      · exact ih earlierForest earlierLinked earlierCounts prior.1 prior.2
      · have safe hop bad := prior ⟨hop, bad⟩
        have quiet := best_basic_quiet_from_prefix_count run n earlierCounts (W.source e)
        obtain ⟨p, packet, tail, _, head, same, cause⟩ := rejected_best_hop_has_trigger_on_port
          run event safe quiet (counts n (Nat.lt_succ_self n)) best rejected
        subst p
        cases cause with
        | test _ basic idle _ _ =>
          have oldCount := counts n (Nat.lt_succ_self n) e
          change (r.stateAt n (.inl (W.source e))).status e = .basic at basic
          change (r.stateAt n (.inl (W.source e))).testing = none at idle
          unfold probeMessages at oldCount
          have notRejected : (r.stateAt n (.inl (W.source e))).status e ≠ .rejected := by
            rw [basic]
            decide
          have noSlot : (r.stateAt n (.inl (W.source e))).testing ≠ some e := by
            rw [idle]
            intro impossible
            cases impossible
          rw [ite_eq_right notRejected, ite_eq_right noSlot] at oldCount
          change countOn W.toLinks (r.stateAt n) e testPacket + _ + _ = 0 at oldCount
          change countOn W.toLinks (r.stateAt n) e testPacket = 0
          omega
        | report bad _ _ =>
          have branch := buffered_report_has_completed_local_port run distinct onePort
            (head ▸ List.mem_cons_self ..) earlierForest earlierLinked
          have clash : Status.branch = Status.rejected := branch.symm.trans bad
          cases clash


/-- The two routing services neither consume nor emit a probe packet.
If following the saved hop promotes a Rejected port, that port's empty
outgoing Test count makes the change invisible to probe accounting. -/
private theorem routing_service_preserves
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p packet tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, packet) :: tail)
    (notTest : testPacket packet = false) (notReply : testReply packet = false)
    (effect : let s : State Port := {r.stateAt n (.inl i) with inbox := tail}
      (t (.inl i)) = followBest s ∨ (t (.inl i)) = s ∨ (t (.inl i)) = {s with phase := .halted})
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    ProbeMessageInvariant W.toLinks t := by
  let G := W.toLinks
  let s := r.stateAt n
  let popped : State Port := {s (.inl i) with inbox := tail}
  have fields :
      (t (.inl i)).testing = (s (.inl i)).testing ∧ (t (.inl i)).inbox = tail ∧
      (∀ q, G.source q = i →
        (((t (.inl i)).status q = .rejected ↔ (s (.inl i)).status q = .rejected) ∨
          countOn G s q testPacket = 0)) ∧
      ∀ q pick, pick .changeRoot = false → (∀ k, pick (.connect k) = false) →
        (portPayloads q (t (.inl i)).outbox).countP pick =
          (portPayloads q (s (.inl i)).outbox).countP pick := by
    have appendIgnored (q e : Port) (pick : Packet → Bool) (msg : Packet) (skip : pick msg = false) :
        (portPayloads q ((s (.inl i)).outbox ++ [(e, msg)])).countP pick =
          (portPayloads q (s (.inl i)).outbox).countP pick := by
      by_cases same : e = q <;> simp [portPayloads, List.countP_append, same, skip]
    rcases effect with routed | retained | halted
    · change (t (.inl i)) = followBest popped at routed
      rw [routed]
      cases elected : popped.bestHop with
      | none =>
        have unchanged : followBest popped = popped := by simp [followBest, elected]
        rw [unchanged]
        exact ⟨rfl, rfl, fun _ _ => Or.inl Iff.rfl, fun _ _ _ _ => rfl⟩
      | some e =>
        have route : followBest popped =
            if popped.status e = .branch then emit popped e .changeRoot
            else emit (select popped e) e (.connect popped.level) := by simp [followBest, elected]
        rw [route]
        by_cases branch : popped.status e = .branch
        · rw [ite_eq_left branch]
          exact ⟨rfl, rfl, fun _ _ => Or.inl Iff.rfl, fun q pick skip _ => appendIgnored q e pick _ skip⟩
        · rw [ite_eq_right branch]
          refine ⟨rfl, rfl, ?_, fun q pick _ skip => appendIgnored q e pick _ (skip _)⟩
          intro q owner
          by_cases same : q = e
          · subst q
            by_cases rejected : popped.status e = .rejected
            · apply Or.inr
              have here : W.source e = i := owner
              apply rejected_best_has_no_pending_test run distinct onePort n forest linked
                (fun k kn => counts k kn.le) e
              · rw [here]
                exact elected
              · rw [here]
                exact rejected
            · exact Or.inl (by simp [select, emit, popped] at rejected ⊢; exact rejected)
          · exact Or.inl (by simp [select, emit, popped, same])
    · rw [retained]
      exact ⟨rfl, rfl, fun _ _ => Or.inl Iff.rfl, fun _ _ _ _ => rfl⟩
    · rw [halted]
      exact ⟨rfl, rfl, fun _ _ => Or.inl Iff.rfl, fun _ _ _ _ => rfl⟩
  have step := run.2 n _ t event
  have slot (j : Node) : (t (.inl j)).testing = (s (.inl j)).testing := by
    by_cases here : i = j
    · subst j
      exact fields.1
    · rw [internal_other_node G step here]
  have count (q : Port) (pick : Packet → Bool) (skipHead : pick packet = false)
      (skipRoute : pick .changeRoot = false) (skipConnect : ∀ l, pick (.connect l) = false) :
      countOn G t q pick = countOn G s q pick := by
    have outbox : (portPayloads q (t (.inl (G.source q))).outbox).countP pick =
        (portPayloads q (s (.inl (G.source q))).outbox).countP pick + 0 := by
      by_cases here : i = G.source q
      · rw [← here, Nat.add_zero]
        exact fields.2.2.2 q pick skipRoute skipConnect
      · rw [internal_other_node G step here, Nat.add_zero]
    simpa [s, skipHead] using serviced_head_count G run event head fields.2.1 q pick 0 outbox
  have testCount (q : Port) := count q testPacket notTest rfl (fun _ => rfl)
  have rejectedOrEmpty (q : Port) :
      (((t (.inl (G.source q))).status q = .rejected ↔
        (s (.inl (G.source q))).status q = .rejected) ∨ countOn G s q testPacket = 0) := by
    by_cases here : i = G.source q
    · rw [← here]
      exact fields.2.2.1 q here.symm
    · rw [internal_other_node G step here]
      exact Or.inl Iff.rfl
  intro p
  change probeMessages G t p = if (t (.inl (G.source p))).testing = some p then 1 else 0
  rw [slot]
  have before := counts n le_rfl p
  change probeMessages G s p = if (s (.inl (G.source p))).testing = some p then 1 else 0 at before
  rw [← before]
  unfold probeMessages
  rw [testCount, testCount, count (G.reverse p) testReply notReply rfl (fun _ => rfl), ← G.source_reverse]
  rcases rejectedOrEmpty p with pSame | pEmpty <;>
  rcases rejectedOrEmpty (G.reverse p) with qSame | qEmpty <;>
    simp [*]

/-- ChangeRoot preserves probe accounting under the earlier count
and completed-Initiate prefixes and the Branch forest. -/
theorem change_root_preserves_probe_count
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .changeRoot) :: tail)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    ProbeMessageInvariant W.toLinks t :=
  routing_service_preserves run distinct onePort event head rfl rfl
    (Or.inl (service_head_effect run.2 event head)) forest linked counts

/-- A parent Report serviced outside searching can route, halt, or leave
the process unchanged. All three outcomes preserve probe accounting. -/
theorem nonsearching_parent_report_preserves_probe_count
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p value tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .report value) :: tail)
    (parent : (r.stateAt n (.inl i)).parent = some p)
    (settled : (r.stateAt n (.inl i)).phase ≠ .searching)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    ProbeMessageInvariant W.toLinks t := by
  refine routing_service_preserves run distinct onePort event head rfl rfl ?_ forest linked counts
  let s : State Port := {r.stateAt n (.inl i) with inbox := tail}
  change (t (.inl i)) = followBest s ∨ _ ∨ _
  have actual : (t (.inl i)) = receiveReport s p value := service_head_effect run.2 event head
  rw [actual]
  unfold receiveReport
  rw [ite_eq_right (not_not_intro parent), ite_eq_right settled]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- With valid earlier Branch forests and completed Initiates, the first
probe-count failure is at either a searching Initiate that replaces a live
slot, or a ready Test at a receiver with an installed core. -/
theorem first_probe_count_failure_has_search_installation_or_ready_test
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n} (forests : ∀ k < n, (BranchGraph W (r.stateAt k)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (failure : ¬ ProbeMessageInvariant W.toLinks (r.stateAt n)) :
    ∃ k i p packet tail t, n = k+1 ∧ r.events.get? k = some (.internal i (), t) ∧
      (r.stateAt k (.inl i)).inbox = (p, packet) :: tail ∧
      ((∃ l f, packet = .initiate l f .searching ∧ (r.stateAt k (.inl i)).testing ≠ none) ∨
        (∃ l f, packet = .test l f ∧ (r.stateAt k (.inl i)).core ≠ none ∧
          l ≤ (r.stateAt k (.inl i)).level)) := by
  obtain ⟨k, i, p, packet, tail, t, rfl, event, head, unresolved⟩ :=
    first_probe_count_failure_has_unresolved_handler run counts failure
  have bad : ¬ ProbeMessageInvariant W.toLinks t := by
    simpa only [Path.stateAt, event] using failure
  have forest := forests k (Nat.lt_succ_self k)
  have prior : InitiatesUseCompletedLinks W r k :=
    fun j jk => linked j (jk.trans (Nat.lt_succ_self k))
  have good j (jk : j ≤ k) := counts j (Nat.lt_succ_of_le jk)
  refine ⟨k, i, p, packet, tail, t, rfl, event, head, ?_⟩
  cases packet with
  | connect =>
    exact (bad (connect_service_preserves_probe_count run distinct onePort event head forest prior
      (good k le_rfl))).elim
  | changeRoot =>
    exact (bad (change_root_preserves_probe_count run distinct onePort event head forest prior good)).elim
  | report =>
    exact (bad (nonsearching_parent_report_preserves_probe_count run distinct onePort event head
      unresolved.1 unresolved.2 forest prior good)).elim
  | initiate l f mode =>
    cases mode with
    | settled => exact unresolved.elim
    | searching => exact Or.inl ⟨l, f, rfl, unresolved⟩
  | test l f => exact Or.inr ⟨l, f, rfl, unresolved⟩
  | accept | reject => exact unresolved.elim


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSProbeRankWaveOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem ProbeRankCrossing.reaches_birth_port
    {e a k tag} (crossing : ProbeRankCrossing W r e a k tag)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1)) :
    (CompletedJoinGraph W r (crossing.service+1)).Reachable (W.source e) (W.source crossing.port) := by
  have growth := completed_join_graph_mono W (r := r) (Nat.le_succ crossing.service)
  rcases crossing.attached with source | target
  · exact source.symm.mono growth
  · exact (target.symm.mono growth).trans (birth.edge_after (Nat.lt_succ_self _)).symm.reachable

/-- When a live-probe crossing creates the incoming level and that level
persists through installation, the pending wave names the birth edge
unless its last physical sender has an earlier origin exception. -/
theorem ProbeRankCrossing.incoming_core_names_birth_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag core} (crossing : ProbeRankCrossing W r e a k tag)
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (incoming : entry.level = tag+1)
    (retained : completedLevels W r k (W.source e) = tag+1)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    W.weight crossing.port = core ∨ CoreRankOriginException W r k core (tag+1) := by
  let out := W.reverse entry.input
  have sendBefore := entry.beforeDelivery.trans entry.beforeInstallation
  have target : W.target out = W.source e :=
    (W.target_reverse entry.input).trans entry.inputOwner
  have link := (earlier entry.sendAt sendBefore).completedInitiate
    out entry.level core .settled entry.afterSend entry.sent
  have fromSender : (CompletedJoinGraph W r k).Reachable (W.source e) (W.source out) := by
    rw [← target]
    exact link.symm.reachable.mono (completed_join_graph_mono W sendBefore.le)
  have advertised : (r.stateAt entry.sendAt (.inl (W.source out))).core = some core ∧
      entry.level = (r.stateAt entry.sendAt (.inl (W.source out))).level := by
    rcases sent_initiate_advertises_current_tag_or_successor run entry.sent with current | successor
    · exact ⟨current.1, current.2.symm⟩
    · cases successor.2.2
  have outcome :=
    stored_core_completed_rank_origin_or_exception run distinct onePort
      sendBefore.le advertised.1 forest earlier
  dsimp at outcome
  rw [← advertised.2, incoming] at outcome
  rcases outcome with ⟨port,time,weight,before,origin,path⟩ | exception
  · have bornPath := (crossing.reaches_birth_port birth).mono
      (completed_join_graph_mono W (Nat.succ_le_of_lt crossing.beforeInstall))
    obtain ⟨_,same⟩ := completed_rank_origin_unique run forest retained
      birth crossing.beforeInstall origin before bornPath (fromSender.trans path)
    exact Or.inl (same ▸ weight)
  · exact Or.inr exception

omit [DecidableEq Node] in
/-- If the incoming name identifies the birth edge, the first overlap
of the two named edges is the crossing itself. The old edge was already
attached to the probe sender when the Test was sent. -/
theorem ProbeRankCrossing.first_overlap_is_birth_when_name_matches
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e a k tag oldEdge newEdge bound} (crossing : ProbeRankCrossing W r e a k tag)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (sameName : W.weight crossing.port = W.weight newEdge)
    (oldLink : (CompletedJoinGraph W r a).Adj (W.source oldEdge) (W.target oldEdge))
    (attached : (CompletedJoinGraph W r a).Reachable (W.source e) (W.source oldEdge))
    (overlap : FirstCoreOverlap W r oldEdge newEdge bound) :
    overlap.service = crossing.service ∧ overlap.port = crossing.port := by
  let p := crossing.port
  let j := crossing.service
  have graphEdge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩
  have sameEdge : s(W.source p,W.target p) = s(W.source newEdge,W.target newEdge) := by
    apply distinct (graphEdge p) (graphEdge newEdge)
    simpa only [← W.correct_weight] using sameName
  have sameAdj (h : Nat) : (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) ↔
      (CompletedJoinGraph W r h).Adj (W.source newEdge) (W.target newEdge) := by
    rcases Sym2.eq_iff.mp sameEdge with ⟨src,tgt⟩ | ⟨src,tgt⟩
    · rw [src,tgt]
    · rw [src,tgt]
      exact ⟨fun edge => edge.symm, fun edge => edge.symm⟩
  have grow := completed_join_graph_mono W (r := r) (crossing.afterSend.le.trans (Nat.le_succ j))
  have edgeHere := birth.edge_after (Nat.lt_succ_self j)
  have path := (attached.mono grow).symm.trans (crossing.reaches_birth_port birth)
  have toNew : (CompletedJoinGraph W r (j+1)).Reachable (W.source oldEdge) (W.source newEdge) := by
    rcases Sym2.eq_iff.mp sameEdge with ⟨source,_⟩ | ⟨_,target⟩
    · exact source ▸ path
    · exact target ▸ path.trans edgeHere.reachable
  have together : CoreEdgesTogether W (CompletedJoinGraph W r (j+1)) oldEdge newEdge :=
    ⟨grow oldLink, (sameAdj (j+1)).mp edgeHere, toNew⟩
  have le : j ≤ overlap.service := by
    by_contra! tooEarly
    have newLink := completed_join_graph_mono W tooEarly overlap.together.2.1
    exact birth.fresh ((sameAdj j).mpr newLink)
  have ge : overlap.service ≤ j := by
    by_contra! tooLate
    exact overlap.first (j+1) tooLate together
  have eq : overlap.service = j := le_antisymm ge le
  have completed : JoinCompletedAt W.toLinks r overlap.port j := eq ▸ overlap.completed
  exact ⟨eq, completed_join_event_unique completed birth.completed⟩

/-- If a fragment reaches a higher rank after an equal-rank birth,
the next rise has its own certified physical completion. -/
theorem ProbeRankCrossing.later_rank_rise_has_second_completion
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag} (crossing : ProbeRankCrossing W r e a k tag)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (higher : tag+1 < completedLevels W r k (W.source e))
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    ∃ h p, crossing.service < h ∧ h < k ∧
      completedLevels W r h (W.source e) = tag+1 ∧
      tag+1 < completedLevels W r (h+1) (W.source e) ∧
      JoinCompletedAt W.toLinks r p h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) ∧
      Nonempty (CertifiedOverlapConnect W r p h) := by
  classical
  let first := crossing.service+1
  have born : completedLevels W r first (W.source e) = tag+1 :=
    (completedLevels_eq_of_reachable W (crossing.reaches_birth_port birth)).trans birth.rank_at_source
  let over (h : Nat) := first ≤ h ∧ tag+1 < completedLevels W r h (W.source e)
  have existsOver : ∃ h, over h := ⟨k,Nat.succ_le_of_lt crossing.beforeInstall,higher⟩
  have found := Nat.find_spec existsOver
  have byInstall := Nat.find_min' existsOver
    (show over k from ⟨Nat.succ_le_of_lt crossing.beforeInstall,higher⟩)
  have strict : first < Nat.find existsOver := lt_of_le_of_ne found.1 (fun same =>
    (Nat.lt_irrefl (tag+1)) (by simpa only [← same, born] using found.2))
  obtain ⟨h, next⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find existsOver ≠ 0)
  have firstLe : first ≤ h := by omega
  have hk : h < k := by omega
  have rank : completedLevels W r h (W.source e) = tag+1 := by
    apply le_antisymm _ (born.symm.le.trans (completedLevels_mono W firstLe _))
    by_contra! grew
    exact Nat.find_min existsOver (by omega : h < Nat.find existsOver) ⟨firstLe,grew⟩
  have newRank : tag+1 < completedLevels W r (h+1) (W.source e) := by
    change tag+1 < completedLevels W r h.succ (W.source e)
    rw [← next]
    exact found.2
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨p,done,fresh,_⟩
  · rw [completedLevels_at_unchanged_graph W unchanged,rank] at newRank
    exact (Nat.lt_irrefl _ newRank).elim
  · exact ⟨h,p,firstLe,hk,rank,newRank,done,fresh,
      certified_first_physical_connect run distinct onePort hk done fresh forest earlier⟩

/-- The cause witnessed when a rising wave follows a first crossing. -/
inductive RisingProbeOverlapCase (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    {e a k tag oldEdge newEdge bound} (crossing : ProbeRankCrossing W r e a k tag)
    (core : Nat) (overlap : FirstCoreOverlap W r oldEdge newEdge bound) : Prop where
  | sameBirth (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
      (name : W.weight crossing.port = core)
      (sameService : overlap.service = crossing.service) (samePort : overlap.port = crossing.port)
  | originException (exception : CoreRankOriginException W r k core (tag+1))
  | laterIncrease {h p} (after : crossing.service < h) (before : h < k)
      (rank : completedLevels W r h (W.source e) = tag+1)
      (rise : tag+1 < completedLevels W r (h+1) (W.source e))
      (completed : JoinCompletedAt W.toLinks r p h)
      (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p))
      (connect : CertifiedOverlapConnect W r p h)
  | lowerSource (sentTag : crossing.connect.tag = tag)
      (higher : tag < completedLevels W r crossing.service (W.target crossing.port))
  | priorObstruction {h} (before : h < crossing.connect.sendAt)
      (obstruction : JoinLevelObstruction W.toLinks r crossing.port crossing.connect.tag h crossing.service)

/-- A rising settled wave with a previously current Test tag has a
certified crossing before the last wave send, together with the cases
that determine whether it is also the first overlap of the core edges. -/
theorem SettledProbeCoreEntry.rising_wave_overlap_cases
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag old core t oldEdge newEdge bound}
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core)
    (sent : r.events.get? a = some (.send e (.test tag (some old)),t))
    (ak : a < k) (rise : tag < entry.level)
    (oldName : W.weight oldEdge = old) (newName : W.weight newEdge = core)
    (overlap : FirstCoreOverlap W r oldEdge newEdge bound)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    tag < completedLevels W r a (W.source e) ∨
      ∃ crossing : ProbeRankCrossing W r e a k tag, crossing.service < entry.sendAt ∧
        RisingProbeOverlapCase W r crossing core overlap := by
  rcases entry.rising_wave_has_earlier_probe_rank_crossing run distinct onePort sent ak rise forest earlier with
    initial | ⟨crossing,before⟩
  · exact Or.inl initial
  refine Or.inr ⟨crossing,before,?_⟩
  rcases crossing.classify_join run distinct onePort forest earlier with birth | lower | higher
  · have atBirth : completedLevels W r (crossing.service+1) (W.source e) = tag+1 :=
      (completedLevels_eq_of_reachable W (crossing.reaches_birth_port birth)).trans birth.rank_at_source
    have bound := atBirth.symm.le.trans
      (completedLevels_mono W (r := r) (Nat.succ_le_of_lt crossing.beforeInstall) (W.source e))
    rcases lt_or_eq_of_le bound with higher | retained
    · obtain ⟨h,p,after,before,rank,rise,completed,fresh,⟨connect⟩⟩ :=
        crossing.later_rank_rise_has_second_completion run distinct onePort birth higher forest earlier
      exact .laterIncrease after before rank rise completed fresh connect
    · have below : entry.level ≤ tag+1 :=
        (entry.incoming_level_le_completed_rank run earlier).trans_eq retained.symm
      have incoming : entry.level = tag+1 := le_antisymm below (Nat.succ_le_of_lt rise)
      rcases crossing.incoming_core_names_birth_or_exception run distinct onePort entry birth incoming
        retained.symm forest earlier with namesBirth | exception
      · have linked : InitiatesUseCompletedLinks W r a :=
          fun h ha => (earlier h (ha.trans ak)).completedInitiate
        obtain ⟨q,qName,oldLink,source,target⟩ :=
          stored_core_in_completed_component W run linked (sent_test_has_current_metadata run sent).2
        have graphEdge (p : Port) : s(W.source p,W.target p) ∈ W.graph.edgeSet :=
          (W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩
        have sameOld : s(W.source q,W.target q) = s(W.source oldEdge,W.target oldEdge) := by
          apply distinct (graphEdge q) (graphEdge oldEdge)
          simpa only [← W.correct_weight] using qName.trans oldName.symm
        have facts : (CompletedJoinGraph W r a).Adj (W.source oldEdge) (W.target oldEdge) ∧
            (CompletedJoinGraph W r a).Reachable (W.source e) (W.source oldEdge) := by
          rcases Sym2.eq_iff.mp sameOld with ⟨src,tgt⟩ | ⟨src,tgt⟩
          · exact ⟨by simpa only [src,tgt] using oldLink,src ▸ source⟩
          · exact ⟨by simpa only [src,tgt] using oldLink.symm,tgt ▸ target⟩
        obtain ⟨sameService,samePort⟩ := crossing.first_overlap_is_birth_when_name_matches distinct birth
          (namesBirth.trans newName.symm) facts.1 facts.2 overlap
        exact .sameBirth birth namesBirth sameService samePort
      · exact .originException exception
  · exact .lowerSource lower.1 lower.2
  · obtain ⟨h,before,obstruction⟩ := higher
    exact .priorObstruction before obstruction

/-- An observation of the core named by a rank birth is strictly later
than that birth under the completed-send prefix. -/
theorem CompletedRankOrigin.before_stored_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {p j rank n i core} (birth : CompletedRankOrigin W r p j rank)
    (named : W.weight p = core)
    (linked : InitiatesUseCompletedLinks W r n)
    (stored : (r.stateAt n (.inl i)).core = some core) : j < n := by
  obtain ⟨q,weight,edge,_,_⟩ := stored_core_in_completed_component W run linked stored
  have graphEdge (e : Port) : s(W.source e,W.target e) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨e,rfl,rfl⟩
  have same : s(W.source p,W.target p) = s(W.source q,W.target q) := by
    apply distinct (graphEdge p) (graphEdge q)
    simpa only [← W.correct_weight] using named.trans weight.symm
  apply birth.stage_before_present
  rcases Sym2.eq_iff.mp same with ⟨src,tgt⟩ | ⟨src,tgt⟩
  · simpa only [src,tgt] using edge
  · simpa only [src,tgt] using edge.symm

/-- Once the incoming core is identified with the crossing's birth edge,
the strict absorption at the root of its settled wave follows that
crossing, not merely the wave's last send. -/
theorem ProbeRankCrossing.birth_precedes_settled_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e a k tag core} (crossing : ProbeRankCrossing W r e a k tag)
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (named : W.weight crossing.port = core)
    (linked : InitiatesUseCompletedLinks W r k) :
    ∃ root stage, crossing.service < stage ∧ stage < entry.sendAt ∧
      Nonempty (SettledAbsorption W.toLinks r root stage entry.level core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) (W.source e) := by
  obtain ⟨root,stage,early,⟨absorb⟩,path⟩ := entry.has_connected_absorption run linked
  have before := early.trans (entry.beforeDelivery.trans entry.beforeInstallation)
  have older : InitiatesUseCompletedLinks W r stage := fun h hh => linked h (hh.trans before)
  have openCore : (r.stateAt stage (.inl (W.source root))).core = some core := by
    have awake : (r.stateAt stage (.inl (W.source root))).phase ≠ .asleep := by
      rw [(absorb.settled_and_reciprocal run).1]
      decide
    simpa [wake, awake] using absorb.wokenCore
  exact ⟨root,stage,birth.before_stored_core run distinct named older openCore,early,⟨absorb⟩,path⟩

/-- The matching-ready failure provides the crossing and overlap
classification for its actual selected Test whenever the wave rises. -/
theorem matching_ready_probe_failure_has_ordered_rising_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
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
        SettledProbeRankOutcome W r e a k tag old core entry.level ∧
        ∃ oldEdge newEdge, W.weight oldEdge = old ∧ W.weight newEdge = core ∧
          ∃ overlap : FirstCoreOverlap W r oldEdge newEdge (max a entry.sendAt),
            Nonempty (CertifiedOverlapConnect W r overlap.port overlap.service) ∧
            (tag < entry.level → tag < completedLevels W r a (W.source e) ∨
              ∃ crossing : ProbeRankCrossing W r e a k tag, crossing.service < entry.sendAt ∧
                RisingProbeOverlapCase W r crossing core overlap) := by
  obtain ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,ak,change,stays,rank,oldEdge,newEdge,
    oldName,newName,overlap,_,_,certified⟩ :=
    matching_ready_probe_failure_has_classified_rank_history run distinct onePort
      event head awake ready same counts linked forest earlier failure
  have forestAtInstall := forest.anti (branch_graph_mono W run.2 kn.le)
  exact ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,ak,change,stays,rank,oldEdge,newEdge,
    oldName,newName,overlap,certified,fun rise =>
      entry.rising_wave_overlap_cases run distinct onePort sent ak rise oldName newName overlap
        forestAtInstall (fun h hk => earlier h (hk.trans kn))⟩


end DistributedAlgorithms.GHS.Protocol


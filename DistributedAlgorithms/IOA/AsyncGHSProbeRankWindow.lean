import DistributedAlgorithms.IOA.AsyncGHSCoreRankLagWindow

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A settled wave brings a level already supported by the completed
component. Its root held that level before the lower Connect service. -/
theorem SettledProbeCoreEntry.incoming_level_le_completed_rank
    (run : r.IsExecution (network W.toLinks))
    {i k core} (entry : SettledProbeCoreEntry W.toLinks r i k core)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    entry.level ≤ completedLevels W r k i := by
  obtain ⟨root, stage, early, ⟨absorption⟩, path⟩ :=
    entry.has_connected_absorption run (fun h hk => (earlier h hk).completedInitiate)
  have before := early.trans (entry.beforeDelivery.trans entry.beforeInstallation)
  calc
    entry.level = (r.stateAt stage (.inl (W.source root))).level :=
      (absorption.root_level run).symm
    _ ≤ completedLevels W r stage (W.source root) := (earlier stage before).upper _
    _ ≤ completedLevels W r k (W.source root) := completedLevels_mono W before.le _
    _ = completedLevels W r k i := completedLevels_eq_of_reachable W path

/-- The first fresh completion during the probe's history that takes the
requester from the actual Test tag to a higher logical rank. -/
structure ProbeRankCrossing (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port)
    (send install tag : Nat) where
  service : Nat
  port : Port
  afterSend : send < service
  beforeInstall : service < install
  completed : JoinCompletedAt W.toLinks r port service
  fresh : ¬ (CompletedJoinGraph W r service).Adj (W.source port) (W.target port)
  priorRank : ∀ h, send ≤ h → h ≤ service → completedLevels W r h (W.source e) = tag
  newRank : tag < completedLevels W r (service+1) (W.source e)
  attached : (CompletedJoinGraph W r service).Reachable (W.source port) (W.source e) ∨
    (CompletedJoinGraph W r service).Reachable (W.target port) (W.source e)
  connect : CertifiedOverlapConnect W r port service

/-- Logical lag at installation either predates the Test, or first arose
at the exact certified Connect completion after the Test was sent. -/
theorem sent_test_rank_lag_has_first_crossing
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a k e tag old t}
    (sent : r.events.get? a = some (.send e (.test tag (some old)),t))
    (ak : a < k)
    (lag : tag < completedLevels W r k (W.source e))
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    tag < completedLevels W r a (W.source e) ∨ Nonempty (ProbeRankCrossing W r e a k tag) := by
  classical
  have lower : tag ≤ completedLevels W r a (W.source e) := by
    rw [← (sent_test_has_current_metadata run sent).1]
    exact (earlier a ak).upper _
  rcases lt_or_eq_of_le lower with initialLag | initialExact
  · exact Or.inl initialLag
  let raised (h : Nat) := a ≤ h ∧ tag < completedLevels W r h (W.source e)
  have occurs : ∃ h, raised h := ⟨k, ak.le, lag⟩
  have found := Nat.find_spec occurs
  have byInstall := Nat.find_min' occurs (show raised k from ⟨ak.le, lag⟩)
  have afterSend : a < Nat.find occurs := by
    apply lt_of_le_of_ne found.1
    intro equal
    exact (Nat.lt_irrefl tag) (by simpa only [← equal, ← initialExact] using found.2)
  obtain ⟨h, step⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find occurs ≠ 0)
  have ah : a ≤ h := by omega
  have hk : h < k := by omega
  have priorRank (j : Nat) (aj : a ≤ j) (jh : j ≤ h) :
      completedLevels W r j (W.source e) = tag := by
    apply le_antisymm _ (initialExact.le.trans (completedLevels_mono W aj _))
    by_contra! high
    exact Nat.find_min occurs (by omega : j < Nat.find occurs) ⟨aj, high⟩
  have newRank : tag < completedLevels W r (h+1) (W.source e) := by
    change tag < completedLevels W r h.succ (W.source e)
    rw [← step]
    exact found.2
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨p, done, fresh, _⟩
  · rw [completedLevels_at_unchanged_graph W unchanged, priorRank h ah le_rfl] at newRank
    exact (Nat.lt_irrefl tag newRank).elim
  · have strict : a < h := by
      apply lt_of_le_of_ne ah
      intro eq
      subst h
      obtain ⟨_,_,_,service,_,_⟩ := done
      have actions := (Prod.mk.inj (Option.some.inj (sent.symm.trans service))).1
      cases actions
    have attached : (CompletedJoinGraph W r h).Reachable (W.source p) (W.source e) ∨
        (CompletedJoinGraph W r h).Reachable (W.target p) (W.source e) := by
      by_contra unattached
      rw [completedLevels_at_fresh_join W done fresh, joinedLevels,
        ite_eq_right unattached, priorRank h ah le_rfl] at newRank
      exact Nat.lt_irrefl tag newRank
    obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort hk done fresh forest earlier
    exact Or.inr ⟨⟨h,p,strict,hk,done,fresh,priorRank,newRank,attached,cert⟩⟩

/-- A crossing is an equal-rank birth, a Connect sent by the lower
requester's side, or a higher-ranked incoming Connect with a strictly
earlier routing obstruction. -/
theorem ProbeRankCrossing.classify_join
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag} (crossing : ProbeRankCrossing W r e a k tag)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    CompletedRankOrigin W r crossing.port crossing.service (tag+1) ∨
      (crossing.connect.tag = tag ∧
        tag < completedLevels W r crossing.service (W.target crossing.port)) ∨
      (∃ stage < crossing.connect.sendAt,
        JoinLevelObstruction W.toLinks r crossing.port crossing.connect.tag stage crossing.service) := by
  classical
  let j := crossing.service
  let p := crossing.port
  let left := completedLevels W r j (W.source p)
  let right := completedLevels W r j (W.target p)
  have before : a ≤ j := crossing.afterSend.le
  have rank := crossing.priorRank j before le_rfl
  have increase : tag < joinedLevel left right := by
    have new := crossing.newRank
    rw [completedLevels_at_fresh_join W crossing.completed crossing.fresh, joinedLevels,
      ite_eq_left crossing.attached] at new
    exact new
  by_cases equal : left = right
  · have tagLeft : tag = left := by
      rcases crossing.attached with source | target
      · exact rank.symm.trans (completedLevels_eq_of_reachable W source).symm
      · exact (rank.symm.trans (completedLevels_eq_of_reachable W target).symm).trans equal.symm
    exact Or.inl ⟨crossing.completed,crossing.fresh,equal,congrArg (·+1) tagLeft⟩
  have higherOf : tag < max left right := by
    simpa only [joinedLevel, ite_eq_right equal] using increase
  rcases crossing.attached with source | target
  · have sourceRank : left = tag := (completedLevels_eq_of_reachable W source).trans rank
    have high : tag < right := by
      by_contra! lower
      exact (Nat.not_lt_of_ge (max_le (le_of_eq sourceRank) lower)) higherOf
    exact Or.inr (Or.inl ⟨crossing.connect.serviceRank.trans sourceRank,high⟩)
  · have targetRank : right = tag := (completedLevels_eq_of_reachable W target).trans rank
    have high : right < left := by
      by_contra! lower
      exact (Nat.not_lt_of_ge (max_le (lower.trans_eq targetRank) (le_of_eq targetRank))) higherOf
    have jk : j < k := crossing.beforeInstall
    obtain ⟨_,stage,prior,_,_,_,_,obstruction⟩ :=
      crossing.connect.higher_rank_source_has_prior_obstruction run distinct onePort
        crossing.completed crossing.fresh (forest.anti (branch_graph_mono W run.2 jk.le))
        (fun h hj => (earlier h (hj.trans jk)).completedInitiate)
        (fun h hj => (earlier h (hj.trans_lt jk)).counts)
        ((earlier j jk).upper (W.target p)) high
    exact Or.inr (Or.inr ⟨stage,prior,obstruction⟩)

/-- Outcomes for the exact physical Test and its later settled replacement.
Every drop is an actual level regression at or before installation. The
two remaining cases keep the advertised tag until installation. -/
inductive SettledProbeRankOutcome (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port)
    (a k tag old core incoming : Nat) : Prop where
  | drop {h i} (before : h ≤ k)
      (decrease : (r.stateAt (h+1) (.inl i)).level < (r.stateAt h (.inl i)).level)
  | lag (level : (r.stateAt k (.inl (W.source e))).level = tag)
      (incomingBounds : tag ≤ incoming ∧ incoming ≤ completedLevels W r k (W.source e))
      (rank : tag < completedLevels W r k (W.source e))
      (origin : tag < completedLevels W r a (W.source e) ∨
        Nonempty (ProbeRankCrossing W r e a k tag))
  | sameLevelException (level : (r.stateAt k (.inl (W.source e))).level = tag)
      (incomingExact : incoming = tag)
      (rank : completedLevels W r k (W.source e) = tag)
      (exception : CoreRankOriginException W r k old tag ∨ CoreRankOriginException W r k core tag)

/-- Classify the selected settled replacement against the physical
probe's advertised level. A rise of the local installed level cannot be
the first logical rank rise at the replacement. -/
theorem SettledProbeCoreEntry.classify_physical_test_rank
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a k e tag old core t}
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core)
    (sent : r.events.get? a = some (.send e (.test tag (some old)),t))
    (ak : a < k)
    (stored : (r.stateAt k (.inl (W.source e))).core = some old)
    (forest : (BranchGraph W (r.stateAt (k+1))).IsAcyclic)
    (earlier : ∀ h < k+1, BoundaryCertificate W r h) :
    SettledProbeRankOutcome W r e a k tag old core entry.level := by
  classical
  by_cases noDrop : ∀ h < k, ∀ i, (r.stateAt h (.inl i)).level ≤ (r.stateAt (h+1) (.inl i)).level
  · have priorCert : ∀ h < k, BoundaryCertificate W r h :=
      fun h hk => earlier h (hk.trans (Nat.lt_succ_self k))
    have forestAtInstall := forest.anti (branch_graph_mono W run.2 (Nat.le_succ k))
    have linked : InitiatesUseCompletedLinks W r k := fun h hh => (priorCert h hh).completedInitiate
    have seed : CoreSeedBefore W.toLinks r k tag old := by
      obtain ⟨j, ja, witness⟩ := sent_test_has_core_seed run sent
      exact ⟨j, ja.trans ak, witness⟩
    have installed : (r.stateAt k (.inl (W.source e))).level = tag :=
      (stored_core_has_seed run stored).level_unique_before_first_drop
        W run distinct onePort seed forestAtInstall linked noDrop
    by_cases falls : entry.level < tag
    · have after : r.stateAt (k+1) = entry.afterInstallation := by
        simp only [Path.stateAt, entry.installation]
      have level : (r.stateAt (k+1) (.inl (W.source e))).level = entry.level := by
        rw [after, service_head_effect run.2 entry.installation entry.head, dispatch_initiate_sets_level]
      exact .drop (i := W.source e) le_rfl (by simpa only [level, installed] using falls)
    have incoming := entry.incoming_level_le_completed_rank run priorCert
    have classLag (lag : tag < completedLevels W r k (W.source e)) :
        SettledProbeRankOutcome W r e a k tag old core entry.level :=
      .lag installed ⟨Nat.le_of_not_gt falls,incoming⟩ lag
        (sent_test_rank_lag_has_first_crossing run distinct onePort sent ak lag forestAtInstall priorCert)
    rcases lt_or_eq_of_le (Nat.le_of_not_gt falls) with rises | same
    · exact classLag (rises.trans_le incoming)
    · rcases entry.same_level_replacement_has_lag_or_earlier_exception run distinct onePort
        (installed.trans same) forest earlier with lag | ⟨previous, prev, _, exception⟩
      · exact classLag (same.trans_lt lag)
      · have oldName := Option.some.inj (prev.symm.trans stored)
        rcases lt_or_eq_of_le (same.le.trans incoming) with lag | aligned
        · exact classLag lag
        · exact .sameLevelException installed same.symm aligned.symm
            (by simpa only [oldName, ← same] using exception)
  · push Not at noDrop
    obtain ⟨h,hk,i,decrease⟩ := noDrop
    exact .drop hk.le decrease

/-- Connect the actual matching-branch failure to the selected Test,
its settled replacement, and both certified histories. -/
theorem matching_ready_probe_failure_has_classified_rank_history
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
            (a ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source oldEdge) (W.target oldEdge)) ∧
            (entry.sendAt ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source newEdge) (W.target newEdge)) ∧
            Nonempty (CertifiedOverlapConnect W r overlap.port overlap.service) := by
  obtain ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,ak,change,stays,overlap⟩ :=
    matching_ready_probe_failure_has_certified_first_overlap run distinct onePort event head awake ready
      same counts linked forest earlier failure
  have rank := entry.classify_physical_test_rank run distinct onePort sent ak (stays k ak.le le_rfl)
    (forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt kn)))
    (fun h hk => earlier h (hk.trans_le (Nat.succ_le_of_lt kn)))
  exact ⟨e,a,old,tag,u,direction,sent,k,kn,core,entry,ak,change,stays,rank,overlap⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSReciprocalRankOrigin
import DistributedAlgorithms.IOA.AsyncGHSFreshCoreLagDrop

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Normalize a physical core announcement to a completed-rank origin on its
undirected edge, or keep a concrete prior event blocking that conclusion. -/
theorem CoreAnnouncementAt.certified_rank_origin_or_prior_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n j p level} (jn : j < n)
    (announcement : CoreAnnouncementAt W.toLinks r p j level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    (∃ q h, (q = p ∨ q = W.reverse p) ∧ h ≤ j ∧
      CoreAnnouncementAt W.toLinks r q h level ∧
      (CompletedRankOrigin W r (W.reverse q) h level ∨
        (¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q) ∧
          (r.stateAt h (.inl (W.source q))).level < completedLevels W r h (W.source q)) ∨
        ∃ cert : CertifiedOverlapConnect W r (W.reverse q) h, ∃ stage < cert.sendAt,
          JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage h)) ∨
    (∃ h < j, ∃ tag t tail, r.events.get? h = some (.internal (W.target p) (), t) ∧
      (r.stateAt h (.inl (W.target p))).inbox = (W.reverse p, .connect tag) :: tail ∧
      tag < (wake (W.incident (W.target p)) W.weight
        {r.stateAt h (.inl (W.target p)) with inbox := tail}).level) ∨
    (∃ h < n, ∃ i, (r.stateAt (h+1) (.inl i)).level < (r.stateAt h (.inl i)).level) := by
  have reflect {q h} (port : q = p ∨ q = W.reverse p) (time : h ≤ j)
      (origin : CoreAnnouncementAt W.toLinks r q h level)
      (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q)) :
      CompletedRankOrigin W r (W.reverse q) h level ∨
        (¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q) ∧
          (r.stateAt h (.inl (W.source q))).level < completedLevels W r h (W.source q)) ∨
        ∃ cert : CertifiedOverlapConnect W r (W.reverse q) h, ∃ stage < cert.sendAt,
          JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage h := by
    have hn := time.trans_lt jn
    obtain ⟨cert, result | lag | stale⟩ := CoreAnnouncementAt.fresh_rank_origin_or_lag_or_stale_probe
      run distinct onePort hn origin fresh forest earlier (fun k kh => (earlier k (kh.trans_lt hn)).counts)
    · exact Or.inl result
    · exact Or.inr (Or.inl ⟨fresh,lag⟩)
    · exact Or.inr (Or.inr ⟨cert, stale⟩)
  rcases CoreAnnouncementAt.fresh_or_reciprocal_rank_origin run distinct onePort jn announcement forest
    (fun k kn => (earlier k kn).completedInitiate) with fresh | ⟨h, hj, first, reciprocal | absorbs⟩ | drop
  · exact Or.inl ⟨p, j, Or.inl rfl, le_rfl, announcement, reflect (Or.inl rfl) le_rfl announcement fresh⟩
  · have uncompleted : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse p)) (W.target (W.reverse p)) :=
      fun edge => first (by simpa only [W.source_reverse, W.target_reverse] using edge.symm)
    exact Or.inl ⟨W.reverse p, h, Or.inr rfl, hj.le, reciprocal,
      reflect (Or.inr rfl) hj.le reciprocal uncompleted⟩
  · exact Or.inr (Or.inl ⟨h, hj, absorbs⟩)
  · exact Or.inr (Or.inr drop)

/-- A concrete alternative to an equal-rank birth for a stored core. -/
inductive CoreRankOriginException (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n name level : Nat) : Prop where
  | staleConnect {p h stage} (before : h < n) (weight : W.weight p = name)
      (announced : CoreAnnouncementAt W.toLinks r p h level)
      (cert : CertifiedOverlapConnect W r (W.reverse p) h) (prior : stage < cert.sendAt)
      (obstruction : JoinLevelObstruction W.toLinks r (W.reverse p) cert.tag stage h)
  | reciprocalAbsorption {p j h tag t tail} (before : j < n) (weight : W.weight p = name)
      (announced : CoreAnnouncementAt W.toLinks r p j level) (prior : h < j)
      (event : r.events.get? h = some (.internal (W.target p) (), t))
      (head : (r.stateAt h (.inl (W.target p))).inbox = (W.reverse p, .connect tag) :: tail)
      (lower : tag < (wake (W.incident (W.target p)) W.weight
        {r.stateAt h (.inl (W.target p)) with inbox := tail}).level)
  | levelDrop {h i} (before : h < n)
      (drop : (r.stateAt (h+1) (.inl i)).level < (r.stateAt h (.inl i)).level)

omit [DecidableEq Node] in
private theorem completed_component_reaches_named_port
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {a i p q}
    (weight : W.weight p = W.weight q)
    (source : (CompletedJoinGraph W r a).Reachable i (W.source p))
    (target : (CompletedJoinGraph W r a).Reachable i (W.target p)) :
    (CompletedJoinGraph W r a).Reachable i (W.source q) := by
  have edge (e : Port) : s(W.source e,W.target e) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨e,rfl,rfl⟩
  have same : s(W.source p,W.target p) = s(W.source q,W.target q) := by
    apply distinct (edge p) (edge q)
    rw [← W.correct_weight, ← W.correct_weight, weight]
  rcases Sym2.eq_iff.mp same with ⟨endpoint,_⟩ | ⟨_,endpoint⟩
  · exact endpoint ▸ source
  · exact endpoint ▸ target

/-- Under completed-link Initiates, an installed core can be traced to an
equal-rank birth in its component or to a concrete earlier protocol event. -/
theorem stored_core_completed_rank_origin_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a n i name} (an : a ≤ n)
    (stored : (r.stateAt a (.inl i)).core = some name)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    let level := (r.stateAt a (.inl i)).level
    (∃ p h, W.weight p = name ∧ h < n ∧ CompletedRankOrigin W r p h level ∧
      (CompletedJoinGraph W r n).Reachable i (W.source p)) ∨
    CoreRankOriginException W r n name level := by
  dsimp
  obtain ⟨p,j,ja,weight,announced⟩ := (stored_core_has_seed run stored).has_announcement
  have jn := ja.trans_le an
  rcases announced.certified_rank_origin_or_prior_exception run distinct onePort jn forest earlier with
    ⟨q,h,orientation,hj,normalized,birth | ⟨fresh,lag⟩ | ⟨cert,stage,prior,obstruction⟩⟩ |
    ⟨h,hj,tag,t,tail,event,head,lower⟩ | ⟨h,hn,x,drop⟩
  all_goals try
    have hn := hj.trans_lt jn
    have named : W.weight q = name := by
      rcases orientation with rfl | rfl
      · exact weight.symm
      · simpa only [W.toLinks.weight_reverse] using weight.symm
  · have namedReverse : W.weight (W.reverse q) = name := by simpa only [W.toLinks.weight_reverse] using named
    have good : InitiatesUseCompletedLinks W r a :=
      fun k ka => (earlier k (ka.trans_le an)).completedInitiate
    obtain ⟨edge,edgeName,_,source,target⟩ := stored_core_in_completed_component W run good stored
    have reach := completed_component_reaches_named_port distinct
      (edgeName.trans namedReverse.symm) source target
    exact Or.inl ⟨W.reverse q,h,namedReverse,hn,birth,
      reach.mono (completed_join_graph_mono W an)⟩
  · obtain ⟨_,_,_,_,_,_,z,_,zh,drop⟩ :=
      normalized.fresh_receiver_lag_requires_prior_drop run distinct onePort hn lag fresh forest earlier
    exact Or.inr (.levelDrop (zh.trans hn) drop)
  · exact Or.inr (.staleConnect hn named normalized cert prior obstruction)
  · exact Or.inr (.reciprocalAbsorption jn weight.symm announced hj event head lower)
  · exact Or.inr (.levelDrop hn drop)

/-- Compare cores installed at possibly different times. Once their nodes
are connected, distinct names at the common completed rank expose at least
one earlier exception to the equal-rank birth argument. -/
theorem different_stored_cores_at_one_completed_rank_require_prior_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a b n i j first second level} (an : a ≤ n) (bn : b ≤ n)
    (firstCore : (r.stateAt a (.inl i)).core = some first)
    (secondCore : (r.stateAt b (.inl j)).core = some second)
    (firstLevel : (r.stateAt a (.inl i)).level = level)
    (secondLevel : (r.stateAt b (.inl j)).level = level)
    (different : first ≠ second)
    (connected : (CompletedJoinGraph W r n).Reachable i j)
    (rank : completedLevels W r n i = level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    CoreRankOriginException W r n first level ∨ CoreRankOriginException W r n second level := by
  have old := stored_core_completed_rank_origin_or_exception run distinct onePort an firstCore forest earlier
  have new := stored_core_completed_rank_origin_or_exception run distinct onePort bn secondCore forest earlier
  dsimp at old new
  rw [firstLevel] at old
  rw [secondLevel] at new
  rcases old with ⟨p,h,pName,hn,pBirth,pReach⟩ | exception
  · rcases new with ⟨q,k,qName,kn,qBirth,qReach⟩ | exception
    · obtain ⟨_,same⟩ :=
        completed_rank_origin_unique run forest rank pBirth hn qBirth kn pReach (connected.trans qReach)
      exact (different (pName.symm.trans (same ▸ qName))).elim
    · exact Or.inr exception
  · exact Or.inl exception

/-- A settled installation that replaces a core while an actual probe is
live exposes an earlier origin exception when both installations have the
same level as the observed completed component. -/
theorem SettledProbeCoreEntry.same_rank_replacement_has_prior_origin_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {k n i core} (entry : SettledProbeCoreEntry W.toLinks r i k core) (kn : k < n)
    (sameLevel : (r.stateAt k (.inl i)).level = entry.level)
    (rank : completedLevels W r n i = entry.level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ h < n, BoundaryCertificate W r h) :
    ∃ previous, (r.stateAt k (.inl i)).core = some previous ∧ previous ≠ core ∧
      (CoreRankOriginException W r n previous entry.level ∨
        CoreRankOriginException W r n core entry.level) := by
  cases old : (r.stateAt k (.inl i)).core with
  | none =>
    have empty := coreless_slot_empty run k i old
    rw [entry.liveAtInstallation] at empty
    cases empty
  | some previous =>
    have different : previous ≠ core := by
      intro same
      exact entry.previous (same ▸ old)
    have after : r.stateAt (k+1) = entry.afterInstallation := by
      simp only [Path.stateAt, entry.installation]
    have newCore : (r.stateAt (k+1) (.inl i)).core = some core := after ▸ entry.installed
    have newLevel : (r.stateAt (k+1) (.inl i)).level = entry.level := by
      rw [after, service_head_effect run.2 entry.installation entry.head, dispatch_initiate_sets_level]
    exact ⟨previous, rfl, different,
      different_stored_cores_at_one_completed_rank_require_prior_exception run distinct onePort
        kn.le (Nat.succ_le_of_lt kn) old newCore sameLevel newLevel different
        SimpleGraph.Reachable.rfl rank forest earlier⟩


end DistributedAlgorithms.GHS.Protocol


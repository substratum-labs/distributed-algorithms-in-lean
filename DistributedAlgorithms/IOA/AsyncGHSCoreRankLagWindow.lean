import DistributedAlgorithms.IOA.AsyncGHSCoreSeedRankReflection

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- When a lagging receiver announces the rank later observed in its
component, that logical rank was already established before the service.
The receiver's rank stays fixed throughout the intervening interval. -/
theorem CoreAnnouncementAt.rank_stays_fixed_after_receiver_lag
    (run : r.IsExecution (network W.toLinks)) {h n p i level}
    (announcement : CoreAnnouncementAt W.toLinks r p h level)
    (lag : (r.stateAt h (.inl (W.source p))).level < completedLevels W r h (W.source p))
    (attached : (CompletedJoinGraph W r n).Reachable i (W.source p))
    (rank : completedLevels W r n i = level) :
    (r.stateAt h (.inl (W.source p))).level + 1 = level ∧
      ∀ j, h ≤ j → j ≤ n → completedLevels W r j (W.source p) = level := by
  obtain ⟨_,tail,_,_,_,_,_,successor⟩ := announcement
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.source p)) (w := W.weight)
    (s := {r.stateAt h (.inl (W.source p)) with inbox := tail})
    (fun asleep => coreless_level_invariant.stateAt run h _
      (sleeping_core_invariant.stateAt run h _ asleep))
  rw [wakeLevel] at successor
  have lower : level ≤ completedLevels W r h (W.source p) :=
    successor ▸ Nat.succ_le_of_lt lag
  have upper : completedLevels W r n (W.source p) = level :=
    (completedLevels_eq_of_reachable W attached).symm.trans rank
  refine ⟨successor.symm, ?_⟩
  intro j hj jn
  have fromStart := completedLevels_mono W hj (W.source p) (r := r)
  have toEnd := completedLevels_mono W jn (W.source p) (r := r)
  exact le_antisymm (toEnd.trans_eq upper) (lower.trans fromStart)

omit [DecidableEq Node] in
private theorem SettledProbeCoreEntry.not_connect_service
    {k i core} (entry : SettledProbeCoreEntry W.toLinks r i k core)
    {x q tag t tail} (event : r.events.get? k = some (.internal x (), t))
    (head : (r.stateAt k (.inl x)).inbox = (q, .connect tag) :: tail) : False := by
  have sameEvent := Prod.mk.inj (Option.some.inj (entry.installation.symm.trans event))
  have sameNode := (PointToPoint.Action.internal.inj sameEvent.1).1
  subst x
  have samePacket := (Prod.mk.inj (List.cons.inj (entry.head.symm.trans head)).1).2
  cases samePacket

/-- An actual settled Initiate changes neither the completed graph nor its
logical rank. A same-level live-probe replacement therefore either occurs
at a lagging process or has a witnessed origin exception strictly before
the installation itself. -/
theorem SettledProbeCoreEntry.same_level_replacement_has_lag_or_earlier_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {k i core} (entry : SettledProbeCoreEntry W.toLinks r i k core)
    (sameLevel : (r.stateAt k (.inl i)).level = entry.level)
    (forest : (BranchGraph W (r.stateAt (k+1))).IsAcyclic)
    (earlier : ∀ h < k+1, BoundaryCertificate W r h) :
    entry.level < completedLevels W r k i ∨
      ∃ previous, (r.stateAt k (.inl i)).core = some previous ∧ previous ≠ core ∧
        (CoreRankOriginException W r k previous entry.level ∨
          CoreRankOriginException W r k core entry.level) := by
  have graph : CompletedJoinGraph W r (k+1) = CompletedJoinGraph W r k := by
    rcases completed_join_graph_step W (r := r) (n := k) with unchanged | ⟨e, done, _, _⟩
    · exact unchanged
    · obtain ⟨tag,t,tail,event,head,_⟩ := done
      exact (entry.not_connect_service event head).elim
  have bound := (earlier k (Nat.lt_succ_self k)).upper i
  rw [sameLevel] at bound
  rcases lt_or_eq_of_le bound with lag | aligned
  · exact Or.inl lag
  have nextRank : completedLevels W r (k+1) i = entry.level := by
    rw [completedLevels_at_unchanged_graph W graph]
    exact aligned.symm
  obtain ⟨previous, old, different, exception⟩ :=
    entry.same_rank_replacement_has_prior_origin_exception run distinct onePort (Nat.lt_succ_self k)
      sameLevel nextRank forest earlier
  have before {name} (exception : CoreRankOriginException W r (k+1) name entry.level) :
      CoreRankOriginException W r k name entry.level := by
    cases exception with
    | staleConnect hk weight announced cert prior obstruction =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with strict | now
      · exact .staleConnect strict weight announced cert prior obstruction
      · subst_vars
        obtain ⟨_,_,_,event,head,_,_,_⟩ := announced
        exact (entry.not_connect_service event head).elim
    | reciprocalAbsorption jk weight announced prior event head lower =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ jk) with strict | now
      · exact .reciprocalAbsorption strict weight announced prior event head lower
      · subst_vars
        obtain ⟨_,_,_,actual,inbox,_,_,_⟩ := announced
        exact (entry.not_connect_service actual inbox).elim
    | @levelDrop h x hk drop =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with strict | now
      · exact .levelDrop strict drop
      · subst h
        have after : r.stateAt (k+1) = entry.afterInstallation := by
          simp only [Path.stateAt, entry.installation]
        by_cases owner : x = i
        · subst x
          rw [after, service_head_effect run.2 entry.installation entry.head,
            dispatch_initiate_sets_level, sameLevel] at drop
          exact (Nat.lt_irrefl _ drop).elim
        · rw [after, internal_other_node W.toLinks (run.2 k _ _ entry.installation) (Ne.symm owner)] at drop
          exact (Nat.lt_irrefl _ drop).elim
  exact Or.inr ⟨previous, old, different, exception.imp before before⟩


end DistributedAlgorithms.GHS.Protocol


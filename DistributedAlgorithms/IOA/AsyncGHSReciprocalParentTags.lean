import DistributedAlgorithms.IOA.AsyncGHSLaterInitiate

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The latest installed parent, including the exact physical
Initiate that installed the endpoint's tag. -/
structure ParentInstallation (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (p : Port) where
  installation : Nat
  sentAt : Nat
  mode : Mode
  core : Nat
  sentState : Config Node Port
  delivery : Nat
  deliveryLabels : List (Nat × (Port × Packet))
  deliveryBeforeInstallation : delivery < installation
  installedHead : inboxOccurrences G r (G.source p) installation =
    (delivery,p,.initiate (r.stateAt n (.inl (G.source p))).level core mode) :: deliveryLabels
  ordinal : WireOccurrenceMatch r (G.reverse p) sentAt delivery
  sendBeforeInstallation : sentAt < installation
  installedBeforeObservation : installation < n
  actual : InstallsOn r (G.source p) installation p
  epoch : NoInstallation r (G.source p) (installation+1) n
  coreAtObservation : (r.stateAt n (.inl (G.source p))).core = some core
  sent : r.events.get? sentAt =
    some (.send (G.reverse p) (.initiate (r.stateAt n (.inl (G.source p))).level core mode),sentState)

theorem latest_parent_has_precise_initiate (run : r.IsExecution (network G)) {n p}
    (parent : (r.stateAt n (.inl (G.source p))).parent = some p) :
    Nonempty (ParentInstallation G r n p) := by
  obtain ⟨j,before,installed,epoch⟩ := latest_parent_installation run parent
  obtain ⟨t,l,f,mode,tail,event,head⟩ := installed
  have next : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have effect := service_head_effect run.2 event head
  have kept := metadata_preserved_without_installation run before epoch
  rw [next] at kept
  have core := kept.1.trans ((congrArg State.core effect).trans (dispatch_initiate_stores_core ..))
  have level := kept.2.1.trans ((congrArg State.level effect).trans (dispatch_initiate_sets_level ..))
  obtain ⟨d,earlier,labels,u,front,received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a,prior,v,sent,ordinal⟩ := receive_has_wire_occurrence run received
  exact ⟨⟨j,a,mode,f,v,d,labels,earlier,by rw [level]; exact front,ordinal,
    prior.trans earlier,before,⟨t,l,f,mode,tail,event,head⟩,epoch,core,
    by rw [level]; exact sent⟩⟩

theorem ParentInstallation.cast_installation {n p q} (equal : p = q)
    (x : ParentInstallation G r n p) :
    (equal ▸ x : ParentInstallation G r n q).installation = x.installation := by
  cases equal
  rfl

theorem ParentInstallation.observe_sender_after_its_final_installation
    (run : r.IsExecution (network G)) {n p}
    (child : ParentInstallation G r n p) (parent : ParentInstallation G r n (G.reverse p))
    (later : parent.installation ≤ child.sentAt)
    (different : (r.stateAt n (.inl (G.source p))).core ≠ (r.stateAt n (.inl (G.target p))).core) :
    (r.stateAt n (.inl (G.source p))).level = (r.stateAt n (.inl (G.target p))).level + 1 ∧
      child.core = G.weight p ∧ child.mode = .searching := by
  have strict : parent.installation < child.sentAt := by
    rcases lt_or_eq_of_le later with early | equal
    · exact early
    · obtain ⟨t,l,f,mode,tail,event,head⟩ := parent.actual
      have conflict := congrArg Prod.fst (Option.some.inj (child.sent.symm.trans (equal ▸ event)))
      cases conflict
  have before := child.sendBeforeInstallation.trans child.installedBeforeObservation
  have stable := (metadata_preserved_without_installation run before.le
    (i := G.source (G.reverse p)) (fun k lower upper => parent.epoch k (strict.trans_le lower) upper))
  rw [G.source_reverse p] at stable
  have form := sent_initiate_advertises_current_tag_or_successor run child.sent
  dsimp only at form
  rw [G.source_reverse p] at form
  rcases form with ordinary | ⟨level,core,mode⟩
  · exact (different (child.coreAtObservation.trans (stable.1.trans ordinary.1).symm)).elim
  · exact ⟨level.trans (congrArg (· + 1) stable.2.1.symm),core.trans (G.weight_reverse p),mode⟩

/-- Reciprocal parents can have different final cores only if their
installing Initiates crossed in flight, or one is a successor
announcement sent after its sender's final installation. -/
theorem distinct_reciprocal_parent_cores_require_crossing_or_timed_successor
    (run : r.IsExecution (network G)) {n p}
    (left : (r.stateAt n (.inl (G.source p))).parent = some p)
    (right : (r.stateAt n (.inl (G.target p))).parent = some (G.reverse p))
    (different : (r.stateAt n (.inl (G.source p))).core ≠ (r.stateAt n (.inl (G.target p))).core) :
    ∃ first : ParentInstallation G r n p, ∃ second : ParentInstallation G r n (G.reverse p),
      (first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
      (second.installation ≤ first.sentAt ∧
        (r.stateAt n (.inl (G.source p))).level = (r.stateAt n (.inl (G.target p))).level + 1 ∧
        first.core = G.weight p ∧ first.mode = .searching) ∨
      (first.installation ≤ second.sentAt ∧
        (r.stateAt n (.inl (G.target p))).level = (r.stateAt n (.inl (G.source p))).level + 1 ∧
        second.core = G.weight p ∧ second.mode = .searching) := by
  obtain ⟨first⟩ := latest_parent_has_precise_initiate run left
  have reverse : (r.stateAt n (.inl (G.source (G.reverse p)))).parent = some (G.reverse p) :=
    (G.source_reverse p).symm ▸ right
  obtain ⟨second⟩ := latest_parent_has_precise_initiate run reverse
  refine ⟨first,second,?_⟩
  by_cases lateFirst : second.installation ≤ first.sentAt
  · exact Or.inr (Or.inl ⟨lateFirst,first.observe_sender_after_its_final_installation run second lateFirst different⟩)
  by_cases lateSecond : first.installation ≤ second.sentAt
  · have differ : (r.stateAt n (.inl (G.source (G.reverse p)))).core ≠
        (r.stateAt n (.inl (G.target (G.reverse p)))).core := by
      rw [G.source_reverse p,G.target_reverse p]
      exact Ne.symm different
    let swapped : ParentInstallation G r n (G.reverse (G.reverse p)) :=
      (G.reverse_reverse p).symm ▸ first
    have late : swapped.installation ≤ second.sentAt := by
      rw [show swapped.installation = first.installation from first.cast_installation (G.reverse_reverse p).symm]
      exact lateSecond
    have result := second.observe_sender_after_its_final_installation run swapped late differ
    rw [G.source_reverse p,G.target_reverse p,G.weight_reverse p] at result
    exact Or.inr (Or.inr ⟨lateSecond,result⟩)
  · exact Or.inl ⟨Nat.lt_of_not_ge lateFirst,Nat.lt_of_not_ge lateSecond⟩

theorem distinct_reciprocal_parent_cores_require_crossing_or_successor
    (run : r.IsExecution (network G)) {n p}
    (left : (r.stateAt n (.inl (G.source p))).parent = some p)
    (right : (r.stateAt n (.inl (G.target p))).parent = some (G.reverse p))
    (different : (r.stateAt n (.inl (G.source p))).core ≠ (r.stateAt n (.inl (G.target p))).core) :
    ∃ first : ParentInstallation G r n p, ∃ second : ParentInstallation G r n (G.reverse p),
      (first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
      ((r.stateAt n (.inl (G.source p))).level = (r.stateAt n (.inl (G.target p))).level + 1 ∧
        first.core = G.weight p ∧ first.mode = .searching) ∨
      ((r.stateAt n (.inl (G.target p))).level = (r.stateAt n (.inl (G.source p))).level + 1 ∧
        second.core = G.weight p ∧ second.mode = .searching) := by
  obtain ⟨first,second,crossed | left | right⟩ :=
    distinct_reciprocal_parent_cores_require_crossing_or_timed_successor run left right different
  · exact ⟨first,second,Or.inl crossed⟩
  · exact ⟨first,second,Or.inr (Or.inl left.2)⟩
  · exact ⟨first,second,Or.inr (Or.inr right.2)⟩

/-- In a live fair Branch forest, unbounded reciprocal ChangeRoot
traffic requires an old Test or a distinct-core reciprocal-parent
pair carrying the exact crossing or successor witness. -/
theorem reciprocal_changeRoot_requires_old_test_or_crossing_or_successor
    [Countable Node] [Countable Port] [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    {p} (forward : UnboundedChangeRootOn r p) (backward : UnboundedChangeRootOn r (W.reverse p)) :
    ∃ b, MutualBranchBest W.toLinks (r.stateAt b) p ∧
      ((∃ q, (q = p ∨ q = W.reverse p) ∧
          (r.stateAt b (.inl (W.source q))).parent = some q ∧ ∃ j k, j < k ∧ k < b ∧
          InstallsOn r (W.source q) j q ∧ NoInstallation r (W.source q) (j+1) b ∧
          ∃ x : AcceptExchange W.toLinks r k (W.source q) q, x.testSend < j) ∨
        ((r.stateAt b (.inl (W.source p))).parent = some p ∧
          (r.stateAt b (.inl (W.target p))).parent = some (W.reverse p) ∧
          (r.stateAt b (.inl (W.source p))).core ≠ (r.stateAt b (.inl (W.target p))).core ∧
          ∃ first : ParentInstallation W.toLinks r b p,
            ∃ second : ParentInstallation W.toLinks r b (W.reverse p),
              (first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
              ((r.stateAt b (.inl (W.source p))).level = (r.stateAt b (.inl (W.target p))).level + 1 ∧
                first.core = W.weight p ∧ first.mode = .searching) ∨
              ((r.stateAt b (.inl (W.target p))).level = (r.stateAt b (.inl (W.source p))).level + 1 ∧
                second.core = W.weight p ∧ second.mode = .searching))) := by
  obtain ⟨b,selected,older | ⟨left,right,different⟩⟩ :=
    reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores W fair live onePort forest forward backward
  · exact ⟨b,selected,Or.inl older⟩
  · exact ⟨b,selected,Or.inr ⟨left,right,different,
      distinct_reciprocal_parent_cores_require_crossing_or_successor fair.1 left right different⟩⟩


end DistributedAlgorithms.GHS.Protocol


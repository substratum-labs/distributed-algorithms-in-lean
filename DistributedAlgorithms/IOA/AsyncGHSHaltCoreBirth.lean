import DistributedAlgorithms.IOA.AsyncGHSHaltRankLag
import DistributedAlgorithms.IOA.AsyncGHSPhysicalRankOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A certified equal-rank birth stages the physical searching
successor at that very completion. The receiver's upper bound and
the exact retained sending rank exclude strict absorption there. -/
theorem CompletedRankOrigin.has_physical_searching_announcement
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e birth level observation} (origin : CompletedRankOrigin W r e birth level)
    (before : birth < observation)
    (forest : (BranchGraph W (r.stateAt observation)).IsAcyclic)
    (earlier : ∀ k < observation, BoundaryCertificate W r k) :
    let announced := (r.stateAt birth (.inl (W.target e))).level + 1
    CoreAnnouncementAt W.toLinks r (W.reverse e) birth announced ∧
      announced ≤ level ∧
      (announced = level ↔ (r.stateAt birth (.inl (W.target e))).level =
        completedLevels W r birth (W.target e)) := by
  obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort
    before origin.completed origin.fresh forest earlier
  obtain ⟨tag,t,tail,event,head,completed⟩ := origin.completed
  have tagged := Packet.connect.inj (Prod.mk.inj (List.cons.inj (head.symm.trans cert.head)).1).2
  have aligned : tag = completedLevels W r birth (W.target e) :=
    tagged.trans (cert.serviceRank.trans origin.equalBelow)
  let prior := {r.stateAt birth (.inl (W.target e)) with inbox := tail}
  have wakes := wake_keeps_level_of_sleep_zero (ports := W.incident (W.target e)) (w := W.weight)
    (s := prior) (fun asleep => coreless_level_invariant.stateAt run birth _
      (sleeping_core_invariant.stateAt run birth _ asleep))
  have leTag : (wake (W.incident (W.target e)) W.weight prior).level ≤ tag := by
    rw [wakes,aligned]
    exact (earlier birth before).upper _
  have marked : (wake (W.incident (W.target e)) W.weight prior).status (W.reverse e) ≠ .basic :=
    completed.resolve_left (Nat.not_lt_of_ge leTag)
  have logicalBirth : level = completedLevels W r birth (W.target e) + 1 :=
    origin.successor.trans (congrArg (· + 1) origin.equalBelow)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold CoreAnnouncementAt
    rw [W.toLinks.source_reverse]
    exact ⟨tag,tail,t,event,head,marked,leTag,by rw [wakes]⟩
  · rw [logicalBirth]
    exact Nat.succ_le_succ ((earlier birth before).upper _)
  · rw [logicalBirth]
    exact ⟨Nat.succ.inj,congrArg Nat.succ⟩

/-- If a settled absorption occurs on the active core at that rank,
it is the reciprocal second completion of the edge. The actual
logical birth is earlier and uses the opposite Connect direction. -/
theorem SettledAbsorption.on_current_core_is_reciprocal
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e core stage birth level name}
    (root : SettledAbsorption W.toLinks r e stage level name)
    (origin : CompletedRankOrigin W r core birth level)
    (sameEdge : s(W.source e,W.target e) = s(W.source core,W.target core))
    (upper : (r.stateAt stage (.inl (W.source e))).level ≤ completedLevels W r stage (W.source e)) :
    birth < stage ∧ e = core := by
  have atLeast : level ≤ completedLevels W r stage (W.source e) := by
    rwa [root.root_level run] at upper
  have earlier : birth < stage := by
    by_contra! notEarlier
    have across := atLeast.trans (completedLevels_mono W notEarlier (W.source e))
    rcases Sym2.eq_iff.mp sameEdge with ⟨same,_⟩ | ⟨same,_⟩
    · rw [same,origin.successor] at across
      omega
    · rw [same,origin.successor,origin.equalBelow] at across
      omega
  refine ⟨earlier,?_⟩
  rcases Sym2.eq_iff.mp sameEdge with ⟨source,target⟩ | ⟨source,target⟩
  · exact onePort source target
  · have sameWire : core = W.reverse e := onePort
      (target.symm.trans (W.source_reverse e).symm) (source.symm.trans (W.target_reverse e).symm)
    have complete := origin.completed
    rw [sameWire] at complete
    obtain ⟨tag,t,tail,event,head,done⟩ := complete
    rw [W.toLinks.target_reverse] at event head done
    rw [W.toLinks.reverse_reverse] at head done
    have lower : CompletedConnect (W.incident (W.source e)) W.weight
        {r.stateAt stage (.inl (W.source e)) with inbox := root.tail} e root.incomingLevel :=
      Or.inl (root.wokenLevel.symm ▸ root.lower)
    exact (earlier.ne (completed_connect_index_unique run event head done root.service root.head lower)).elim

/-- The core alternative at a certified halt now includes the
physical searching successor at its genuine core birth. -/
theorem HaltReportTrace.halt_has_searching_core_birth_or_protocol_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (certified : ∀ k ≤ h, BoundaryCertificate W r k) :
    trace.localInstall.HasRankLag h ∨ trace.peerInstall.HasRankLag h ∨
      trace.localInstall.HasParentException ∨ trace.peerInstall.HasParentException ∨
      ∃ core birth, LogicalParticipationCore W r h i core birth ∧
        s(i,W.target trace.parent) = s(W.source core,W.target core) ∧
        CoreAnnouncementAt W.toLinks r (W.reverse core) birth
          ((r.stateAt birth (.inl (W.target core))).level + 1) := by
  rcases trace.halt_uses_core_or_has_rank_or_parent_history run distinct onePort forest certified with
    left | right | localException | peerException | ⟨core,birth,logical,edge⟩
  · exact Or.inl left
  · exact Or.inr (Or.inl right)
  · exact Or.inr (Or.inr (Or.inl localException))
  · exact Or.inr (Or.inr (Or.inr (Or.inl peerException)))
  · have announcement := logical.origin.has_physical_searching_announcement run distinct onePort
      logical.earlier forest (fun k kh => certified k kh.le)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨core,birth,logical,edge,announcement.1⟩)))


end DistributedAlgorithms.GHS.Protocol


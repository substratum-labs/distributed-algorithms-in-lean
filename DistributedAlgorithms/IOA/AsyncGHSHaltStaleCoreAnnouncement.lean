import DistributedAlgorithms.IOA.AsyncGHSHaltStaleCoreSend
import DistributedAlgorithms.IOA.AsyncGHSOutboxDrain

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem internal_outbox_is_empty
    (run : r.IsExecution (network W.toLinks)) {i j t}
    (event : r.events.get? j = some (.internal i (),t)) :
    (r.stateAt j (.inl i)).outbox = [] := by
  have part : Participates (process W.toLinks i) (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := (run.2 j _ t event).2 (.inl i)
  have move : localStep W.toLinks i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact move.2.2.2.2.1

/-- Normalizing a searching `CoreAnnouncementAt` at `i` on `trace.parent`
occurring at `a < m < trace.localInstall.sentAt` (before the peer's
threshold-crossing installation `m`) discharges both the
reverse-orientation fresh core birth and fresh receiver lag into actual
level drops before `h`. In the forward fresh-birth case, the empty
outbox at `m` forces the birth `Initiate` on `W.reverse trace.parent` to
be physically sent strictly before `m` (hence strictly before
`trace.localInstall.sentAt`). -/
theorem HaltReportTrace.stale_core_announcement_classified
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h m a u} (trace : HaltReportTrace W r i h)
    (aLtM : a < m)
    (mLtLocal : m < trace.localInstall.sentAt)
    (mEvent : r.events.get? m = some (.internal (W.target trace.parent) (),u))
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (ann : CoreAnnouncementAt W.toLinks r trace.parent a (r.stateAt h (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q birth, (q = trace.parent ∨ q = W.reverse trace.parent) ∧ birth ≤ a ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage birth) ∨
    (∃ b < a, ∃ tag t tail,
      r.events.get? b = some (.internal (W.target trace.parent) (),t) ∧
      (r.stateAt b (.inl (W.target trace.parent))).inbox =
        (W.reverse trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident (W.target trace.parent)) W.weight
        {r.stateAt b (.inl (W.target trace.parent)) with inbox := tail}).level) ∨
    (∃ birth ≤ a, ∃ s0, birth < s0 ∧ s0 < m ∧ s0 < trace.localInstall.sentAt ∧
      CompletedRankOrigin W r trace.parent birth (r.stateAt h (.inl i)).level ∧
      CoreAnnouncementAt W.toLinks r (W.reverse trace.parent) birth (r.stateAt h (.inl i)).level ∧
      ∃ t0, r.events.get? s0 = some (.send (W.reverse trace.parent)
        (.initiate (r.stateAt h (.inl i)).level (W.weight (W.reverse trace.parent)) .searching),t0)) := by
  let hi := (r.stateAt h (.inl i)).level
  let peer := W.target trace.parent
  have mh : m < h := mLtLocal.trans
    (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
  have ah : a < h := aLtM.trans mh
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  rcases ann.certified_rank_origin_or_prior_exception run distinct onePort ah forest earlier with
      ⟨q,birth,qDir,birthLeA,annBirth,origin | ⟨fresh,lag⟩ | ⟨cert,stage,stageBefore,obs⟩⟩ |
      ⟨b,bLtA,tag,t,tail,bEvent,bHead,bStrict⟩ |
      ⟨d,dLtH,x,drop⟩
  · rcases qDir with rfl | rfl
    · obtain ⟨d,dLtH,desc⟩ :=
        trace.reverse_birth_lagged_peer_forces_drop run origin annBirth lower linked
      exact Or.inl ⟨d,dLtH,peer,desc⟩
    · rw [W.toLinks.reverse_reverse] at origin
      obtain ⟨remote,rest,after,atService,head,marked,ready,rank⟩ := annBirth
      have effect : (after (.inl (W.source (W.reverse trace.parent)))).outbox =
          (wake (W.incident (W.source (W.reverse trace.parent))) W.weight
            {r.stateAt birth (.inl (W.source (W.reverse trace.parent))) with inbox := rest}).outbox ++
            [(W.reverse trace.parent,.initiate hi (W.weight (W.reverse trace.parent)) .searching)] := by
        rw [service_head_effect run.2 atService head]
        change (receiveConnect (W.incident (W.source (W.reverse trace.parent))) W.weight
          {r.stateAt birth (.inl (W.source (W.reverse trace.parent))) with inbox := rest}
          (W.reverse trace.parent) remote).outbox = _
        unfold receiveConnect
        dsimp only
        rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
        unfold emit
        dsimp [hi]
        rw [rank]
      have queued : (W.reverse trace.parent,
          .initiate hi (W.weight (W.reverse trace.parent)) .searching) ∈
          (r.stateAt (birth+1) (.inl peer)).outbox := by
        have start : r.stateAt (birth+1) = after := by simp only [Path.stateAt,atService]
        rw [start]
        rw [W.source_reverse] at effect
        rw [effect]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have absentAtM : (W.reverse trace.parent,
          .initiate hi (W.weight (W.reverse trace.parent)) .searching) ∉
          (r.stateAt m (.inl peer)).outbox := by
        rw [internal_outbox_is_empty run mEvent]
        exact List.not_mem_nil
      have birthLtM : birth < m := birthLeA.trans_lt aLtM
      obtain ⟨s0,birthSuccLeS0,s0LtM,t0,sent0⟩ := outgoing_disappearance_has_send run
        (Nat.succ_le_of_lt birthLtM) queued absentAtM
      exact Or.inr (Or.inr (Or.inr
        ⟨birth,birthLeA,s0,birthSuccLeS0,s0LtM,s0LtM.trans mLtLocal,origin,
          ⟨remote,rest,after,atService,head,marked,ready,rank⟩,t0,sent0⟩))
  · obtain ⟨_,_,_,_,_,_,z,_,zLtBirth,desc⟩ :=
      annBirth.fresh_receiver_lag_requires_prior_drop run distinct onePort
        (birthLeA.trans_lt ah) lag fresh forest earlier
    exact Or.inl ⟨z,zLtBirth.trans (birthLeA.trans_lt ah),W.source q,desc⟩
  · exact Or.inr (Or.inl ⟨q,birth,qDir,birthLeA,cert,stage,stageBefore,obs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,bLtA,tag,t,tail,bEvent,bHead,bStrict⟩))
  · exact Or.inl ⟨d,dLtH,x,drop⟩


end DistributedAlgorithms.GHS.Protocol


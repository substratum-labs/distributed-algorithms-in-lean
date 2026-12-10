import DistributedAlgorithms.IOA.AsyncGHSSettledDebitWindow

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem wake_keeps_probe_slot (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).testing = s.testing := by
  unfold wake
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem relay_keeps_probe_slot (s : State Port) :
    (relayReport s).testing = s.testing := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

private theorem follow_keeps_probe_slot (s : State Port) :
    (followBest s).testing = s.testing := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

/-- A service without an Initiate can change a live probe slot only
by an explicit reply or by a ready matching-core Test on that slot. -/
private theorem dispatch_changed_live_slot
    (ports : List Port) (w : Port → Nat) {s : State Port} {p slot : Port} {msg : Packet}
    (old : s.testing = some slot)
    (notInstall : ∀ l f mode, msg ≠ .initiate l f mode)
    (changed : (dispatch ports w s p msg).testing ≠ some slot) :
    testReply msg = true ∨
      ∃ l f, msg = .test l f ∧ p = slot ∧
        l ≤ (wake ports w s).level ∧ f = (wake ports w s).core := by
  cases msg with
  | initiate l f mode => exact (notInstall l f mode rfl).elim
  | accept | reject => exact Or.inl rfl
  | connect tag =>
    exfalso
    apply changed
    simp only [dispatch,receiveConnect]
    split
    · split
      · exact (wake_keeps_probe_slot ports w s).trans old
      · split <;> exact (wake_keeps_probe_slot ports w s).trans old
    · split <;> exact (wake_keeps_probe_slot ports w s).trans old
  | test l f =>
    simp only [dispatch,receiveTest] at changed
    split at changed
    · exact (changed ((wake_keeps_probe_slot ports w s).trans old)).elim
    · rename_i ready
      split at changed
      · exact (changed ((wake_keeps_probe_slot ports w s).trans old)).elim
      · rename_i matching
        split at changed
        · rename_i live
          have same := Option.some.inj (live.symm.trans ((wake_keeps_probe_slot ports w s).trans old))
          exact Or.inr ⟨l,f,rfl,same,Nat.le_of_not_gt ready,not_not.mp matching⟩
        · apply False.elim
          apply changed
          unfold emit rejectBasic
          split <;> exact (wake_keeps_probe_slot ports w s).trans old
  | report v =>
    exfalso
    apply changed
    simp only [dispatch,receiveReport]
    split
    · rw [relay_keeps_probe_slot]
      unfold updateBest
      split <;> exact old
    · split
      · exact old
      · split
        · exact (follow_keeps_probe_slot s).trans old
        · split <;> exact old
  | changeRoot => exact (changed ((follow_keeps_probe_slot s).trans old)).elim

/-- Locate the first service to change a named probe slot between
two actual state observations. -/
private theorem first_service_changes_inherited_slot
    (run : r.IsExecution (network G)) {i : Node} {a b : Nat} {p : Port}
    (ordered : a ≤ b) (old : (r.stateAt a (.inl i)).testing = some p)
    (changed : (r.stateAt b (.inl i)).testing ≠ some p) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ t, r.events.get? k = some (.internal i (),t) ∧
      (r.stateAt k (.inl i)).testing = some p ∧ (t (.inl i)).testing ≠ some p ∧
      ∀ h, a ≤ h → h ≤ k → (r.stateAt h (.inl i)).testing = some p := by
  classical
  let differs (h : Nat) := a ≤ h ∧ h ≤ b ∧ (r.stateAt h (.inl i)).testing ≠ some p
  have someChange : ∃ h, differs h := ⟨b,ordered,le_rfl,changed⟩
  let first := Nat.find someChange
  obtain ⟨start,finish,absent⟩ : differs first := Nat.find_spec someChange
  have later : a < first := lt_of_le_of_ne start (fun same => absent (same ▸ old))
  let k := first - 1
  have next : k+1 = first := by
    dsimp [k]
    omega
  have left : a ≤ k := by omega
  have right : k < first := by omega
  have kept (z : Nat) (az : a ≤ z) (zk : z ≤ k) :
      (r.stateAt z (.inl i)).testing = some p := by
    by_contra missing
    exact Nat.find_min someChange (zk.trans_lt right) ⟨az,(zk.trans right.le).trans finish,missing⟩
  cases event : r.events.get? k with
  | none =>
    have same := kept k left le_rfl
    exact (absent (next ▸ (by simpa only [Path.stateAt,event] using same :
      (r.stateAt (k+1) (.inl i)).testing = some p))).elim
  | some value =>
    obtain ⟨act,t⟩ := value
    have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
    have new : (t (.inl i)).testing ≠ some p := fun same => absent (next ▸ (post.symm ▸ same))
    have service : act = .internal i () := by
      by_contra unrelated
      exact new ((network_testing_unchanged (run.2 k act t event) unrelated).trans
        (kept k left le_rfl))
    exact ⟨k,left,right.trans_le finish,t,service ▸ event,kept k left le_rfl,new,kept⟩

/-- If a settled installation inherits a probe, its first change
before the eventual Report comes from a physically received reply
or a ready matching-core Test on the very same port. -/
theorem DebitRequestEpoch.inherited_probe_discharge
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled) {p : Port}
    (inherited : (r.stateAt epoch.installation (.inl (G.target debit.port))).testing = some p)
    (counts : ∀ k, epoch.installation < k → k < debit.sentAt →
      ProbeMessageInvariant G (r.stateAt k)) :
    ∃ k, epoch.installation < k ∧ k < debit.sentAt ∧ ∃ t msg tail,
      r.events.get? k = some (.internal (G.target debit.port) (),t) ∧
      (r.stateAt k (.inl (G.target debit.port))).inbox = (p,msg) :: tail ∧
      (t (.inl (G.target debit.port))).testing ≠ some p ∧
      (∀ h, epoch.installation ≤ h → h ≤ k →
        (r.stateAt h (.inl (G.target debit.port))).testing = some p) ∧
      (∃ a d u v, a < d ∧ d < k ∧
        r.events.get? a = some (.send (G.reverse p) msg,u) ∧
        r.events.get? d = some (.receive (G.reverse p) msg,v) ∧
        WireOccurrenceMatch r (G.reverse p) a d) ∧
      (testReply msg = true ∨ ∃ l f, msg = .test l f ∧
        let woken := wake (G.incident (G.target debit.port)) G.weight
          {r.stateAt k (.inl (G.target debit.port)) with inbox := tail}
        l ≤ woken.level ∧ f = woken.core) := by
  let peer := G.target debit.port
  have erased := inbox_occurrences_erase G run peer epoch.installation
  rw [epoch.installationHead,List.map_cons,settled] at erased
  have post : r.stateAt (epoch.installation+1) = epoch.installedState := by
    simp only [Path.stateAt,epoch.installationEvent]
  have kept : (r.stateAt (epoch.installation+1) (.inl peer)).testing = some p := by
    rw [post,service_head_effect run.2 epoch.installationEvent erased.symm]
    exact inherited
  have empty : (r.stateAt debit.sentAt (.inl peer)).testing = none := by
    have ready := sent_report_has_ready_minimum run debit.sendEvent
    dsimp only at ready
    rw [G.source_reverse] at ready
    exact ready.2.2.1
  obtain ⟨k,after,before,t,event,live,changed,preserved⟩ :=
    first_service_changes_inherited_slot run (i := peer) epoch.beforeReport kept
      (by rw [empty]; simp)
  have part : Participates (process G peer) (r.stateAt k (.inl peer))
      (.internal peer ()) (t (.inl peer)) := (run.2 k _ t event).2 (.inl peer)
  have move : localStep G peer (r.stateAt k (.inl peer)) (.internal peer ()) (t (.inl peer)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,peer] using part
  cases shape : (r.stateAt k (.inl peer)).inbox with
  | nil => exact (move.2.2.2.1 shape).elim
  | cons entry tail =>
    obtain ⟨q,msg⟩ := entry
    have handled := service_head_effect run.2 event shape
    have result := dispatch_changed_live_slot (G.incident peer) G.weight
      (s := {r.stateAt k (.inl peer) with inbox := tail}) live
      (fun l f mode same => epoch.stable k after before t q l f mode tail event (same ▸ shape))
      (handled ▸ changed)
    have onPort : q = p := by
      rcases result with reply | ⟨_,_,_,same,_,_⟩
      · have matchedSlot := (buffered_test_reply_matches G run k
          (shape ▸ List.mem_cons_self ..) reply (counts k after before)).2
        exact Option.some.inj (matchedSlot.symm.trans live)
      · exact same
    subst q
    obtain ⟨d,prior,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery G run shape
    obtain ⟨a,earlier,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
    refine ⟨k,after,before,t,msg,tail,event,shape,changed,?_,
      ⟨a,d,u,v,earlier,prior,sent,received,ordinal⟩,?_⟩
    · intro h left right
      rcases left.eq_or_lt with rfl | more
      · exact inherited
      · exact preserved h more right
    · exact result.imp id (fun ⟨l,f,same,_,rank,core⟩ => ⟨l,f,same,rank,core⟩)


end DistributedAlgorithms.GHS.Protocol


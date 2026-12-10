import DistributedAlgorithms.IOA.AsyncGHSLateSuccessorConnect
import DistributedAlgorithms.IOA.AsyncGHSFirstRejection

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem deferred_connect_leaves_basic
    (run : r.IsExecution (network G)) {h i e level x tail}
    (event : r.events.get? h = some (.internal i (),x))
    (head : (r.stateAt h (.inl i)).inbox = (e,.connect level) :: tail)
    (notCompleted : ¬ CompletedConnect (G.incident i) G.weight
      {r.stateAt h (.inl i) with inbox := tail} e level) :
    (r.stateAt (h+1) (.inl i)).status e = .basic := by
  let input := {r.stateAt h (.inl i) with inbox := tail}
  let woken := wake (G.incident i) G.weight input
  have above : ¬ level < woken.level := fun lower => notCompleted (Or.inl lower)
  have basic : woken.status e = .basic := by
    by_contra marked
    exact notCompleted (Or.inr marked)
  have next : r.stateAt (h+1) = x := by simp only [Path.stateAt,event]
  rw [next,service_head_effect run.2 event head]
  change (receiveConnect (G.incident i) G.weight input e level).status e = .basic
  unfold receiveConnect
  rw [ite_eq_right above,ite_eq_left basic]
  exact basic

omit [DecidableEq Node] [DecidableEq Port] in
private theorem no_installation_after_local_cutoff
    {i j b} (epoch : NoInstallation r i (j+1) b)
    (cutoff : ∀ n, b ≤ n → NoInstallation r i b n) {k q}
    (later : j < k) (installed : InstallsOn r i k q) : False := by
  obtain ⟨t,l,f,mode,tail,event,head⟩ := installed
  by_cases earlier : k < b
  · exact epoch k later earlier t q l f mode tail event head
  · have after := Nat.le_of_not_gt earlier
    exact cutoff (k+1) (after.trans (Nat.le_succ k)) k after (Nat.lt_succ_self k)
      t q l f mode tail event head

/-- Exact evidence of the transition that lets the recipient complete
a previously deferred Connect. -/
def DeferredConnectWitness.PortOpeningEvidence {b p}
    (reply : DeferredConnectWitness G r b p) : Prop :=
    (∃ j, reply.initialService < j ∧ j < reply.completion ∧ ∃ t msg tail,
      r.events.get? j = some (.internal (G.target p) (),t) ∧
      (r.stateAt j (.inl (G.target p))).status (G.reverse p) = .basic ∧
      (r.stateAt (j+1) (.inl (G.target p))).status (G.reverse p) = .rejected ∧
      (r.stateAt j (.inl (G.target p))).inbox = (G.reverse p,msg) :: tail ∧
      RejectionCause (G.incident (G.target p)) G.weight
        {r.stateAt j (.inl (G.target p)) with inbox := tail} msg ∧
      ∃ wire, (wire = p ∨ wire = G.reverse p) ∧ ∃ k < j, ∃ l f u,
        r.events.get? k = some (.send wire (.test l f),u) ∧
        (wire = p → k < reply.connectSend)) ∨
    (∃ j, reply.initialService < j ∧ j < reply.parent.installation ∧ ∃ k level t,
      j < k ∧ k < reply.parent.installation ∧
      r.events.get? k = some (.send (G.reverse p) (.connect level),t) ∧
      HasBranch (r.stateAt (j+1)) (G.target p) (G.reverse p))

/-- The deferred service consumed the head of the earlier physical
request, which has unique Connect provenance on the wire. -/
theorem DeferredConnectWitness.request_sent_before_deferral
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p) :
    reply.connectSend < reply.initialService := by
  obtain ⟨d,before,labels,t,head,received⟩ := inbox_head_occurrence_has_delivery G run reply.initialHead
  rw [G.reverse_reverse p] at received
  obtain ⟨a,earlier,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  have same := connect_send_index_unique run reply.sent sent
  exact same.symm ▸ (earlier.trans before)

/-- On a bilateral Branch edge the late successor requires an earlier
return Connect. A later Branch mark cannot arise after the receiver's
last installation by sending a Connect, whose fair reply installs
again, or by absorbing the shared Connect that has its own unique
successor completion. -/
theorem DeferredConnectWitness.requires_earlier_return_connect
    [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks G)) {b p} (reply : DeferredConnectWitness G r b p)
    (localBranch : HasBranch (r.stateAt b) (G.target p) (G.reverse p))
    (remoteBranch : HasBranch (r.stateAt b) (G.source p) p)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (localActive : ∀ h, (r.stateAt h (.inl (G.target p))).phase ≠ .halted)
    (remoteActive : ∀ h, (r.stateAt h (.inl (G.source p))).phase ≠ .halted)
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    ∃ j, reply.initialService < j ∧ j < reply.parent.installation ∧ ∃ k level t,
      j < k ∧ k < reply.parent.installation ∧
      r.events.get? k = some (.send (G.reverse p) (.connect level),t) ∧
      HasBranch (r.stateAt (j+1)) (G.target p) (G.reverse p) := by
  classical
  let i := G.target p
  let e := G.reverse p
  have afterDefer : (r.stateAt (reply.initialService+1) (.inl i)).status e = .basic :=
    deferred_connect_leaves_basic fair.1 reply.initiallyServiced reply.initialHead reply.deferred
  let present (n : Nat) := HasBranch (r.stateAt n) i e
  have existsMark : ∃ n, present n := ⟨b,localBranch⟩
  have mark := Nat.find_spec existsMark
  have afterInitial : reply.initialService+1 < Nat.find existsMark := by
    by_contra! early
    have kept := branch_persists fair.1.2 early mark
    change (r.stateAt (reply.initialService+1) (.inl i)).status e = .branch at kept
    rw [afterDefer] at kept
    cases kept
  obtain ⟨j,next⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find existsMark ≠ 0)
  have beforeBranch : ¬ present j := fun flag => Nat.find_min existsMark (by omega) flag
  have afterBranch : present (j+1) := by rw [next] at mark; exact mark
  cases event : r.events.get? j with
  | none => exact (beforeBranch (by simpa only [present,Path.stateAt,event] using afterBranch)).elim
  | some hit =>
    obtain ⟨a,t⟩ := hit
    have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
    rcases new_branch_stages_connect_or_absorbs fair.1 event beforeBranch (post ▸ afterBranch) with
      ⟨level,pending⟩ | ⟨k,tail,l,f,mode,rfl,head,lower,_⟩
    · obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair (i := i) (first := j+1)
        (fun h _ => live h _)
      obtain ⟨s,later,u,sent,_,_,_,_,_⟩ := flush.member_sent_and_received (post.symm ▸ pending)
      have out : (r.stateAt b (.inl (G.target e))).status (G.reverse e) ≠ .basic := by
        dsimp only [e]
        rw [G.target_reverse p,G.reverse_reverse p]
        exact fun basis => Status.noConfusion (remoteBranch.symm.trans basis)
      have beforeInstallation : s < reply.parent.installation := by
        by_contra! after
        obtain ⟨d,dLater,v,delivery,ord,k,kLater,t,tail,serve,head,
          emitted,outLater,l,f,mode,z,response,origin,back,backLater,w,hit,rank,
          n,nLater,y,rest,installed,installedHead,_⟩ :=
          fair_sent_connect_installs_reply fair sent out (fun h _ => live h _)
            (fun h _ => by dsimp only [e]; rw [G.target_reverse p]; exact remoteActive h)
            (fun h _ => live h _)
            (fun h _ => by dsimp only [e]; rw [G.source_reverse p]; exact localActive h)
        have finish : reply.parent.installation < n :=
          after.trans_lt (dLater.trans (kLater.trans (outLater.trans (backLater.trans nLater))))
        have actual : InstallsOn r (G.source (G.reverse p)) n e := by
          dsimp only [e] at installed installedHead ⊢
          exact ⟨y,l,f,mode,rest,installed,installedHead⟩
        exact no_installation_after_local_cutoff reply.parent.epoch (noInstall _) finish actual
      exact ⟨j,by omega,(Nat.lt_of_succ_le later).trans beforeInstallation,
        s,level,u,Nat.lt_of_succ_le later,beforeInstallation,sent,afterBranch⟩
    · have equal := completed_connect_index_unique fair.1 event head (Or.inl lower)
        reply.completed reply.completedHead reply.done
      subst j
      rw [reply.completedHead] at head
      obtain ⟨sameLevel,sameTail⟩ := List.cons.inj head
      have same : reply.level = k := Packet.connect.inj (Prod.mk.inj sameLevel).2
      subst tail
      rw [← same] at lower
      exact (Nat.not_lt_of_ge reply.ready lower).elim

/-- A deferred Connect later answered by a stable successor becomes
eligible through a real rejection, or an opposite physical Connect
sent before the responder's final parent installation. -/
theorem DeferredConnectWitness.rejection_or_earlier_return_connect
    [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks G)) {b p} (reply : DeferredConnectWitness G r b p)
    (remoteBranch : HasBranch (r.stateAt b) (G.source p) p)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (localActive : ∀ h, (r.stateAt h (.inl (G.target p))).phase ≠ .halted)
    (remoteActive : ∀ h, (r.stateAt h (.inl (G.source p))).phase ≠ .halted)
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    reply.PortOpeningEvidence := by
  classical
  let i := G.target p
  let e := G.reverse p
  have afterDefer : (r.stateAt (reply.initialService+1) (.inl i)).status e = .basic :=
    deferred_connect_leaves_basic fair.1 reply.initiallyServiced reply.initialHead reply.deferred
  have observ : (r.stateAt reply.completion (.inl i)).phase ≠ .asleep := by
    obtain ⟨t,l,f,mode,tail,event,head⟩ := reply.parent.actual
    rw [G.source_reverse p] at event head
    have next : r.stateAt (reply.parent.installation+1) = t := by simp only [Path.stateAt,event]
    have named : (r.stateAt (reply.parent.installation+1) (.inl i)).core ≠ none := by
      rw [next,service_head_effect fair.1.2 event head,dispatch_initiate_stores_core]
      simp
    exact fun asleep => core_present_persists fair.1 reply.installedBeforeCompletion named
      (sleeping_core_invariant.stateAt fair.1 reply.completion i asleep)
  have nonbasic : (r.stateAt reply.completion (.inl i)).status e ≠ .basic := by
    rcases reply.done with low | marked
    · exact (Nat.not_lt_of_ge reply.ready low).elim
    · simpa [wake,observ,i,e] using marked
  by_cases branch : HasBranch (r.stateAt reply.completion) i e
  · right
    have earlier := reply.completeBeforeReply.trans
      (reply.child.sendBeforeInstallation.trans reply.child.installedBeforeObservation)
    exact reply.requires_earlier_return_connect fair (branch_persists fair.1.2 earlier.le branch)
      remoteBranch live localActive remoteActive noInstall
  · left
    have rejected : (r.stateAt reply.completion (.inl i)).status e = .rejected := by
      cases mark : (r.stateAt reply.completion (.inl i)).status e with
      | basic => exact (nonbasic mark).elim
      | branch => exact (branch mark).elim
      | rejected => rfl
    let present (n : Nat) := (r.stateAt n (.inl i)).status e = .rejected
    have existsMark : ∃ n, present n := ⟨reply.completion,rejected⟩
    have mark := Nat.find_spec existsMark
    have beforeCompletion := Nat.find_min' existsMark rejected
    have afterInitial : reply.initialService+1 < Nat.find existsMark := by
      by_contra! early
      have kept := nonbasic_persists fair.1.2 early (i := i) (p := e)
        (fun basic => Status.noConfusion (mark.symm.trans basic))
      exact kept afterDefer
    obtain ⟨j,next⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find existsMark ≠ 0)
    have prior : j < reply.completion := by omega
    have old : ¬ present j := fun flag => Nat.find_min existsMark (by omega) flag
    have after : present (j+1) := by rw [next] at mark; exact mark
    have basic : (r.stateAt j (.inl i)).status e = .basic := by
      cases status : (r.stateAt j (.inl i)).status e with
      | basic => rfl
      | rejected => exact (old status).elim
      | branch =>
        have kept := branch_persists fair.1.2 (Nat.le_succ j) status
        exact Status.noConfusion (after.symm.trans kept)
    cases event : r.events.get? j with
    | none => exact (old (by simpa only [present,Path.stateAt,event] using after)).elim
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
      obtain ⟨msg,tail,rfl,head,cause⟩ := actual_new_rejected fair.1 event old (post ▸ after)
      obtain ⟨wire,onEdge,k,before,l,f,u,test⟩ :=
        rejection_cause_has_earlier_test fair.1 head cause
      change wire = G.reverse p ∨ wire = G.reverse (G.reverse p) at onEdge
      rw [G.reverse_reverse p] at onEdge
      have testBefore (owner : wire = p) : k < reply.connectSend := by
        subst wire
        by_contra! later
        have marked := branch_persists fair.1.2 later (sent_connect_has_branch fair.1 reply.sent)
        exact Status.noConfusion (marked.symm.trans (sent_test_uses_basic fair.1 test))
      exact ⟨j,by omega,prior,t,msg,tail,event,basic,after,head,cause,
        wire,onEdge.symm,k,before,l,f,u,test,testBefore⟩

/-- The deferred-Connect case of physical reciprocal routing
requires a concrete rejection or an earlier return Connect. -/
theorem reciprocal_changeRoot_requires_old_test_crossing_or_opened_port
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
          ((∃ first : ParentInstallation W.toLinks r b p,
            ∃ second : ParentInstallation W.toLinks r b (W.reverse p),
              first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
            (∃ q, (q = p ∨ q = W.reverse p) ∧
              ∃ witness : DeferredConnectWitness W.toLinks r b q, witness.PortOpeningEvidence)))) := by
  obtain ⟨b,selected,cutoff,old | ⟨left,right,different⟩⟩ :=
    reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores_with_cutoff
      W fair live onePort forest forward backward
  · exact ⟨b,selected,Or.inl old⟩
  refine ⟨b,selected,Or.inr ⟨left,right,different,?_⟩⟩
  rcases distinct_reciprocal_parent_cores_require_crossing_or_deferred_connect fair.1 left right different with
    crossed | ⟨q,orientation,⟨witness⟩⟩
  · exact Or.inl crossed
  have leftActive := unbounded_changeRoot_sender_never_halted fair live forward
  have rightActive := unbounded_changeRoot_sender_never_halted fair live backward
  rcases orientation with same | opposite
  · subst q
    have targetActive : ∀ h, (r.stateAt h (.inl (W.target p))).phase ≠ .halted := by
      rw [W.source_reverse p] at rightActive
      exact rightActive
    exact Or.inr ⟨p,Or.inl rfl,witness,
      witness.rejection_or_earlier_return_connect fair selected.2.1 live targetActive leftActive cutoff⟩
  · subst q
    have targetActive : ∀ h, (r.stateAt h (.inl (W.target (W.reverse p)))).phase ≠ .halted := by
      rw [W.target_reverse p]
      exact leftActive
    exact Or.inr ⟨W.reverse p,Or.inr rfl,witness,
      witness.rejection_or_earlier_return_connect fair selected.2.2.2 live targetActive rightActive cutoff⟩

/-- The deferred-Connect case of stable reciprocal routing requires
an actual return Connect before the receiver's last installation. -/
theorem reciprocal_changeRoot_requires_old_test_crossing_or_return_connect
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
          ((∃ first : ParentInstallation W.toLinks r b p,
            ∃ second : ParentInstallation W.toLinks r b (W.reverse p),
              first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
            (∃ q, (q = p ∨ q = W.reverse p) ∧
              ∃ witness : DeferredConnectWitness W.toLinks r b q,
                ∃ j, witness.initialService < j ∧ j < witness.parent.installation ∧ ∃ k level t,
                  j < k ∧ k < witness.parent.installation ∧
                  r.events.get? k = some (.send (W.reverse q) (.connect level),t) ∧
                  HasBranch (r.stateAt (j+1)) (W.target q) (W.reverse q))))) := by
  obtain ⟨b,selected,cutoff,old | ⟨left,right,different⟩⟩ :=
    reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores_with_cutoff
      W fair live onePort forest forward backward
  · exact ⟨b,selected,Or.inl old⟩
  refine ⟨b,selected,Or.inr ⟨left,right,different,?_⟩⟩
  rcases distinct_reciprocal_parent_cores_require_crossing_or_deferred_connect fair.1 left right different with
    crossed | ⟨q,orientation,⟨witness⟩⟩
  · exact Or.inl crossed
  have leftActive := unbounded_changeRoot_sender_never_halted fair live forward
  have rightActive := unbounded_changeRoot_sender_never_halted fair live backward
  rcases orientation with same | opposite
  · subst q
    have targetActive : ∀ h, (r.stateAt h (.inl (W.target p))).phase ≠ .halted := by
      rw [W.source_reverse p] at rightActive
      exact rightActive
    exact Or.inr ⟨p,Or.inl rfl,witness,
      witness.requires_earlier_return_connect fair
        (by simpa only [W.source_reverse] using selected.2.2.2) selected.2.1
        live targetActive leftActive cutoff⟩
  · subst q
    have targetActive : ∀ h, (r.stateAt h (.inl (W.target (W.reverse p)))).phase ≠ .halted := by
      rw [W.target_reverse p]
      exact leftActive
    exact Or.inr ⟨W.reverse p,Or.inr rfl,witness,
      witness.requires_earlier_return_connect fair
        (by rw [W.target_reverse p,W.reverse_reverse p]; exact selected.2.1)
        selected.2.2.2 live targetActive rightActive cutoff⟩

private theorem awake_persists
    (run : r.IsExecution (network G)) {i m n}
    (before : m ≤ n) (awake : (r.stateAt m (.inl i)).phase ≠ .asleep) :
    (r.stateAt n (.inl i)).phase ≠ .asleep := by
  induction before with
  | refl => exact awake
  | @step k earlier ih =>
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 k a t event).2 (.inl i)
      have next : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      rw [next]
      unfold Participates at part
      split at part
      · exact part.symm ▸ ih
      · exact fun asleep => ih (local_sleep_persists_backwards part
          (sleeping_core_invariant.stateAt run k i) asleep)

private theorem DeferredConnectWitness.awake_after_deferral
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p) :
    (r.stateAt (reply.initialService+1) (.inl (G.target p))).phase ≠ .asleep := by
  let s := {r.stateAt reply.initialService (.inl (G.target p)) with inbox := reply.initialTail}
  let woken := wake (G.incident (G.target p)) G.weight s
  have ready : ¬ reply.level < woken.level := fun lower => reply.deferred (Or.inl lower)
  have basic : woken.status (G.reverse p) = .basic := by
    by_contra marked
    exact reply.deferred (Or.inr marked)
  have next : r.stateAt (reply.initialService+1) = reply.initialState :=
    by simp only [Path.stateAt,reply.initiallyServiced]
  rw [next,service_head_effect run.2 reply.initiallyServiced reply.initialHead]
  change (receiveConnect (G.incident (G.target p)) G.weight s (G.reverse p) reply.level).phase ≠ .asleep
  unfold receiveConnect
  rw [ite_eq_right ready,ite_eq_left basic]
  change woken.phase ≠ .asleep
  dsimp [woken]
  unfold wake
  split
  · split <;> simp [emit,select]
  · assumption

/-- The required return Connect is generated by following a saved hop
after the earlier deferred service. It cannot be an implicit or
external wake. If the hop is still Basic at selection, it has a
specific direct Accept witness. -/
theorem DeferredConnectWitness.return_connect_uses_saved_candidate
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {k level t} (after : reply.initialService < k)
    (sent : r.events.get? k = some (.send (G.reverse p) (.connect level),t)) :
    ∃ j, reply.initialService < j ∧ j < k ∧ ∃ u port packet tail,
      r.events.get? j = some (.internal (G.target p) (),u) ∧
      (r.stateAt j (.inl (G.target p))).inbox = (port,packet) :: tail ∧
      FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level ∧
      ((r.stateAt j (.inl (G.target p))).status (G.reverse p) = .basic →
        ∃ a < j, Nonempty (AcceptExchange G r a (G.target p) (G.reverse p))) := by
  obtain ⟨j,before,act,u,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  rw [G.source_reverse p] at absent window
  have later : reply.initialService < j := by
    by_contra! early
    have marked := (window (reply.initialService+1) (early.trans_lt (Nat.lt_succ_self _)) after).2.1
    have basic := deferred_connect_leaves_basic run reply.initiallyServiced reply.initialHead reply.deferred
    exact Status.noConfusion (marked.symm.trans basic)
  have awake : (r.stateAt j (.inl (G.target p))).phase ≠ .asleep :=
    awake_persists run later (reply.awake_after_deferral run)
  have next : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := next ▸ (window (j+1) (Nat.lt_succ_self _) before).1
  obtain abrupt | ⟨port,packet,tail,rfl,head,cause⟩ := actual_connect_generation run event absent staged
  · exact (awake abrupt.2.1).elim
  have follows : FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level := by
    cases cause with
    | wakingConnect wake | wakingTest wake => exact (awake wake.1).elim
    | changeRoot followed | parentReport followed _ _ _ => exact followed
  refine ⟨j,later,before,u,port,packet,tail,event,head,follows,?_⟩
  intro basic
  obtain ⟨a,prior,z,rest,service,origin⟩ := best_hop_has_accept_or_report run follows.1
  rcases origin with ⟨head,weight⟩ | ⟨val,head,nonparent,weight⟩
  · exact ⟨a,prior,buffered_accept_has_exchange run a (head ▸ List.mem_cons_self ..)⟩
  · have marked := inbox_report_uses_nonbasic_port run (head ▸ List.mem_cons_self ..)
    exact (nonbasic_persists run.2 prior.le marked basic).elim

/-- A late-successor witness on a bilateral Branch edge requires
a return Connect following a candidate selected on a Rejected port
or via a real earlier Accept on a Basic port. In the latter case
the corresponding Test predates the receiver's last installation. -/
theorem DeferredConnectWitness.return_connect_requires_prior_accept_or_rejected_port
    [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks G)) {b p} (reply : DeferredConnectWitness G r b p)
    (localBranch : HasBranch (r.stateAt b) (G.target p) (G.reverse p))
    (remoteBranch : HasBranch (r.stateAt b) (G.source p) p)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (localActive : ∀ h, (r.stateAt h (.inl (G.target p))).phase ≠ .halted)
    (remoteActive : ∀ h, (r.stateAt h (.inl (G.source p))).phase ≠ .halted)
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    ∃ j k level t, reply.initialService < j ∧ j < k ∧ k < reply.parent.installation ∧
      r.events.get? k = some (.send (G.reverse p) (.connect level),t) ∧
      FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level ∧
      ((r.stateAt j (.inl (G.target p))).status (G.reverse p) = .rejected ∨
        (r.stateAt j (.inl (G.target p))).status (G.reverse p) = .basic ∧
          ∃ a < j, ∃ x : AcceptExchange G r a (G.target p) (G.reverse p),
            x.testSend < reply.parent.installation) := by
  obtain ⟨first,early,before,k,level,t,sentAfter,finish,sent,marked⟩ :=
    reply.requires_earlier_return_connect fair localBranch remoteBranch live localActive remoteActive noInstall
  obtain ⟨j,later,bound,u,port,packet,tail,event,head,follow,origin⟩ :=
    reply.return_connect_uses_saved_candidate fair.1 (early.trans sentAfter) sent
  refine ⟨j,k,level,t,later,bound,finish,sent,follow,?_⟩
  cases status : (r.stateAt j (.inl (G.target p))).status (G.reverse p) with
  | rejected => exact Or.inl rfl
  | branch => exact (follow.2.1 status).elim
  | basic =>
    obtain ⟨a,earlier,⟨x⟩⟩ := origin status
    have testBefore := x.timeTest.trans (x.timeReply.trans (x.timeSend.trans
      (x.timeDelivery.trans (x.timeBuffered.trans (earlier.trans (bound.trans finish))))))
    exact Or.inr ⟨rfl,a,earlier,x,testBefore⟩

/-- The exact reply to the physical return Connect cannot be sent
later than the ordinary Initiate that sets the final parent. A later
same-wire reply would cause another installation by FIFO and fairness. -/
theorem DeferredConnectWitness.return_connect_precedes_parent_send
    [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks G)) {b p} (reply : DeferredConnectWitness G r b p)
    (remoteBranch : HasBranch (r.stateAt b) (G.source p) p)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (localActive : ∀ h, (r.stateAt h (.inl (G.target p))).phase ≠ .halted)
    (remoteActive : ∀ h, (r.stateAt h (.inl (G.source p))).phase ≠ .halted)
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n)
    {k level t} (sent : r.events.get? k = some (.send (G.reverse p) (.connect level),t)) :
    ∃ h, k < h ∧ h ≤ reply.parent.sentAt ∧ ∃ l f mode u,
      r.events.get? h = some (.send p (.initiate l f mode),u) := by
  have ready : (r.stateAt b (.inl (G.target (G.reverse p)))).status
      (G.reverse (G.reverse p)) ≠ .basic := by
    rw [G.target_reverse,G.reverse_reverse]
    exact fun basic => Status.noConfusion (remoteBranch.symm.trans basic)
  obtain ⟨d,dLater,v,delivery,ord,j,jLater,u,tail,serve,head,
    out,outLater,l,f,mode,z,response,origin,back,backLater,w,received,rank,
    n,nLater,y,rest,installed,installedHead,_⟩ :=
    fair_sent_connect_installs_reply fair sent ready (fun h _ => live h _)
      (fun h _ => by rw [G.target_reverse]; exact remoteActive h)
      (fun h _ => live h _) (fun h _ => by rw [G.source_reverse]; exact localActive h)
  rw [G.reverse_reverse] at response received rank
  have parentsent := reply.parent.sent
  have parentmatch := reply.parent.ordinal
  have parenthead := reply.parent.installedHead
  rw [G.reverse_reverse] at parentsent parentmatch
  rw [G.source_reverse] at parenthead
  have bound : out ≤ reply.parent.sentAt := by
    by_contra! later
    have order := wire_occurrence_receive_lt_of_send_lt later parentsent parentmatch
      (wire_match_of_link_ordinals fair.1 rank)
    obtain ⟨i,after,install⟩ := fair_later_initiate_delivery_forces_later_installation
      fair order parenthead received rfl (fun h _ => live h _)
      (fun h after => awake_persists fair.1
        (reply.deferredBeforeInstallation.trans (Nat.lt_of_succ_le (
          (le_max_right (back+1) (reply.parent.installation+1)).trans after)))
        (reply.awake_after_deferral fair.1))
      (fun h _ => localActive h)
    exact no_installation_after_local_cutoff reply.parent.epoch (noInstall _) after
      (by rw [G.source_reverse]; exact install)
  exact ⟨out,dLater.trans (jLater.trans outLater),bound,l,f,mode,z,response⟩

/-- Before it returns the Connect, the deferring endpoint cannot send
any Initiate on that port. Ordinary output would require an earlier
return Connect. Successor output would require the unique, later
completion of the original input. -/
theorem DeferredConnectWitness.no_initiate_before_return_connect
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {k a level l f mode t u}
    (returnSent : r.events.get? k = some (.send (G.reverse p) (.connect level),t))
    (before : a < k) (beforeInstall : k < reply.parent.installation)
    (sent : r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),u)) : False := by
  obtain ⟨j,prior,v,event,window,cause⟩ := sent_initiate_handler_cases run sent
  rw [G.source_reverse p] at event cause
  rcases cause with ⟨ordinary,_⟩ | ⟨remote,tail,head,done,kind⟩
  · exact Nat.lt_irrefl _ (before.trans (ordinary_initiate_requires_earlier_connect run sent
      (by rwa [G.source_reverse]) returnSent))
  · have same := completed_connect_index_unique run event head done
      reply.completed reply.completedHead reply.done
    exact (Nat.lt_irrefl _ (same ▸ (prior.trans (before.trans
      (beforeInstall.trans reply.installedBeforeCompletion)))))

/-- A physical Connect on an already Branch direction must have
been staged before that Branch prestate. A subsequent local handler
cannot run until its outbox has drained. -/
private theorem connect_before_branch_handler
    (run : r.IsExecution (network G)) {p j c level t u}
    (event : r.events.get? j = some (.internal (G.source p) (),u))
    (mark : HasBranch (r.stateAt j) (G.source p) p)
    (sent : r.events.get? c = some (.send p (.connect level),t)) : c < j := by
  by_contra! late
  obtain ⟨k,kBefore,act,v,stage,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have next : r.stateAt (k+1) = v := by simp only [Path.stateAt,stage]
  have queued := next ▸ (window (k+1) (Nat.lt_succ_self _) kBefore).1
  have unselected := connect_generation_requires_unselected run stage absent queued
  have older : k < j := by
    by_contra! newer
    exact unselected (branch_persists run.2 newer mark)
  have part : Participates (process G (G.source p)) (r.stateAt j (.inl (G.source p)))
      (.internal (G.source p) ()) (u (.inl (G.source p))) := (run.2 j _ u event).2 (.inl (G.source p))
  have step : localStep G (G.source p) (r.stateAt j (.inl (G.source p)))
      (.internal (G.source p) ()) (u (.inl (G.source p))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact List.not_mem_nil (step.2.2.2.2.1 ▸ (window j older late).1)

/-- Any Initiate sent across the shared edge before the return
Connect is a relay. The already Branch output direction puts the
relay's installing handler strictly after the original Connect send. -/
theorem DeferredConnectWitness.earlier_initiate_requires_peer_installation
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {k a level l f mode t u}
    (returnSent : r.events.get? k = some (.send (G.reverse p) (.connect level),t))
    (before : a < k) (sent : r.events.get? a = some (.send p (.initiate l f mode),u)) :
    ∃ j < a, reply.connectSend < j ∧ ∃ v q tail, q ≠ p ∧
      r.events.get? j = some (.internal (G.source p) (),v) ∧
      (r.stateAt j (.inl (G.source p))).inbox = (q,.initiate l f mode) :: tail := by
  obtain ⟨j,prior,v,q,packet,tail,event,head,cause⟩ := sent_initiate_has_origin run sent
  have rejectsConnect {remote} (connectHead :
      (r.stateAt j (.inl (G.source p))).inbox = (p,.connect remote) :: tail) : False := by
    obtain ⟨d,dEarlier,labels,w,front,received⟩ := inbox_head_occurrence_has_delivery G run connectHead
    obtain ⟨s,sEarlier,z,initial,_⟩ := receive_has_wire_occurrence run received
    have same := connect_send_index_unique run initial returnSent
    exact Nat.lt_irrefl _ (same ▸ (sEarlier.trans (dEarlier.trans (prior.trans before))))
  cases cause with
  | forward _ marked different =>
    exact ⟨j,prior,connect_before_branch_handler run event marked reply.sent,v,q,tail,different.symm,event,head⟩
  | absorb => exact (rejectsConnect head).elim
  | announce => exact (rejectsConnect head).elim

/-- In the different-core late-successor case, either the original
sender has a concrete level decrease before transmitting the final
ordinary parent Initiate, or its level is constant on that full
physical send interval. -/
theorem DeferredConnectWitness.sender_level_constant_or_drops
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    (different : (r.stateAt b (.inl (G.source p))).core ≠
      (r.stateAt b (.inl (G.target p))).core) :
    (∀ j, reply.connectSend ≤ j → j ≤ reply.parent.sentAt →
      (r.stateAt j (.inl (G.source p))).level = reply.level) ∨
    (∃ j, reply.connectSend ≤ j ∧ j < reply.parent.sentAt ∧
      (r.stateAt (j+1) (.inl (G.source p))).level <
        (r.stateAt j (.inl (G.source p))).level) := by
  classical
  let senderLevel (j : Nat) := (r.stateAt j (.inl (G.source p))).level
  by_cases drop : ∃ j, reply.connectSend ≤ j ∧ j < reply.parent.sentAt ∧
      senderLevel (j+1) < senderLevel j
  · exact Or.inr drop
  have ordered {a d} (begin : reply.connectSend ≤ a) (ending : d ≤ reply.parent.sentAt)
      (before : a ≤ d) : senderLevel a ≤ senderLevel d := by
    induction before with
    | refl => exact le_rfl
    | @step n early ih =>
      exact (ih (Nat.le_of_succ_le ending)).trans
        (Nat.le_of_not_gt fun smaller => drop ⟨n,begin.trans early,ending,smaller⟩)
  have original : senderLevel reply.connectSend = reply.level :=
    (sent_connect_advertises_level run reply.sent).symm
  obtain ⟨successor,weight,mode⟩ := reply.child.observe_sender_after_its_final_installation
    run reply.parent (reply.installedBeforeCompletion.trans reply.completeBeforeReply).le different
  have parentSent := reply.parent.sent
  rw [G.reverse_reverse,G.source_reverse] at parentSent
  have tag := sent_initiate_advertises_current_tag_or_successor run parentSent
  dsimp only at tag
  have ordinary : senderLevel reply.parent.sentAt = (r.stateAt b (.inl (G.target p))).level := by
    rcases tag with ⟨core,same⟩ | ⟨greater,named,searching⟩
    · exact same
    · have peer := reply.parent.coreAtObservation
      rw [G.source_reverse] at peer
      exact (different (reply.child.coreAtObservation.trans
        ((congrArg some (weight.trans named.symm)).trans peer.symm))).elim
  have finalLevel : (r.stateAt b (.inl (G.target p))).level = reply.level := by
    rcases reply.levelOrDrop with same | changeAt
    · exact same
    · exact (drop changeAt).elim
  refine Or.inl fun j after before => ?_
  exact le_antisymm ((ordered after le_rfl before).trans_eq (ordinary.trans finalLevel))
    (original.symm.trans_le (ordered le_rfl before after))


/-- An actual Initiate path between the endpoints of a Branch edge
must use that edge if the observed Branch graph is acyclic. -/
private theorem initiation_path_uses_branch_edge
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e p}, W.source e = W.source p → W.target e = W.target p → e = p)
    {n b p} (earlier : n ≤ b) (marked : HasBranch (r.stateAt b) (W.source p) p)
    (acyclic : (BranchGraph W (r.stateAt b)).IsAcyclic)
    (path : InitiatedConnected W.toLinks r n (W.source p) (W.target p)) :
    ∃ e, (e = p ∨ e = W.reverse p) ∧ ∃ a < n, ∃ l f mode t,
      r.events.get? a = some (.send e (.initiate l f mode),t) := by
  classical
  by_contra! missing
  let H := BranchGraph W (r.stateAt b)
  let edge := s(W.source p, W.target p)
  let other := H.deleteEdges {edge}
  have without {x y : Node} (connected : InitiatedConnected W.toLinks r n x y) :
      other.Reachable x y := by
    induction connected with
    | rel x y hop =>
      have adj : H.Adj x y := branch_graph_mono W run.2 earlier
        (initiated_edge_in_branch_graph W run hop)
      have avoids : s(x,y) ∉ ({edge} : Set (Sym2 Node)) := by
        intro member
        obtain ⟨e,src,dst,a,prior,l,f,mode,t,sent⟩ := hop
        have ends := Sym2.eq_iff.mp (Set.mem_singleton_iff.mp member)
        rcases ends with ⟨forward,last⟩ | ⟨reverse,last⟩
        · have eq : e = p := onePort (src.trans forward) (dst.trans last)
          exact missing e (Or.inl eq) a prior l f mode t sent
        · have eq : e = W.reverse p := onePort
            (src.trans (reverse.trans (W.source_reverse p).symm))
            (dst.trans (last.trans (W.target_reverse p).symm))
          exact missing e (Or.inr eq) a prior l f mode t sent
      exact (SimpleGraph.deleteEdges_adj.mpr ⟨adj,avoids⟩ : other.Adj x y).reachable
    | refl j => exact SimpleGraph.Reachable.refl j
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  have edgePresent : H.Adj (W.source p) (W.target p) := Or.inl ⟨p,rfl,rfl,marked⟩
  have oneEdge : SimpleGraph.edge (W.source p) (W.target p) ≤ H :=
    (SimpleGraph.edge_le_iff (G := H)).2 (Or.inr edgePresent)
  have subgraph := acyclic.anti (sup_le (H.deleteEdges_le {edge}) oneEdge)
  rcases (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp subgraph).2 (without path) with same | adj
  · exact edgePresent.ne same
  · exact (SimpleGraph.deleteEdges_adj.mp adj).2 (Set.mem_singleton edge)

/-- If the return port was rejected before its physical Connect, a
historical core path must have used the shared edge from the original
sender side by an earlier relay from a different input port. -/
theorem DeferredConnectWitness.rejection_requires_earlier_peer_relay
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e p}, W.source e = W.source p → W.target e = W.target p → e = p)
    {b p} (reply : DeferredConnectWitness W.toLinks r b p)
    (marked : HasBranch (r.stateAt b) (W.source p) p)
    (acyclic : (BranchGraph W (r.stateAt b)).IsAcyclic)
    {n k t u level msg tail}
    (rejection : r.events.get? n = some (.internal (W.target p) (),u))
    (head : (r.stateAt n (.inl (W.target p))).inbox = (W.reverse p,msg) :: tail)
    (cause : RejectionCause (W.incident (W.target p)) W.weight
      {r.stateAt n (.inl (W.target p)) with inbox := tail} msg)
    (returnSent : r.events.get? k = some (.send (W.reverse p) (.connect level),t))
    (before : n < k) (beforeInstall : k < reply.parent.installation) :
    ∃ a < n, ∃ l f mode t, r.events.get? a = some (.send p (.initiate l f mode),t) ∧
      ∃ j < a, reply.connectSend < j ∧ ∃ v q rest, q ≠ p ∧ r.events.get? j = some (.internal (W.source p) (),v) ∧
        (r.stateAt j (.inl (W.source p))).inbox = (q,.initiate l f mode) :: rest := by
  have path := rejection_service_already_connects_endpoints W run distinct ⟨u,rejection⟩ head cause
  rw [W.source_reverse,W.target_reverse] at path
  have bound := before.trans (beforeInstall.trans reply.parent.installedBeforeObservation)
  obtain ⟨e,direction,a,earlier,l,f,mode,v,sent⟩ :=
    initiation_path_uses_branch_edge W run onePort bound.le marked acyclic path.symm
  rcases direction with rfl | rfl
  · exact ⟨a,earlier,l,f,mode,v,sent,
      reply.earlier_initiate_requires_peer_installation run returnSent (earlier.trans before) sent⟩
  · exact (reply.no_initiate_before_return_connect run returnSent
      (earlier.trans before) beforeInstall sent).elim

/-- A saved return hop selected before the last installation must
come from a direct Accept. A Report on Rejected requires an earlier
completion of the same input Connect that completes only later. -/
private theorem DeferredConnectWitness.saved_return_hop_has_direct_accept
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {j level} (beforeInstall : j < reply.parent.installation)
    (follow : FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level) :
    ∃ a < j, Nonempty (AcceptExchange G r a (G.target p) (G.reverse p)) := by
  obtain ⟨a,past,v,rest,service,origin⟩ := best_hop_has_accept_or_report run follow.1
  rcases origin with ⟨acceptHead,_⟩ | ⟨val,reportHead,_,_⟩
  · obtain ⟨x⟩ := buffered_accept_has_exchange run a (acceptHead ▸ List.mem_cons_self ..)
    exact ⟨a,past,⟨x⟩⟩
  · have mem : (G.reverse p,Packet.report val) ∈ (r.stateAt a (.inl (G.target p))).inbox :=
      reportHead ▸ List.mem_cons_self ..
    have notBasic := inbox_report_uses_nonbasic_port run mem
    have notBranch : ¬ HasBranch (r.stateAt a) (G.target p) (G.reverse p) :=
      fun marked => follow.2.1 (branch_persists run.2 past.le marked)
    have rejected : (r.stateAt a (.inl (G.target p))).status (G.reverse p) = .rejected := by
      cases status : (r.stateAt a (.inl (G.target p))).status (G.reverse p) with
      | basic => exact (notBasic status).elim
      | branch => exact (notBranch status).elim
      | rejected => rfl
    obtain ⟨n,earlier,z,remote,stale,serviced,atHead,guards⟩ :=
      inbox_rejected_report_has_earlier_rejected_announcement run mem rejected
    have done : CompletedConnect (G.incident (G.target p)) G.weight
        {r.stateAt n (.inl (G.target p)) with inbox := stale} (G.reverse p) remote :=
      Or.inr fun basic => Status.noConfusion (guards.2.symm.trans basic)
    have same := completed_connect_index_unique run serviced atHead done
      reply.completed reply.completedHead reply.done
    exact (Nat.lt_irrefl _ (same ▸ (earlier.trans (past.trans (beforeInstall.trans reply.installedBeforeCompletion))))).elim

/-- The return Connect's saved hop comes from a direct Accept even
on a Rejected staging port. A Report on Rejected would require an
already completed Connect on the same input, contrary to the exact
later successor completion of V's request. -/
theorem DeferredConnectWitness.return_connect_has_direct_accept
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {k level t} (sent : r.events.get? k = some (.send (G.reverse p) (.connect level),t))
    (after : reply.initialService < k) (beforeInstall : k < reply.parent.installation) :
    ∃ j a, reply.initialService < j ∧ a < j ∧ j < k ∧
      FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level ∧
      ∃ x : AcceptExchange G r a (G.target p) (G.reverse p), x.testSend < k := by
  obtain ⟨j,deferralBefore,stageBefore,u,port,packet,tail,stage,head,follow,_⟩ :=
    reply.return_connect_uses_saved_candidate run after sent
  obtain ⟨a,earlier,⟨x⟩⟩ :=
    reply.saved_return_hop_has_direct_accept run (stageBefore.trans beforeInstall) follow
  exact ⟨j,a,deferralBefore,earlier,stageBefore,follow,x,x.timeTest.trans (x.timeReply.trans
    (x.timeSend.trans (x.timeDelivery.trans (x.timeBuffered.trans (earlier.trans stageBefore)))))⟩

/-- Candidate ancestry in the late-successor case, at the physical
return and final parent send boundaries. -/
def DeferredConnectWitness.ReturnCandidateEvidence {b p}
    (reply : DeferredConnectWitness G r b p) : Prop :=
  ∃ j k level t, reply.initialService < j ∧ j < k ∧ k < reply.parent.sentAt ∧
    r.events.get? k = some (.send (G.reverse p) (.connect level),t) ∧
    FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level ∧
    (∃ a < j, ∃ x : AcceptExchange G r a (G.target p) (G.reverse p), x.testSend < k) ∧
    ((r.stateAt j (.inl (G.target p))).status (G.reverse p) = .basic ∨
      (∃ a < j, ∃ l f mode t, r.events.get? a = some (.send p (.initiate l f mode),t) ∧
        ∃ h < a, reply.connectSend < h ∧ ∃ v q tail, q ≠ p ∧
          r.events.get? h = some (.internal (G.source p) (),v) ∧
          (r.stateAt h (.inl (G.source p))).inbox = (q,.initiate l f mode) :: tail))

/-- A bilateral late successor requires a direct Accept. In an
acyclic Branch graph, Rejected staging additionally requires an
earlier installation relay at the original sender. -/
theorem DeferredConnectWitness.return_connect_requires_accept_with_peer_relay_if_rejected
    [Countable Node] [Countable Port]
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e p}, W.source e = W.source p → W.target e = W.target p → e = p)
    {b p} (reply : DeferredConnectWitness W.toLinks r b p)
    (localBranch : HasBranch (r.stateAt b) (W.target p) (W.reverse p))
    (remoteBranch : HasBranch (r.stateAt b) (W.source p) p)
    (acyclic : (BranchGraph W (r.stateAt b)).IsAcyclic)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (localActive : ∀ h, (r.stateAt h (.inl (W.target p))).phase ≠ .halted)
    (remoteActive : ∀ h, (r.stateAt h (.inl (W.source p))).phase ≠ .halted)
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    reply.ReturnCandidateEvidence := by
  obtain ⟨j,k,level,t,later,stagedBefore,sentBefore,sent,follow,status⟩ :=
    reply.return_connect_requires_prior_accept_or_rejected_port fair localBranch remoteBranch
      live localActive remoteActive noInstall
  obtain ⟨a,before,bound,l,f,mode,u,replySent⟩ := reply.return_connect_precedes_parent_send
    fair remoteBranch live localActive remoteActive noInstall sent
  obtain ⟨d,earlier,⟨x⟩⟩ :=
    reply.saved_return_hop_has_direct_accept fair.1 (stagedBefore.trans sentBefore) follow
  have testBefore := x.timeTest.trans (x.timeReply.trans (x.timeSend.trans
    (x.timeDelivery.trans (x.timeBuffered.trans (earlier.trans stagedBefore)))))
  refine ⟨j,k,level,t,later,stagedBefore,before.trans_le bound,sent,follow,⟨d,earlier,x,testBefore⟩,?_⟩
  rcases status with rejected | ⟨basic,d,earlier,x,testBefore⟩
  · obtain ⟨n,prior,v,msg,tail,event,wasBasic,head,cause⟩ :=
      rejected_mark_has_basic_origin fair.1 rejected
    obtain ⟨out,old,l,f,mode,z,physical,relay⟩ := reply.rejection_requires_earlier_peer_relay
      W fair.1 distinct onePort remoteBranch acyclic event head cause sent
      (prior.trans stagedBefore) sentBefore
    exact Or.inr ⟨out,old.trans prior,l,f,mode,z,physical,relay⟩
  · exact Or.inl basic

/-- The late successor in the stable reciprocal ChangeRoot obstruction
requires a direct Accept and, if the return stages on Rejected, a
different-port installation at the original Connect sender. -/
theorem reciprocal_changeRoot_requires_old_test_crossing_or_return_candidate
    [Countable Node] [Countable Port] [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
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
          ((∃ first : ParentInstallation W.toLinks r b p,
            ∃ second : ParentInstallation W.toLinks r b (W.reverse p),
              first.sentAt < second.installation ∧ second.sentAt < first.installation) ∨
            (∃ q, (q = p ∨ q = W.reverse p) ∧
              ∃ witness : DeferredConnectWitness W.toLinks r b q,
                witness.ReturnCandidateEvidence)))) := by
  obtain ⟨b,selected,cutoff,old | ⟨left,right,different⟩⟩ :=
    reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores_with_cutoff
      W fair live onePort forest forward backward
  · exact ⟨b,selected,Or.inl old⟩
  refine ⟨b,selected,Or.inr ⟨left,right,different,?_⟩⟩
  rcases distinct_reciprocal_parent_cores_require_crossing_or_deferred_connect fair.1 left right different with
    crossed | ⟨q,orientation,⟨witness⟩⟩
  · exact Or.inl crossed
  have leftActive := unbounded_changeRoot_sender_never_halted fair live forward
  have rightActive := unbounded_changeRoot_sender_never_halted fair live backward
  rcases orientation with same | opposite
  · subst q
    have targetActive : ∀ h, (r.stateAt h (.inl (W.target p))).phase ≠ .halted := by
      rw [W.source_reverse p] at rightActive
      exact rightActive
    exact Or.inr ⟨p,Or.inl rfl,witness,
      witness.return_connect_requires_accept_with_peer_relay_if_rejected W fair distinct onePort
        (by simpa only [W.source_reverse] using selected.2.2.2) selected.2.1 (forest b)
        live targetActive leftActive cutoff⟩
  · subst q
    have targetActive : ∀ h, (r.stateAt h (.inl (W.target (W.reverse p)))).phase ≠ .halted := by
      rw [W.target_reverse p]
      exact leftActive
    exact Or.inr ⟨W.reverse p,Or.inr rfl,witness,
      witness.return_connect_requires_accept_with_peer_relay_if_rejected W fair distinct onePort
        (by rw [W.target_reverse p,W.reverse_reverse p]; exact selected.2.1) selected.2.2.2
        (forest b) live targetActive rightActive cutoff⟩

/-- A ready occurrence names a physical Test sent before its service. -/
private theorem ReadyTestOccurrence.sent_before_service
    (run : r.IsExecution (network G)) {j} (x : ReadyTestOccurrence G r j) : x.sentAt < j := by
  obtain ⟨_,prior,t,sent,ordinal⟩ := receive_has_wire_occurrence run x.received
  have exactSend := wire_occurrence_send_unique x.sent sent x.ordinal ordinal
  have before := (inbox_occurrence_label_is_delivery G
    (x.head ▸ List.mem_cons_self ..)).1
  exact exactSend.symm ▸ (prior.trans before)

/-- A foreign-core Test service producing a direct Accept and the
same-core Test service responsible for a rejection require distinct
physical Test sends, even if both services use the same directed wire. -/
theorem AcceptExchange.separate_from_same_core_probe
    (run : r.IsExecution (network G)) {d n i p q}
    (accept : AcceptExchange G r d i p) (trace : SameCoreTestTrace G r n q) :
    ∃ first : ReadyTestOccurrence G r accept.replyService,
      ∃ second : ReadyTestOccurrence G r trace.service,
        first.wire = p ∧ second.wire = G.reverse q ∧ first.sentAt ≠ second.sentAt := by
  obtain ⟨first,onFirst⟩ := ready_test_has_physical_origin run accept.replyEvent accept.replyHead accept.replyReady
  rw [G.reverse_reverse] at onFirst
  have ready : trace.level ≤ (wake (G.incident (G.source q)) G.weight
      {r.stateAt trace.service (.inl (G.source q)) with inbox := trace.tail}).level := by
    have level := wake_keeps_level_of_sleep_zero (ports := G.incident (G.source q)) (w := G.weight)
      (s := {r.stateAt trace.service (.inl (G.source q)) with inbox := trace.tail})
      (fun sleeping => coreless_level_invariant.stateAt run trace.service (G.source q)
        (sleeping_core_invariant.stateAt run trace.service (G.source q) sleeping))
    exact trace.receiverReady.trans_eq level.symm
  obtain ⟨second,onSecond⟩ := ready_test_has_physical_origin run trace.serviceEvent trace.head ready
  refine ⟨first,second,onFirst,onSecond,?_⟩
  intro equals
  have eventEq := congrArg Prod.fst (Option.some.inj (first.sent.symm.trans (equals ▸ second.sent)))
  have wireEq := onFirst.symm.trans ((PointToPoint.Action.send.inj eventEq).1.trans onSecond)
  have sourceEq : G.target p = G.source q := by rw [wireEq,G.target_reverse]
  have inputEq : G.reverse p = q := by rw [wireEq,G.reverse_reverse]
  have together := first.same_send_same_service run second equals
  have head := accept.replyHead
  rw [together,sourceEq,inputEq,trace.head] at head
  have data := List.cons.inj head
  have sameName : some trace.core = accept.testCore :=
    (Packet.test.inj (Prod.mk.inj data.1).2).2
  have savedCore : (wake (G.incident (G.source q)) G.weight
      {r.stateAt trace.service (.inl (G.source q)) with inbox := trace.tail}).core = some trace.core := by
    unfold wake
    split
    · split <;> exact trace.receiverCore
    · exact trace.receiverCore
  have foreign := accept.replyForeign
  rw [together,sourceEq,← data.2,← sameName,savedCore] at foreign
  exact foreign rfl

/-- When the return stages on Rejected, the required direct Accept
and the real cause of first rejection expose two different physical
Test sends on the shared edge, both before the return send. -/
theorem DeferredConnectWitness.rejected_return_requires_two_physical_probes
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {j level} (beforeInstall : j < reply.parent.installation)
    (follow : FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level)
    (rejected : (r.stateAt j (.inl (G.target p))).status (G.reverse p) = .rejected) :
    ∃ d < j, ∃ accept : AcceptExchange G r d (G.target p) (G.reverse p),
      ∃ n < j, ∃ e, (e = p ∨ e = G.reverse p) ∧ ∃ trace : SameCoreTestTrace G r n e,
        ∃ first : ReadyTestOccurrence G r accept.replyService,
          ∃ second : ReadyTestOccurrence G r trace.service,
            first.wire = G.reverse p ∧ second.wire = G.reverse e ∧
            first.sentAt < j ∧ second.sentAt < j ∧ first.sentAt ≠ second.sentAt ∧
            (e = G.reverse p → second.sentAt < reply.connectSend) := by
  obtain ⟨d,prior,⟨accept⟩⟩ := reply.saved_return_hop_has_direct_accept run beforeInstall follow
  obtain ⟨n,earlier,u,msg,tail,rejection,old,head,cause⟩ := rejected_mark_has_basic_origin run rejected
  have same := rejection_cause_has_same_core_trace run ⟨u,rejection⟩ head cause
  rw [G.reverse_reverse] at same
  have build {e} (onEdge : e = p ∨ e = G.reverse p) (trace : SameCoreTestTrace G r n e) :
      ∃ e, (e = p ∨ e = G.reverse p) ∧ ∃ trace : SameCoreTestTrace G r n e,
        ∃ first : ReadyTestOccurrence G r accept.replyService,
          ∃ second : ReadyTestOccurrence G r trace.service,
            first.wire = G.reverse p ∧ second.wire = G.reverse e ∧
            first.sentAt < j ∧ second.sentAt < j ∧ first.sentAt ≠ second.sentAt ∧
            (e = G.reverse p → second.sentAt < reply.connectSend) := by
    obtain ⟨first,second,onFirst,onSecond,different⟩ := accept.separate_from_same_core_probe run trace
    have incomingBefore (opposite : e = G.reverse p) : second.sentAt < reply.connectSend := by
      subst e
      rw [G.reverse_reverse] at onSecond
      by_contra! after
      have sent := second.sent
      rw [onSecond] at sent
      have alreadyBranch := branch_persists run.2 after (sent_connect_has_branch run reply.sent)
      exact Status.noConfusion (alreadyBranch.symm.trans (sent_test_uses_basic run sent))
    exact ⟨e,onEdge,trace,first,second,onFirst,onSecond,
      (first.sent_before_service run).trans (accept.timeSend.trans
        (accept.timeDelivery.trans (accept.timeBuffered.trans prior))),
      (second.sent_before_service run).trans (trace.serviceByRejection.trans_lt earlier),different,incomingBefore⟩
  refine ⟨d,prior,accept,n,earlier,?_⟩
  rcases same with ⟨⟨forward⟩⟩ | ⟨⟨reverse⟩⟩
  · exact build (Or.inr rfl) forward
  · exact build (Or.inl rfl) reverse

/-- For two Tests on the same directed wire, opposite replies at
the same advertised core require an actual intervening installation
at their common receiver. -/
theorem AcceptExchange.same_core_rejection_requires_receiver_installation
    (run : r.IsExecution (network G)) {d n i p}
    (accept : AcceptExchange G r d i p) (trace : SameCoreTestTrace G r n (G.reverse p))
    (sameName : accept.testCore = some trace.core) :
    ∃ k, min accept.replyService trace.service < k ∧ k < max accept.replyService trace.service ∧
      ∃ t q l f mode tail, r.events.get? k = some (.internal (G.target p) (),t) ∧
        (r.stateAt k (.inl (G.target p))).inbox = (q,.initiate l f mode) :: tail := by
  have wakeCore : (wake (G.incident (G.target p)) G.weight
      {r.stateAt accept.replyService (.inl (G.target p)) with inbox := accept.replyTail}).core =
      (r.stateAt accept.replyService (.inl (G.target p))).core := by
    unfold wake
    split
    · split <;> rfl
    · rfl
  have foreign : (r.stateAt accept.replyService (.inl (G.target p))).core ≠ some trace.core := by
    intro equal
    exact accept.replyForeign (sameName.trans (wakeCore.trans equal).symm)
  have matching := trace.receiverCore
  rw [G.source_reverse] at matching
  have between {a b headPort l core rest} (before : a < b)
      (head : (r.stateAt a (.inl (G.target p))).inbox = (headPort,.test l core) :: rest)
      (changed : (r.stateAt b (.inl (G.target p))).core ≠
        (r.stateAt a (.inl (G.target p))).core) :
      ∃ k, a < k ∧ k < b ∧ ∃ t q l f mode tail,
        r.events.get? k = some (.internal (G.target p) (),t) ∧
        (r.stateAt k (.inl (G.target p))).inbox = (q,.initiate l f mode) :: tail := by
    obtain ⟨k,earlier,later,t,q,l',f,mode,tail,event,installed⟩ :=
      core_change_requires_installation run before.le changed
    rcases eq_or_lt_of_le earlier with rfl | strict
    · rw [head] at installed
      cases (Prod.mk.inj (List.cons.inj installed).1).2
    · exact ⟨k,strict,later,t,q,l',f,mode,tail,event,installed⟩
  rcases lt_trichotomy accept.replyService trace.service with before | equal | after
  · rw [min_eq_left before.le,max_eq_right before.le]
    exact between before accept.replyHead (fun equal => foreign (equal.symm.trans matching))
  · exact (foreign (equal.symm ▸ matching)).elim
  · rw [min_eq_right after.le,max_eq_left after.le]
    have head := trace.head
    rw [G.source_reverse] at head
    exact between after head (fun equal => foreign (equal.trans matching))

/-- A ready occurrence is in the real wire or inbox continuously
from the physical Test send to the corresponding nondeferring service. -/
theorem ReadyTestOccurrence.pending_until_service
    (run : r.IsExecution (network G)) {j} (test : ReadyTestOccurrence G r j)
    {k} (after : test.sentAt < k) (before : k ≤ j) :
    Packet.test test.level test.core ∈ wirePackets (r.stateAt k) test.wire ∨
      (G.reverse test.wire,Packet.test test.level test.core) ∈
        (r.stateAt k (.inl (G.target test.wire))).inbox := by
  rcases le_or_gt k test.receivedAt with beforeReceive | afterReceive
  · exact Or.inl (wire_occurrence_residence run test.sent test.ordinal k after beforeReceive)
  · right
    have present : test.receivedAt ∈ inboxDeliveryLabels G r (G.target test.wire) j := by
      simp [inboxDeliveryLabels,test.head]
    have earlierPresent : test.receivedAt ∈ inboxDeliveryLabels G r (G.target test.wire) k := by
      by_contra absent
      exact (inbox_delivery_label_absence_persists G afterReceive before absent) present
    obtain ⟨⟨d,q,m⟩,entry,equal⟩ := List.mem_map.mp earlierPresent
    change d = test.receivedAt at equal
    subst d
    obtain ⟨_,t,actual,_⟩ := inbox_occurrence_label_is_delivery G entry
    have eventEq := congrArg Prod.fst (Option.some.inj (actual.symm.trans test.received))
    obtain ⟨wire,payload⟩ := PointToPoint.Action.receive.inj eventEq
    have port := (congrArg G.reverse wire)
    rw [G.reverse_reverse] at port
    rw [← inbox_occurrences_erase G run (G.target test.wire) k]
    exact List.mem_map_of_mem (by rwa [port,payload] at entry)

/-- With the probe count at the second send, the earlier ready Test
on the same wire was already handled. Exact receipt labels prevent
physical Tests with equal payloads from being conflated. -/
theorem ReadyTestOccurrence.service_precedes_next_physical_send
    (run : r.IsExecution (network G)) {a b} (first : ReadyTestOccurrence G r a)
    (second : ReadyTestOccurrence G r b) (same : second.wire = first.wire)
    (older : first.sentAt < second.sentAt)
    (counts : ∀ k ≤ second.sentAt, ProbeMessageInvariant G (r.stateAt k)) :
    a < second.sentAt := by
  by_contra! notBefore
  have physical := second.sent
  rw [same] at physical
  obtain ⟨emptyWire,emptyInbox⟩ := test_send_excludes_earlier_pending_test run physical counts
  rcases first.pending_until_service run older notBefore with waiting | queued
  · exact (List.countP_eq_zero.mp emptyWire _ waiting) rfl
  · exact (List.countP_eq_zero.mp emptyInbox _ (mem_portPayloads.mpr queued)) rfl

/-- The first Rejected observation names the actual transition and
its Rejected poststate, as well as the ready Test or Reject cause. -/
theorem first_rejection_before_observation
    (run : r.IsExecution (network G)) {j i p}
    (rejected : (r.stateAt j (.inl i)).status p = .rejected) :
    ∃ n < j, ∃ t msg tail, r.events.get? n = some (.internal i (),t) ∧
      (r.stateAt n (.inl i)).inbox = (p,msg) :: tail ∧
      RejectionCause (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} msg ∧
      (r.stateAt (n+1) (.inl i)).status p = .rejected := by
  classical
  let observed (n : Nat) := (r.stateAt n (.inl i)).status p = .rejected
  have firstExists : ∃ n, observed n := ⟨j,rejected⟩
  have mark := Nat.find_spec firstExists
  have bound := Nat.find_min' firstExists rejected
  have positive : Nat.find firstExists ≠ 0 := by
    intro zero
    rw [zero] at mark
    have initialState : r.start (.inl i) = initial := run.1 (.inl i)
    simp [observed,Path.stateAt,initialState,initial] at mark
  obtain ⟨n,successor⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have old : ¬ observed n := fun status => Nat.find_min firstExists (by omega) status
  have new : observed (n+1) := by
    rw [successor] at mark
    exact mark
  cases event : r.events.get? n with
  | none => exact (old (by simpa only [observed,Path.stateAt,event] using new)).elim
  | some hit =>
    obtain ⟨a,t⟩ := hit
    have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
    obtain ⟨msg,tail,rfl,head,cause⟩ := actual_new_rejected run event old (next ▸ new)
    exact ⟨n,by omega,t,msg,tail,event,head,cause,new⟩

/-- After the true rejection event a physical Test cannot use this
outgoing port. The rejection step itself is a different action. -/
private theorem ReadyTestOccurrence.send_before_port_rejection
    (run : r.IsExecution (network G)) {b n} (test : ReadyTestOccurrence G r b)
    {i t} (event : r.events.get? n = some (.internal i (),t))
    (rejected : (r.stateAt (n+1) (.inl (G.source test.wire))).status test.wire = .rejected) :
    test.sentAt < n := by
  rcases lt_trichotomy test.sentAt n with earlier | equal | after
  · exact earlier
  · have clash := congrArg Prod.fst (Option.some.inj (test.sent.symm.trans (equal ▸ event)))
    cases clash
  · have notBasic : (r.stateAt (n+1) (.inl (G.source test.wire))).status test.wire ≠ .basic :=
      fun basic => Status.noConfusion (rejected.symm.trans basic)
    exact (nonbasic_persists run.2 after notBasic (sent_test_uses_basic run test.sent)).elim

/-- In the Rejected return case the direct-Accept Test must physically
precede the actual rejection. The matching Test either also precedes
rejection on the same direction, or precedes the original Connect
on the opposite wire. On one direction, the earlier ready service
precedes the second physical transmission under the probe count. -/
theorem DeferredConnectWitness.rejected_return_preceding_serial_probes
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {j level} (beforeInstall : j < reply.parent.installation)
    (follow : FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level)
    (rejected : (r.stateAt j (.inl (G.target p))).status (G.reverse p) = .rejected)
    (counts : ∀ k < j, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ d < j, ∃ accept : AcceptExchange G r d (G.target p) (G.reverse p),
      ∃ n < j, ∃ e, (e = p ∨ e = G.reverse p) ∧ ∃ trace : SameCoreTestTrace G r n e,
        ∃ first : ReadyTestOccurrence G r accept.replyService,
          ∃ second : ReadyTestOccurrence G r trace.service,
            first.wire = G.reverse p ∧ second.wire = G.reverse e ∧ first.sentAt < n ∧
            ((second.wire = first.wire ∧ second.sentAt < n ∧
              (accept.replyService < second.sentAt ∨ trace.service < first.sentAt)) ∨
              (second.wire = p ∧ second.sentAt < reply.connectSend)) := by
  obtain ⟨d,prior,⟨accept⟩⟩ := reply.saved_return_hop_has_direct_accept run beforeInstall follow
  obtain ⟨n,earlier,u,msg,tail,rejection,head,cause,after⟩ := first_rejection_before_observation run rejected
  have same := rejection_cause_has_same_core_trace run ⟨u,rejection⟩ head cause
  rw [G.reverse_reverse] at same
  have build {e} (onEdge : e = p ∨ e = G.reverse p) (trace : SameCoreTestTrace G r n e) :
      ∃ e, (e = p ∨ e = G.reverse p) ∧ ∃ trace : SameCoreTestTrace G r n e,
        ∃ first : ReadyTestOccurrence G r accept.replyService,
          ∃ second : ReadyTestOccurrence G r trace.service,
            first.wire = G.reverse p ∧ second.wire = G.reverse e ∧ first.sentAt < n ∧
            ((second.wire = first.wire ∧ second.sentAt < n ∧
              (accept.replyService < second.sentAt ∨ trace.service < first.sentAt)) ∨
              (second.wire = p ∧ second.sentAt < reply.connectSend)) := by
    obtain ⟨first,second,onFirst,onSecond,different⟩ := accept.separate_from_same_core_probe run trace
    have firstBefore := first.send_before_port_rejection run rejection
      (by rwa [onFirst,G.source_reverse])
    refine ⟨e,onEdge,trace,first,second,onFirst,onSecond,firstBefore,?_⟩
    rcases onEdge with rfl | rfl
    · have sameWire := onSecond.trans onFirst.symm
      have secondBefore := second.send_before_port_rejection run rejection
        (by rwa [onSecond,G.source_reverse])
      refine Or.inl ⟨sameWire,secondBefore,?_⟩
      rcases lt_or_gt_of_ne different with earlierSend | laterSend
      · exact Or.inl (first.service_precedes_next_physical_send run second sameWire earlierSend
          (fun k prior => counts k (prior.trans_lt (secondBefore.trans earlier))))
      · exact Or.inr (second.service_precedes_next_physical_send run first sameWire.symm laterSend
          (fun k prior => counts k (prior.trans_lt (firstBefore.trans earlier))))
    · rw [G.reverse_reverse] at onSecond
      refine Or.inr ⟨onSecond,?_⟩
      by_contra! afterOriginal
      have sent := second.sent
      rw [onSecond] at sent
      have marked := branch_persists run.2 afterOriginal (sent_connect_has_branch run reply.sent)
      exact Status.noConfusion (marked.symm.trans (sent_test_uses_basic run sent))
  refine ⟨d,prior,accept,n,earlier,?_⟩
  rcases same with ⟨⟨forward⟩⟩ | ⟨⟨reverse⟩⟩
  · exact build (Or.inr rfl) forward
  · exact build (Or.inl rfl) reverse

/-- An explicit Reject send has a ready matching Test at the actual
staging handler and remains staged continuously until transmission. -/
private theorem sent_reject_has_exact_window
    (run : r.IsExecution (network G)) {a p t}
    (sent : r.events.get? a = some (.send p .reject,t)) :
    ∃ j < a, ∃ u l f tail, r.events.get? j = some (.internal (G.source p) (),u) ∧
      (r.stateAt j (.inl (G.source p))).inbox = (p,.test l f) :: tail ∧
      (let woken := wake (G.incident (G.source p)) G.weight
        {r.stateAt j (.inl (G.source p)) with inbox := tail}
       l ≤ woken.level ∧ f = woken.core) ∧
      ∀ k, j < k → k ≤ a → (p,Packet.reject) ∈ (r.stateAt k (.inl (G.source p))).outbox := by
  obtain ⟨j,prior,act,u,event,absent,window⟩ :=
    staged_packet_has_stable_window run a (sent_packet_in_outbox run sent)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have queued := post ▸ (window (j+1) (Nat.lt_succ_self j) prior).1
  have part : Participates (process G (G.source p)) (r.stateAt j (.inl (G.source p)))
    act (u (.inl (G.source p))) := (run.2 j act u event).2 (.inl (G.source p))
  unfold Participates at part
  split at part
  · exact (absent (part ▸ queued)).elim
  · rcases local_outbox_origin (cause := fun s q packet =>
      RejectOrigin (G.incident (G.source p)) G.weight s p q packet)
      (fun _ => wake_no_reject) (fun _ _ _ => dispatch_reject_origin) part queued with
      old | ⟨q,packet,tail,rfl,head,origin⟩
    · exact (absent old).elim
    · obtain ⟨rfl,l,f,rfl,ready,same,_⟩ := origin
      exact ⟨j,prior,u,l,f,tail,event,head,⟨ready,same⟩,
        fun k start finish => (window k start finish).1⟩

/-- After an exact physical receipt and before the handler of its
labeled occurrence, that occurrence still represents the same packet. -/
private theorem inbox_packet_of_future_labeled_head
    (run : r.IsExecution (network G)) {d k n i p m t labels}
    (delivery : r.events.get? d = some (.receive p m,t))
    (head : inboxOccurrences G r i n = (d,G.reverse p,m) :: labels)
    (after : d < k) (before : k ≤ n) :
    (G.reverse p,m) ∈ (r.stateAt k (.inl i)).inbox := by
  have pending : d ∈ inboxDeliveryLabels G r i n := by simp [inboxDeliveryLabels,head]
  have present : d ∈ inboxDeliveryLabels G r i k := by
    by_contra absent
    exact (inbox_delivery_label_absence_persists G after before absent) pending
  obtain ⟨⟨d',q,packet⟩,entry,equal⟩ := List.mem_map.mp present
  change d' = d at equal
  subst d'
  obtain ⟨_,u,actual,_⟩ := inbox_occurrence_label_is_delivery G entry
  have equality := congrArg Prod.fst (Option.some.inj (actual.symm.trans delivery))
  obtain ⟨wire,payload⟩ := PointToPoint.Action.receive.inj equality
  have port := congrArg G.reverse wire
  rw [G.reverse_reverse] at port
  rw [← inbox_occurrences_erase G run i k]
  exact List.mem_map_of_mem (by rwa [port,payload] at entry)

/-- The level and core in a ready occurrence agree with the actual
Test at the handler's head. -/
private theorem ReadyTestOccurrence.core_eq_from_head
    (run : r.IsExecution (network G)) {j i p l f tail}
    (test : ReadyTestOccurrence G r j) (owner : G.target test.wire = i)
    (head : (r.stateAt j (.inl i)).inbox = (p,.test l f) :: tail) : test.core = f := by
  have actual := inbox_occurrences_erase G run (G.target test.wire) j
  rw [test.head,List.map_cons,owner,head] at actual
  exact (Packet.test.inj (Prod.mk.inj (List.cons.inj actual).1).2).2

/-- If a Rejected return is caused by an explicit Reject, then the
mandatory direct-Accept Test preceded the physical Test that caused
that Reject. A competing Test cannot be sent while the Reject from
the earlier Test is still pending, under the prefix probe count. -/
theorem AcceptExchange.foreign_probe_precedes_explicit_rejection_probe
    (run : r.IsExecution (network G)) {d n i p}
    (accept : AcceptExchange G r d i p) {u tail}
    (rejection : r.events.get? n = some (.internal (G.source p) (),u))
    (rejectHead : (r.stateAt n (.inl (G.source p))).inbox = (p,.reject) :: tail)
    (marked : (r.stateAt (n+1) (.inl (G.source p))).status p = .rejected)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ first : ReadyTestOccurrence G r accept.replyService,
      ∃ j < n, ∃ second : ReadyTestOccurrence G r j,
        first.wire = p ∧ second.wire = p ∧ first.sentAt < second.sentAt ∧
        accept.replyService < second.sentAt ∧
        ((∃ k, accept.replyService < k ∧ k < j ∧ ∃ q, InstallsOn r (G.target p) k q) ∨
          (∃ k, first.sentAt < k ∧ k < second.sentAt ∧ ∃ q, InstallsOn r (G.source p) k q)) := by
  obtain ⟨v,vEarlier,labels,receivedState,rejectOccurrence,received⟩ :=
    inbox_head_occurrence_has_delivery G run rejectHead
  obtain ⟨s,sEarlier,sentState,sent,ordinal⟩ := receive_has_wire_occurrence run received
  obtain ⟨j,jEarlier,serviceState,l,f,rest,event,testHead,⟨ready,sameCore⟩,window⟩ :=
    sent_reject_has_exact_window run sent
  rw [G.source_reverse] at event testHead ready sameCore window
  obtain ⟨first,firstWire⟩ := ready_test_has_physical_origin run accept.replyEvent
    accept.replyHead accept.replyReady
  obtain ⟨second,secondWire⟩ := ready_test_has_physical_origin run event testHead ready
  rw [G.reverse_reverse] at firstWire secondWire
  have notSame : first.sentAt ≠ second.sentAt := by
    intro equal
    have sameService := first.same_send_same_service run second equal
    have head := accept.replyHead
    rw [sameService,testHead] at head
    have data := List.cons.inj head
    have name := (Packet.test.inj (Prod.mk.inj data.1).2).2
    have foreign := accept.replyForeign
    rw [sameService,← data.2,← name] at foreign
    exact foreign sameCore
  have firstBefore := first.send_before_port_rejection run rejection (by rwa [firstWire])
  have sameWire := secondWire.trans firstWire.symm
  have firstEarlier : first.sentAt < second.sentAt := by
    rcases lt_or_gt_of_ne notSame with good | reversed
    · exact good
    · have replyEarlier := second.service_precedes_next_physical_send run first sameWire.symm reversed
        (fun k prior => counts k (prior.trans firstBefore.le))
      have rejectPending : Packet.reject ∈ pendingOn G (r.stateAt first.sentAt) (G.reverse p) := by
        unfold pendingOn
        rcases le_or_gt first.sentAt s with beforeSend | afterSend
        · rw [G.source_reverse]
          exact List.mem_append_right _ (mem_portPayloads.mpr (window _ replyEarlier beforeSend))
        · rcases le_or_gt first.sentAt v with beforeDelivery | afterDelivery
          · exact List.mem_append_left _ (List.mem_append_right _
              (wire_occurrence_residence run sent ordinal _ afterSend beforeDelivery))
          · rw [G.target_reverse]
            exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr
              (inbox_packet_of_future_labeled_head run received
                (by simpa only [G.reverse_reverse] using rejectOccurrence) afterDelivery firstBefore.le)))
      have rejectPositive : 0 < countOn G (r.stateAt first.sentAt) (G.reverse p) testReply :=
        List.countP_pos_iff.mpr ⟨.reject,rejectPending,rfl⟩
      have actual := first.sent
      rw [firstWire] at actual
      have inOutbox := sent_packet_in_outbox run actual
      have testPending : Packet.test first.level first.core ∈ pendingOn G (r.stateAt first.sentAt) p :=
        List.mem_append_right _ (mem_portPayloads.mpr inOutbox)
      have testPositive : 0 < countOn G (r.stateAt first.sentAt) p testPacket :=
        List.countP_pos_iff.mpr ⟨_,testPending,rfl⟩
      have invariant := counts first.sentAt firstBefore.le p
      unfold probeMessages at invariant
      rw [sent_test_uses_basic run actual] at invariant
      have slot := sent_test_matches_slot run actual
      have basic : Status.basic ≠ .rejected := by decide
      simp only [basic,ite_false,slot,ite_true] at invariant
      omega
  have finalOrder := first.service_precedes_next_physical_send run second sameWire firstEarlier
    (fun k prior => counts k (prior.trans ((second.sent_before_service run).trans
      (jEarlier.trans (sEarlier.trans vEarlier))).le))
  refine ⟨first,j,jEarlier.trans (sEarlier.trans vEarlier),second,firstWire,secondWire,firstEarlier,finalOrder,?_⟩
  have firstCore := first.core_eq_from_head run (by rw [firstWire]) accept.replyHead
  have secondCore := second.core_eq_from_head run (by rw [secondWire]) testHead
  by_cases sameTag : first.core = second.core
  · left
    have awakeCore {s : State Port} : (wake (G.incident (G.target p)) G.weight s).core = s.core := by
      unfold wake
      split
      · split <;> rfl
      · rfl
    have receiver : (r.stateAt j (.inl (G.target p))).core = f := by
      rwa [awakeCore,eq_comm] at sameCore
    have previous : (r.stateAt accept.replyService (.inl (G.target p))).core ≠ f := by
      intro equal
      apply accept.replyForeign
      rw [awakeCore,equal,← firstCore,sameTag,secondCore]
    obtain ⟨k,start,finish,t,q,l',f',mode,tail,service,head⟩ :=
      core_change_requires_installation run (finalOrder.trans (second.sent_before_service run)).le
        (fun same => previous (same.symm.trans receiver))
    refine ⟨k,lt_of_le_of_ne start ?_,finish,q,t,l',f',mode,tail,service,head⟩
    intro equal
    subst k
    rw [accept.replyHead] at head
    cases (Prod.mk.inj (List.cons.inj head).1).2
  · right
    have firstSend := first.sent
    have secondSend := second.sent
    rw [firstWire] at firstSend
    rw [secondWire] at secondSend
    have earlierCore := (sent_test_has_current_metadata run firstSend).2
    have laterCore := (sent_test_has_current_metadata run secondSend).2
    obtain ⟨k,start,finish,t,q,l',f',mode,tail,service,head⟩ :=
      core_change_requires_installation run firstEarlier.le
        (fun equal => sameTag (earlierCore.symm.trans (equal.symm.trans laterCore)))
    refine ⟨k,lt_of_le_of_ne start ?_,finish,q,t,l',f',mode,tail,service,head⟩
    intro equal
    subst k
    have clash := congrArg Prod.fst (Option.some.inj (firstSend.symm.trans service))
    cases clash

/-- The matching Test that directly rejects the return port had an
older service before the original Connect deferral. The exact same
Test was not ready then, so the receiver had to cross its level in
an actual installation strictly before the later rejection. -/
theorem DeferredConnectWitness.direct_rejection_requires_threshold_installation
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {n l f t tail} (rejects : r.events.get? n = some (.internal (G.target p) (),t))
    (head : (r.stateAt n (.inl (G.target p))).inbox = (G.reverse p,.test l f) :: tail)
    (ready : l ≤ (wake (G.incident (G.target p)) G.weight
      {r.stateAt n (.inl (G.target p)) with inbox := tail}).level)
    (marked : (r.stateAt (n+1) (.inl (G.target p))).status (G.reverse p) = .rejected) :
    ∃ early < reply.initialService, ∃ test : ReadyTestOccurrence G r n,
      test.wire = p ∧ test.level = l ∧ test.sentAt < reply.connectSend ∧
      (r.stateAt early (.inl (G.target p))).level < l ∧
      ∃ h, early < h ∧ h < n ∧ (r.stateAt h (.inl (G.target p))).level < l ∧
        ∃ u q inc core mode rest,
          r.events.get? h = some (.internal (G.target p) (),u) ∧
          (r.stateAt h (.inl (G.target p))).inbox = (q,.initiate inc core mode) :: rest ∧ l ≤ inc := by
  classical
  have afterDeferral : reply.initialService < n := by
    by_contra! earlier
    have basic := deferred_connect_leaves_basic run reply.initiallyServiced reply.initialHead reply.deferred
    exact nonbasic_persists run.2 (Nat.succ_le_succ earlier)
      (fun bad => Status.noConfusion (marked.symm.trans bad)) basic
  obtain ⟨test,wire⟩ := ready_test_has_physical_origin run rejects head ready
  rw [G.reverse_reverse] at wire
  have testSent := test.sent
  have testReceived := test.received
  have testRank := test.ordinal
  rw [wire] at testSent testReceived testRank
  have testEarlier : test.sentAt < reply.connectSend := by
    by_contra! later
    have branch := branch_persists run.2 later (sent_connect_has_branch run reply.sent)
    exact Status.noConfusion (branch.symm.trans (sent_test_uses_basic run testSent))
  obtain ⟨d,prior,labels,u,connectHead,connectReceived⟩ :=
    inbox_head_occurrence_has_delivery G run reply.initialHead
  rw [G.reverse_reverse] at connectReceived
  obtain ⟨a,earlier,v,causal,connectRank⟩ := receive_has_wire_occurrence run connectReceived
  have same := connect_send_index_unique run causal reply.sent
  rw [same] at connectRank
  have deliveryOrder := wire_occurrence_receive_lt_of_send_lt testEarlier testSent testRank connectRank
  have labeled : inboxDeliveryLabels G r (G.target p) reply.initialService = d :: labels.map Prod.fst := by
    simp [inboxDeliveryLabels,connectHead]
  obtain ⟨old,oldAfter,oldBefore,oldState,oldRest,oldEvent,oldLabels⟩ :=
    earlier_delivery_serviced_before_later_head G testReceived connectReceived rfl rfl deliveryOrder prior labeled
  cases olderHead : inboxOccurrences G r (G.target p) old with
  | nil => simp [inboxDeliveryLabels,olderHead] at oldLabels
  | cons entry rest =>
    obtain ⟨d',q,m⟩ := entry
    have dEq : d' = test.receivedAt := by
      simpa [inboxDeliveryLabels,olderHead] using congrArg List.head? oldLabels
    subst d'
    obtain ⟨_,w,olderReceive,_⟩ := inbox_occurrence_label_is_delivery G (olderHead ▸ List.mem_cons_self ..)
    have samePacket := congrArg Prod.fst (Option.some.inj (olderReceive.symm.trans testReceived))
    obtain ⟨reverse,payload⟩ := PointToPoint.Action.receive.inj samePacket
    have port : q = G.reverse p := by rw [←reverse,G.reverse_reverse]
    subst m
    subst q
    have headAtOld : (r.stateAt old (.inl (G.target p))).inbox =
        (G.reverse p,.test test.level test.core) :: rest.map Prod.snd := by
      rw [← inbox_occurrences_erase G run (G.target p) old,olderHead,List.map_cons]
    have testLevel : test.level = l := by
      have newer := test.head
      rw [wire] at newer
      have raw := inbox_occurrences_erase G run (G.target p) n
      rw [newer,List.map_cons,head] at raw
      exact (Packet.test.inj (Prod.mk.inj (List.cons.inj raw).1).2).1
    have beforeReady : (r.stateAt old (.inl (G.target p))).level < l := by
      by_contra! atLeast
      have olderReady : test.level ≤ (wake (G.incident (G.target p)) G.weight
          {r.stateAt old (.inl (G.target p)) with inbox := rest.map Prod.snd}).level := by
        rw [testLevel,wake_keeps_level_of_sleep_zero (ports := G.incident (G.target p)) (w := G.weight)
          (s := {r.stateAt old (.inl (G.target p)) with inbox := rest.map Prod.snd})
          (fun sleep => coreless_level_invariant.stateAt run old (G.target p)
            (sleeping_core_invariant.stateAt run old (G.target p) sleep))]
        exact atLeast
      let first : ReadyTestOccurrence G r old := ⟨p,test.level,test.core,test.sentAt,test.receivedAt,
        test.sendState,test.receiveState,oldState,rest,testSent,testReceived,oldEvent,olderHead,olderReady,testRank⟩
      exact (Nat.ne_of_lt (oldBefore.trans afterDeferral)) (first.same_send_same_service run test rfl)
    have nowReady : l ≤ (r.stateAt n (.inl (G.target p))).level := by
      rwa [wake_keeps_level_of_sleep_zero (ports := G.incident (G.target p)) (w := G.weight)
        (s := {r.stateAt n (.inl (G.target p)) with inbox := tail})
        (fun sleep => coreless_level_invariant.stateAt run n (G.target p)
          (sleeping_core_invariant.stateAt run n (G.target p) sleep))] at ready
    obtain ⟨h,after,before,below,u,q,inc,core,mode,more,install,atHead,_,atLeast⟩ :=
      level_threshold_crossing_has_initiate run (oldBefore.trans afterDeferral).le beforeReady nowReady
    refine ⟨old,oldBefore,test,wire,testLevel,testEarlier,beforeReady,h,lt_of_le_of_ne after ?_,
      before,below,u,q,inc,core,mode,more,install,atHead,atLeast⟩
    intro equal
    subst h
    rw [headAtOld] at atHead
    cases (Prod.mk.inj (List.cons.inj atHead).1).2

/-- Before the return Connect physically sends, an installation on
its shared port can only use an ordinary peer relay. The installed
level is the original Connect level unless the peer's level actually
decreases between the original Connect and the final parent send. -/
theorem DeferredConnectWitness.early_shared_installation_is_peer_relay
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    (different : (r.stateAt b (.inl (G.source p))).core ≠
      (r.stateAt b (.inl (G.target p))).core)
    {k a level inc core mode t rest}
    (returnSent : r.events.get? k = some (.send (G.reverse p) (.connect level),t))
    (early : a < k) (beforeParentSend : k < reply.parent.sentAt)
    (head : (r.stateAt a (.inl (G.target p))).inbox = (G.reverse p,.initiate inc core mode) :: rest) :
    (∃ s < a, ∃ v, r.events.get? s = some (.send p (.initiate inc core mode),v) ∧
      ∃ h < s, reply.connectSend < h ∧ ∃ u q tail, q ≠ p ∧
        r.events.get? h = some (.internal (G.source p) (),u) ∧
        (r.stateAt h (.inl (G.source p))).inbox = (q,.initiate inc core mode) :: tail) ∧
    (inc = reply.level ∨ ∃ j, reply.connectSend ≤ j ∧ j < reply.parent.sentAt ∧
      (r.stateAt (j+1) (.inl (G.source p))).level < (r.stateAt j (.inl (G.source p))).level) := by
  obtain ⟨d,prior,labels,u,physicalHead,received⟩ := inbox_head_occurrence_has_delivery G run head
  rw [G.reverse_reverse] at received
  obtain ⟨s,before,v,sent,matched⟩ := receive_has_wire_occurrence run received
  have earlier := before.trans prior
  obtain ⟨h,relayBefore,originalBefore,z,q,tail,differentPort,event,relayHead⟩ :=
    reply.earlier_initiate_requires_peer_installation run returnSent (earlier.trans early) sent
  refine ⟨⟨s,earlier,v,sent,h,relayBefore,originalBefore,z,q,tail,differentPort,event,relayHead⟩,?_⟩
  rcases reply.sender_level_constant_or_drops run different with constant | drop
  · left
    have atSend := constant s (originalBefore.trans relayBefore).le
      (earlier.trans (early.trans beforeParentSend)).le
    obtain ⟨h',stageBefore,z',event',_,kind⟩ := sent_initiate_handler_cases run sent
    rcases kind with ⟨ordinary,_⟩ | ⟨remote,tail',connectHead,done,guards⟩
    · exact ordinary.trans atSend
    · obtain ⟨d',fromHead,labels',v',physicalHead',received'⟩ :=
        inbox_head_occurrence_has_delivery G run connectHead
      obtain ⟨s',before',u',sent',_⟩ := receive_has_wire_occurrence run received'
      have same := connect_send_index_unique run sent' returnSent
      have contradiction := before'.trans (fromHead.trans (stageBefore.trans (earlier.trans early)))
      exact (Nat.lt_irrefl _ (same ▸ contradiction)).elim
  · exact Or.inr drop

/-- Either cause of a Rejected return forces an actual earlier
installation. An explicit Reject requires the prefix probe count
and changes core at one endpoint between its probes. A direct Test
instead forces a level increase at the return sender. -/
theorem DeferredConnectWitness.rejected_return_requires_prior_installation
    (run : r.IsExecution (network G)) {b p} (reply : DeferredConnectWitness G r b p)
    {j level} (beforeInstall : j < reply.parent.installation)
    (follow : FollowConnect (r.stateAt j (.inl (G.target p))) (G.reverse p) level)
    (rejected : (r.stateAt j (.inl (G.target p))).status (G.reverse p) = .rejected)
    (counts : ∀ k < j, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ n < j, ∃ t msg tail, r.events.get? n = some (.internal (G.target p) (),t) ∧
      (r.stateAt n (.inl (G.target p))).inbox = (G.reverse p,msg) :: tail ∧
      (((msg = .reject) ∧ ∃ h < n, ∃ q,
        InstallsOn r (G.source p) h q ∨ InstallsOn r (G.target p) h q) ∨
        (∃ l f, msg = .test l f ∧ ∃ e < reply.initialService, ∃ h,
          e < h ∧ h < n ∧ (r.stateAt h (.inl (G.target p))).level < l ∧
          l ≤ (r.stateAt (h+1) (.inl (G.target p))).level ∧
          ∃ q, InstallsOn r (G.target p) h q)) := by
  obtain ⟨n,prior,t,msg,tail,event,head,cause,marked⟩ := first_rejection_before_observation run rejected
  refine ⟨n,prior,t,msg,tail,event,head,?_⟩
  cases cause with
  | explicit =>
    have actual : r.events.get? n = some (.internal (G.source (G.reverse p)) (),t) := by
      rwa [G.source_reverse]
    have raw : (r.stateAt n (.inl (G.source (G.reverse p)))).inbox = (G.reverse p,.reject) :: tail := by
      rwa [G.source_reverse]
    have post : (r.stateAt (n+1) (.inl (G.source (G.reverse p)))).status (G.reverse p) = .rejected := by
      rwa [G.source_reverse]
    obtain ⟨a,earlier,⟨accept⟩⟩ := reply.saved_return_hop_has_direct_accept run beforeInstall follow
    obtain ⟨first,b,stageBefore,second,firstWire,secondWire,order,readyBefore,changed⟩ :=
      accept.foreign_probe_precedes_explicit_rejection_probe run actual raw post
        (fun k cutoff => counts k (cutoff.trans_lt prior))
    refine Or.inl ⟨rfl,?_⟩
    rcases changed with ⟨h,_,before,q,install⟩ | ⟨h,_,before,q,install⟩
    · exact ⟨h,before.trans stageBefore,q,Or.inl (by simpa only [G.target_reverse] using install)⟩
    · exact ⟨h,before.trans ((second.sent_before_service run).trans stageBefore),q,
        Or.inr (by simpa only [G.source_reverse] using install)⟩
  | @sameCore l f ready same =>
    obtain ⟨e,early,test,wire,tag,earlier,low,h,after,before,below,
        u,q,inc,core,mode,rest,install,atHead,atLeast⟩ :=
      reply.direct_rejection_requires_threshold_installation run event head ready marked
    have next : r.stateAt (h+1) = u := by simp only [Path.stateAt,install]
    have installed : (u (.inl (G.target p))).level = inc := by
      rw [service_head_effect run.2 install atHead]
      exact dispatch_initiate_sets_level ..
    refine Or.inr ⟨l,f,rfl,e,early,h,after,before,below,?_ ,q,u,inc,core,mode,rest,install,atHead⟩
    rw [next,installed]
    exact atLeast


end DistributedAlgorithms.GHS.Protocol


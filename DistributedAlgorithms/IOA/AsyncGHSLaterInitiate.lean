import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrenceOrder
import DistributedAlgorithms.IOA.AsyncGHSReplyStagingOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
variable [Countable Node] [Countable Port]

/-- A later physical Initiate delivery cannot be lost behind an older
Initiate head. Under eventual service guards it forces an actual
installation after the older installation's event. -/
theorem fair_later_initiate_delivery_forces_later_installation
    (fair : r.IsFairExecution (tasks G)) {d h j i p q l f mode l' f' mode' u labels}
    (earlier : d < h)
    (olderHead : inboxOccurrences G r i j = (d,p,.initiate l f mode) :: labels)
    (laterDelivery : r.events.get? h = some (.receive q (.initiate l' f' mode'),u))
    (owner : G.target q = i)
    (live : ∀ n, max (h+1) (j+1) ≤ n → (r.stateAt n (.inl i)).stopped = false)
    (awake : ∀ n, max (h+1) (j+1) ≤ n → (r.stateAt n (.inl i)).phase ≠ .asleep)
    (active : ∀ n, max (h+1) (j+1) ≤ n → (r.stateAt n (.inl i)).phase ≠ .halted) :
    ∃ k > j, InstallsOn r i k (G.reverse q) := by
  let first := max (h+1) (j+1)
  have labeled : h ∈ inboxDeliveryLabels G r i first :=
    later_delivery_pending_after_initiate_head G fair.1 earlier olderHead laterDelivery owner
  obtain ⟨⟨index,e,m⟩,member,labelEq⟩ := List.mem_map.mp labeled
  change index = h at labelEq
  subst index
  obtain ⟨_,v,event,_⟩ := inbox_occurrence_label_is_delivery G member
  have action := PointToPoint.Action.receive.inj
    (congrArg Prod.fst (Option.some.inj (event.symm.trans laterDelivery)))
  obtain ⟨direction,rfl⟩ := action
  have port : e = G.reverse q := by rw [←direction,G.reverse_reverse]
  subst e
  have pending : (G.reverse q,Packet.initiate l' f' mode') ∈ (r.stateAt first (.inl i)).inbox := by
    rw [← inbox_occurrences_erase G fair.1 i first]
    exact List.mem_map_of_mem member
  obtain ⟨index,position⟩ := List.mem_iff_getElem?.mp pending
  obtain ⟨k,after,t,tail,service,head,_⟩ := fair_buffered_occurrence_eventually_serviced fair
    position live awake active
  exact ⟨k,(Nat.lt_of_succ_le (le_max_right (h+1) (j+1))).trans_le after,
    t,l',f',mode',tail,service,head⟩

/-- A later physical Initiate on a wire carrying arbitrarily late
receipts forces an installation after the exact earlier Initiate
head, provided the child continues servicing packets. -/
theorem fair_later_initiate_send_forces_later_installation
    (fair : r.IsFairExecution (tasks G)) {a d j s e l f mode l' f' mode' u t labels}
    (olderSend : r.events.get? a = some (.send e (.initiate l f mode),u))
    (olderMatch : WireOccurrenceMatch r e a d)
    (olderHead : inboxOccurrences G r (G.target e) j =
      (d,G.reverse e,.initiate l f mode) :: labels)
    (later : a < s) (newerSend : r.events.get? s = some (.send e (.initiate l' f' mode'),t))
    (live : ∀ n > j, (r.stateAt n (.inl (G.target e))).stopped = false)
    (awake : ∀ n > j, (r.stateAt n (.inl (G.target e))).phase ≠ .asleep)
    (active : ∀ n > j, (r.stateAt n (.inl (G.target e))).phase ≠ .halted)
    (ongoing : ∀ bound, ∃ n ≥ bound, ∃ m t, r.events.get? n = some (.receive e m,t)) :
    ∃ k > j, InstallsOn r (G.target e) k (G.reverse e) := by
  obtain ⟨v,prior,w,delivery,ordinal⟩ :=
    wire_occurrence_from_unbounded_receipts fair.1 newerSend ongoing
  have deliveryOrder := wire_occurrence_receive_lt_of_send_lt later olderSend olderMatch ordinal
  exact fair_later_initiate_delivery_forces_later_installation fair deliveryOrder olderHead delivery rfl
    (fun n after => live n ((Nat.lt_of_succ_le (le_max_right (v+1) (j+1))).trans_le after))
    (fun n after => awake n ((Nat.lt_of_succ_le (le_max_right (v+1) (j+1))).trans_le after))
    (fun n after => active n ((Nat.lt_of_succ_le (le_max_right (v+1) (j+1))).trans_le after))

/-- If a child never installs another Initiate after a given
ordinal-matched announcement on a Branch wire, any subsequent
installation at the live sender with that port already Branch
must itself use that shared port. Otherwise it forwards a later
Initiate that forces another child installation. -/
theorem stable_child_installation_excludes_parent_forwarding
    (fair : r.IsFairExecution (tasks G)) {a d j h e p l f mode u labels}
    (olderSend : r.events.get? a = some (.send e (.initiate l f mode),u))
    (olderMatch : WireOccurrenceMatch r e a d)
    (olderHead : inboxOccurrences G r (G.target e) j =
      (d,G.reverse e,.initiate l f mode) :: labels)
    (later : a < h) (installed : InstallsOn r (G.source e) h p)
    (marked : HasBranch (r.stateAt h) (G.source e) e)
    (senderLive : ∀ n > h, (r.stateAt n (.inl (G.source e))).stopped = false)
    (live : ∀ n > j, (r.stateAt n (.inl (G.target e))).stopped = false)
    (awake : ∀ n > j, (r.stateAt n (.inl (G.target e))).phase ≠ .asleep)
    (active : ∀ n > j, (r.stateAt n (.inl (G.target e))).phase ≠ .halted)
    (ongoing : ∀ bound, ∃ n ≥ bound, ∃ m t, r.events.get? n = some (.receive e m,t))
    (noLater : ∀ k > j, ∀ p, ¬ InstallsOn r (G.target e) k p) :
    p = e := by
  by_contra different
  obtain ⟨l',f',mode',staged⟩ :=
    installed.stages_on_other_branch fair.1 (Ne.symm different) marked
  obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair (i := G.source e) (first := h+1)
    (fun n after => senderLive n after)
  obtain ⟨s,after,t,send,_,_,_,_,_⟩ := flush.member_sent_and_received staged
  obtain ⟨k,late,next⟩ :=
    fair_later_initiate_send_forces_later_installation fair olderSend olderMatch olderHead
      (later.trans (Nat.lt_of_succ_le after)) send live awake active ongoing
  exact noLater k late _ next

/-- In a stable bilateral Branch pair, if the parent installed after
sending the child's final Initiate, its own last installation must
use the reciprocal direction. This includes a late Branch mark at
the parent, whose staged control otherwise forces a new installation. -/
theorem stable_bilateral_branch_later_parent_installation_is_reciprocal
    (fair : r.IsFairExecution (tasks G)) {a d j h b e p l f mode u labels}
    (olderSend : r.events.get? a = some (.send e (.initiate l f mode),u))
    (olderMatch : WireOccurrenceMatch r e a d)
    (olderHead : inboxOccurrences G r (G.target e) j =
      (d,G.reverse e,.initiate l f mode) :: labels)
    (later : a < h) (installed : InstallsOn r (G.source e) h p)
    (sourceBranch : HasBranch (r.stateAt b) (G.source e) e)
    (targetBranch : HasBranch (r.stateAt b) (G.target e) (G.reverse e))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (awake : ∀ n > j, (r.stateAt n (.inl (G.target e))).phase ≠ .asleep)
    (sourceActive : ∀ n, (r.stateAt n (.inl (G.source e))).phase ≠ .halted)
    (targetActive : ∀ n, (r.stateAt n (.inl (G.target e))).phase ≠ .halted)
    (ongoing : ∀ bound, ∃ n ≥ bound, ∃ m t, r.events.get? n = some (.receive e m,t))
    (noChild : ∀ k > j, ∀ p, ¬ InstallsOn r (G.target e) k p)
    (noParent : ∀ k > h, ∀ p, ¬ InstallsOn r (G.source e) k p) :
    p = e := by
  classical
  by_cases marked : HasBranch (r.stateAt h) (G.source e) e
  · exact stable_child_installation_excludes_parent_forwarding fair olderSend olderMatch olderHead
      later installed marked (fun n _ => live n _) (fun n _ => live n _) awake
      (fun n _ => targetActive n) ongoing noChild
  let branch (n : Nat) := HasBranch (r.stateAt n) (G.source e) e
  have ever : ∃ n, branch n := ⟨b,sourceBranch⟩
  have first := Nat.find_spec ever
  have firstAfter : h < Nat.find ever := by
    by_contra! past
    exact marked (branch_persists fair.1.2 past first)
  obtain ⟨k,successor⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find ever ≠ 0)
  have old : ¬ branch k := fun flag => Nat.find_min ever (by omega) flag
  have nextBranch : branch (k+1) := by
    rw [successor] at first
    exact first
  have afterH : h ≤ k := by omega
  cases event : r.events.get? k with
  | none => exact (old (by simpa only [branch,Path.stateAt,event] using nextBranch)).elim
  | some step =>
    obtain ⟨a',post⟩ := step
    have next : r.stateAt (k+1) = post := by simp only [Path.stateAt,event]
    obtain ⟨packet,control,staged⟩ :=
      new_branch_stages_control fair.1 event old (next ▸ nextBranch)
    obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair (i := G.source e) (first := k+1)
      (fun n _ => live n _)
    obtain ⟨s,sendAfter,t,sent,_,_,_,_,_⟩ := flush.member_sent_and_received (next.symm ▸ staged)
    cases packet with
    | initiate l' f' mode' =>
      obtain ⟨m,late,result⟩ := fair_later_initiate_send_forces_later_installation fair olderSend
        olderMatch olderHead (later.trans_le (afterH.trans ((Nat.le_succ k).trans sendAfter))) sent
        (fun n _ => live n _) awake (fun n _ => targetActive n) ongoing
      exact (noChild m late _ result).elim
    | connect level =>
      have ready : (r.stateAt b (.inl (G.target e))).status (G.reverse e) ≠ .basic :=
        fun basic => Status.noConfusion (targetBranch.symm.trans basic)
      obtain ⟨d',after',u',delivery,ordinal,j',served,v',tail,service,head,
        out,emitted,inc,core,mode',z,reply,origin,back,returned,w,hit,replyOrdinal,
        m,installedAfter,t',rest,notice,front,_⟩ :=
        fair_sent_connect_installs_reply fair sent ready (fun n _ => live n _)
          (fun n _ => targetActive n) (fun n _ => live n _) (fun n _ => sourceActive n)
      have late : h < m :=
        (afterH.trans ((Nat.le_succ k).trans sendAfter)).trans_lt
          (after'.trans (served.trans (emitted.trans (returned.trans installedAfter))))
      exact (noParent m late e ⟨t',inc,core,mode',rest,notice,front⟩).elim
    | test | accept | reject | report | changeRoot => exact control.elim

omit [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port] in
private theorem no_installation_after_last_before_cutoff
    {i j b} (stable : NoInstallation r i (j+1) b)
    (cutoff : ∀ n, b ≤ n → NoInstallation r i b n) {k q}
    (later : j < k) (installed : InstallsOn r i k q) : False := by
  obtain ⟨t,l,f,mode,tail,event,head⟩ := installed
  by_cases early : k < b
  · exact stable k later early t q l f mode tail event head
  · have after := Nat.le_of_not_gt early
    exact cutoff (k+1) (after.trans (Nat.le_succ k)) k after (Nat.lt_succ_self k)
      t q l f mode tail event head

/-- In a stable bilateral Branch pair with arbitrarily late physical
traffic on the parent-to-child wire, a saved parent-port Accept
either answers a stale pre-installation Test or has reciprocal
final parent pointers. -/
theorem stable_parent_accept_from_stale_test_or_reciprocal_parent
    (fair : r.IsFairExecution (tasks G)) {b p}
    (best : (r.stateAt b (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt b (.inl (G.source p))).parent = some p)
    (childBranch : HasBranch (r.stateAt b) (G.source p) p)
    (parentBranch : HasBranch (r.stateAt b) (G.target p) (G.reverse p))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (childActive : ∀ n, (r.stateAt n (.inl (G.source p))).phase ≠ .halted)
    (parentActive : ∀ n, (r.stateAt n (.inl (G.target p))).phase ≠ .halted)
    (ongoing : ∀ bound, ∃ n ≥ bound, ∃ m t, r.events.get? n = some (.receive (G.reverse p) m,t))
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    (∃ j k, j < k ∧ k < b ∧ InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) b ∧
      ∃ x : AcceptExchange G r k (G.source p) p, x.testSend < j ∧
        (x.testCore ≠ (r.stateAt (j+1) (.inl (G.source p))).core ∨
          x.testLevel < (r.stateAt (j+1) (.inl (G.source p))).level)) ∨
      (r.stateAt b (.inl (G.target p))).parent = some (G.reverse p) := by
  classical
  obtain ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,olderSend,earlier,arrives,received,
    ordinal,⟨labels,head⟩,x,after,receiptOrder,acceptMatch,⟨old,stale⟩ | ⟨h,aBefore,upper,w,q,level,core,m,tail,
      service,input⟩⟩ := saved_parent_accept_requires_stale_test_or_parent_installation_with_head
      fair.1 best parent
  · obtain ⟨post,l',f',mode',rest,hit,queued⟩ := installation
    have projected := inbox_occurrences_erase G fair.1 (G.source p) j
    rw [head,List.map_cons] at projected
    have actual := service_head_effect fair.1.2 hit projected.symm
    have next : r.stateAt (j+1) = post := by simp only [Path.stateAt,hit]
    have installedCore : (r.stateAt (j+1) (.inl (G.source p))).core = some f := by
      rw [next,actual,dispatch_initiate_stores_core]
    have installedLevel : (r.stateAt (j+1) (.inl (G.source p))).level = l := by
      rw [next,actual,dispatch_initiate_sets_level]
    exact Or.inl ⟨j,k,prior,before,⟨post,l',f',mode',rest,hit,queued⟩,epoch,x,old,
      by simpa only [installedCore,installedLevel] using stale⟩
  have early : h < b := upper.trans (x.timeSend.trans (x.timeDelivery.trans (x.timeBuffered.trans before)))
  let installs (n : Nat) := ∃ q, InstallsOn r (G.target p) n q
  let h' := Nat.findGreatest installs (b-1)
  have occurs : installs h := ⟨q,w,level,core,m,tail,service,input⟩
  have beforeCutoff : h' < b := by
    have cap := Nat.findGreatest_le (P := installs) (b-1)
    omega
  have later : a < h' := aBefore.trans_le (Nat.le_findGreatest (by omega : h ≤ b-1) occurs)
  have selected : installs h' := Nat.findGreatest_spec (show h ≤ b-1 by omega) occurs
  obtain ⟨q',actual⟩ := selected
  have remoteEpoch : NoInstallation r (G.target p) (h'+1) b := by
    intro n start finish u s l' f' m' rest hit queued
    exact Nat.findGreatest_is_greatest (show h' < n from start) (show n ≤ b-1 by omega)
      (show installs n from ⟨s,u,l',f',m',rest,hit,queued⟩)
  have childAwake (n : Nat) (late : j < n) :
      (r.stateAt n (.inl (G.source p))).phase ≠ .asleep := by
    obtain ⟨post,l',f',mode',rest,hit,queued⟩ := installation
    have next : r.stateAt (j+1) = post := by simp only [Path.stateAt,hit]
    have present : (r.stateAt (j+1) (.inl (G.source p))).core ≠ none := by
      rw [next,service_head_effect fair.1.2 hit queued,dispatch_initiate_stores_core]
      simp
    exact fun asleep => core_present_persists fair.1 late present
      (sleeping_core_invariant.stateAt fair.1 n (G.source p) asleep)
  have olderHead : inboxOccurrences G r (G.target (G.reverse p)) j =
      (d,G.reverse (G.reverse p),.initiate l f mode) :: labels := by
    rw [G.target_reverse p,G.reverse_reverse p]
    exact head
  have remoteInstall : InstallsOn r (G.source (G.reverse p)) h' q' := by
    rw [G.source_reverse p]
    exact actual
  have same := stable_bilateral_branch_later_parent_installation_is_reciprocal
    (e := G.reverse p) fair olderSend ordinal olderHead later remoteInstall
    (by rw [G.source_reverse p]; exact parentBranch)
    (by rw [G.target_reverse p,G.reverse_reverse p]; exact childBranch) live
    (by rw [G.target_reverse p]; exact childAwake)
    (by rw [G.source_reverse p]; exact parentActive)
    (by rw [G.target_reverse p]; exact childActive) ongoing
    (by rw [G.target_reverse p]
        exact fun n late z => no_installation_after_last_before_cutoff epoch (noInstall _) late)
    (by rw [G.source_reverse p]
        exact fun n late z => no_installation_after_last_before_cutoff remoteEpoch (noInstall _) late)
  have framed := (metadata_preserved_without_installation fair.1 beforeCutoff remoteEpoch).2.2
  exact Or.inr ((framed.trans (actual.parent_at_next fair.1)).trans (congrArg some same))

theorem stable_parent_accept_from_old_test_or_reciprocal_parent
    (fair : r.IsFairExecution (tasks G)) {b p}
    (best : (r.stateAt b (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt b (.inl (G.source p))).parent = some p)
    (childBranch : HasBranch (r.stateAt b) (G.source p) p)
    (parentBranch : HasBranch (r.stateAt b) (G.target p) (G.reverse p))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (childActive : ∀ n, (r.stateAt n (.inl (G.source p))).phase ≠ .halted)
    (parentActive : ∀ n, (r.stateAt n (.inl (G.target p))).phase ≠ .halted)
    (ongoing : ∀ bound, ∃ n ≥ bound, ∃ m t, r.events.get? n = some (.receive (G.reverse p) m,t))
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    (∃ j k, j < k ∧ k < b ∧ InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) b ∧
      ∃ x : AcceptExchange G r k (G.source p) p, x.testSend < j) ∨
      (r.stateAt b (.inl (G.target p))).parent = some (G.reverse p) := by
  rcases stable_parent_accept_from_stale_test_or_reciprocal_parent fair best parent
    childBranch parentBranch live childActive parentActive ongoing noInstall with old | reciprocal
  · obtain ⟨j,k,prior,before,installation,epoch,x,older,stale⟩ := old
    exact Or.inl ⟨j,k,prior,before,installation,epoch,x,older⟩
  · exact Or.inr reciprocal

/-- In a live fair Branch forest, arbitrarily late ChangeRoot
sends in both directions of one edge imply either a parent-port
Accept answering a stale pre-installation Test or reciprocal installed
parents at the stable mutual routing snapshot. -/
theorem reciprocal_changeRoot_requires_stale_test_or_reciprocal_parents_with_cutoff
    [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    {p} (forward : UnboundedChangeRootOn r p)
    (backward : UnboundedChangeRootOn r (W.reverse p)) :
    ∃ b, MutualBranchBest W.toLinks (r.stateAt b) p ∧
      (∀ i n, b ≤ n → NoInstallation r i b n) ∧
      ((∃ q, (q = p ∨ q = W.reverse p) ∧
          (r.stateAt b (.inl (W.source q))).parent = some q ∧ ∃ j k, j < k ∧ k < b ∧
          InstallsOn r (W.source q) j q ∧ NoInstallation r (W.source q) (j+1) b ∧
          ∃ x : AcceptExchange W.toLinks r k (W.source q) q, x.testSend < j ∧
            (x.testCore ≠ (r.stateAt (j+1) (.inl (W.source q))).core ∨
              x.testLevel < (r.stateAt (j+1) (.inl (W.source q))).level)) ∨
        ((r.stateAt b (.inl (W.source p))).parent = some p ∧
          (r.stateAt b (.inl (W.target p))).parent = some (W.reverse p))) := by
  obtain ⟨first,_,_,noInstall,metadata⟩ := stable_control_suffix_of_branch_forest W fair live onePort forest
  obtain ⟨b,later,best⟩ := stable_candidate_suffix fair.1 noInstall
  have marks (k : Nat) (after : b ≤ k) (i : Node) (q : Port) :=
    ((metadata k (later.trans after) i).2.2.2 q).trans ((metadata b later i).2.2.2 q).symm
  obtain ⟨n,late,t,sent⟩ := forward b
  obtain ⟨m,after,u,reverseSent⟩ := backward b
  have selected := opposite_changeRoot_sends_expose_stable_mutual_best fair.1 sent reverseSent late after
    (fun k bound i => (best k bound i).1) marks
  have leftActive := unbounded_changeRoot_sender_never_halted fair live forward
  have rightActive := unbounded_changeRoot_sender_never_halted fair live backward
  have rightAtTarget : ∀ n, (r.stateAt n (.inl (W.target p))).phase ≠ .halted := by
    rw [W.source_reverse p] at rightActive
    exact rightActive
  have stable (i : Node) (n : Nat) (after : b ≤ n) : NoInstallation r i b n :=
    fun k begin endAt => noInstall i n (later.trans after) k (later.trans begin) endAt
  have rightMark := selected.2.2.2
  rw [W.source_reverse p] at rightMark
  have active (h : Nat) (i : Node) (endpoint : i ∈ [W.source p,W.target p]) :
      (r.stateAt h (.inl i)).phase ≠ .halted := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at endpoint
    rcases endpoint with rfl | rfl
    · exact leftActive h
    · exact rightAtTarget h
  have continuallyReceived {q : Port} (sends : UnboundedChangeRootOn r q) :
      ∀ bound, ∃ n ≥ bound, ∃ m t, r.events.get? n = some (.receive q m,t) := by
    intro bound
    obtain ⟨n,after,t,sent⟩ := sends bound
    obtain ⟨d,late,u,received,ordinal⟩ := PointToPoint.network_send_eventually_received
      (endpoints W.toLinks) (processTasks W.toLinks) r q fair sent
    exact ⟨d,after.trans late.le,Packet.changeRoot,u,received⟩
  refine ⟨b,selected,stable,?_⟩
  rcases stable_bilateral_branch_has_parent fair selected.2.1 rightMark live active stable with left | right
  · rcases stable_parent_accept_from_stale_test_or_reciprocal_parent fair selected.1 left
      selected.2.1 rightMark live leftActive rightAtTarget (continuallyReceived backward) stable with old | both
    · exact Or.inl ⟨p,Or.inl rfl,left,old⟩
    · exact Or.inr ⟨left,both⟩
  · have rightOwner : (r.stateAt b (.inl (W.source (W.reverse p)))).parent = some (W.reverse p) :=
      (W.source_reverse p).symm ▸ right
    have reverseMark : HasBranch (r.stateAt b) (W.target (W.reverse p)) (W.reverse (W.reverse p)) := by
      rw [W.target_reverse p,W.reverse_reverse p]
      exact selected.2.1
    have leftAtTarget : ∀ n, (r.stateAt n (.inl (W.target (W.reverse p)))).phase ≠ .halted := by
      rw [W.target_reverse p]
      exact leftActive
    have sendingBack : UnboundedChangeRootOn r (W.reverse (W.reverse p)) := by
      rw [W.reverse_reverse p]
      exact forward
    rcases stable_parent_accept_from_stale_test_or_reciprocal_parent fair selected.2.2.1 rightOwner
      selected.2.2.2 reverseMark live rightActive leftAtTarget (continuallyReceived sendingBack) stable with old | both
    · exact Or.inl ⟨W.reverse p,Or.inr rfl,rightOwner,old⟩
    · rw [W.target_reverse p,W.reverse_reverse p] at both
      exact Or.inr ⟨both,right⟩

theorem reciprocal_changeRoot_requires_stale_test_or_reciprocal_parents
    [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    {p} (forward : UnboundedChangeRootOn r p)
    (backward : UnboundedChangeRootOn r (W.reverse p)) :
    ∃ b, MutualBranchBest W.toLinks (r.stateAt b) p ∧
      ((∃ q, (q = p ∨ q = W.reverse p) ∧
          (r.stateAt b (.inl (W.source q))).parent = some q ∧ ∃ j k, j < k ∧ k < b ∧
          InstallsOn r (W.source q) j q ∧ NoInstallation r (W.source q) (j+1) b ∧
          ∃ x : AcceptExchange W.toLinks r k (W.source q) q, x.testSend < j ∧
            (x.testCore ≠ (r.stateAt (j+1) (.inl (W.source q))).core ∨
              x.testLevel < (r.stateAt (j+1) (.inl (W.source q))).level)) ∨
        ((r.stateAt b (.inl (W.source p))).parent = some p ∧
          (r.stateAt b (.inl (W.target p))).parent = some (W.reverse p))) := by
  obtain ⟨b,selected,_,cases⟩ :=
    reciprocal_changeRoot_requires_stale_test_or_reciprocal_parents_with_cutoff
      W fair live onePort forest forward backward
  exact ⟨b,selected,cases⟩

theorem reciprocal_changeRoot_requires_old_test_or_reciprocal_parents
    [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    {p} (forward : UnboundedChangeRootOn r p)
    (backward : UnboundedChangeRootOn r (W.reverse p)) :
    ∃ b, MutualBranchBest W.toLinks (r.stateAt b) p ∧
      ((∃ q, (q = p ∨ q = W.reverse p) ∧
          (r.stateAt b (.inl (W.source q))).parent = some q ∧ ∃ j k, j < k ∧ k < b ∧
          InstallsOn r (W.source q) j q ∧ NoInstallation r (W.source q) (j+1) b ∧
          ∃ x : AcceptExchange W.toLinks r k (W.source q) q, x.testSend < j) ∨
        ((r.stateAt b (.inl (W.source p))).parent = some p ∧
          (r.stateAt b (.inl (W.target p))).parent = some (W.reverse p))) := by
  obtain ⟨b,selected,old | reciprocal⟩ :=
    reciprocal_changeRoot_requires_stale_test_or_reciprocal_parents W fair live onePort forest forward backward
  · obtain ⟨q,edge,parent,j,k,prior,before,installation,epoch,x,older,stale⟩ := old
    exact ⟨b,selected,Or.inl ⟨q,edge,parent,j,k,prior,before,installation,epoch,x,older⟩⟩
  · exact ⟨b,selected,Or.inr reciprocal⟩

omit [Countable Node] [Countable Port] in
private theorem accept_with_same_final_core_requires_earlier_test
    (run : r.IsExecution (network G)) {b p j remote k}
    (installation : InstallsOn r (G.source p) j p)
    (before : k < b) (ordered : remote ≤ j)
    (localEpoch : NoInstallation r (G.source p) (j+1) b)
    (remoteEpoch : NoInstallation r (G.target p) (remote+1) b)
    (sameCore : (r.stateAt b (.inl (G.source p))).core = (r.stateAt b (.inl (G.target p))).core)
    (x : AcceptExchange G r k (G.source p) p) :
    x.testSend < j := by
  by_contra! notOld
  have differentStep : x.testSend ≠ j := by
    intro equal
    obtain ⟨t,l,f,mode,tail,event,head⟩ := installation
    have clash := congrArg Prod.fst (Option.some.inj (x.testSendEvent.symm.trans (equal.symm ▸ event)))
    cases clash
  have later : j < x.testSend := lt_of_le_of_ne notOld (Ne.symm differentStep)
  have beforeReply := x.timeTest.trans x.timeReply
  have replyBefore := x.timeSend.trans (x.timeDelivery.trans (x.timeBuffered.trans before))
  have testBefore := beforeReply.trans replyBefore
  have localCore := (metadata_preserved_without_installation run testBefore.le
    (i := G.source p) (fun n start finish => localEpoch n (later.trans_le start) finish)).1
  have remoteLater : remote < x.replyService := ordered.trans_lt (later.trans beforeReply)
  have remoteCore := (metadata_preserved_without_installation run replyBefore.le
    (i := G.target p) (fun n start finish => remoteEpoch n (remoteLater.trans_le start) finish)).1
  have testCore := (sent_test_has_current_metadata run x.testSendEvent).2
  let recipient := {r.stateAt x.replyService (.inl (G.target p)) with inbox := x.replyTail}
  have wakeCore : (wake (G.incident (G.target p)) G.weight recipient).core = recipient.core := by
    unfold wake
    split
    · split <;> rfl
    · rfl
  have foreign := x.replyForeign
  change x.testCore ≠ (wake _ _ recipient).core at foreign
  rw [wakeCore] at foreign
  exact foreign (testCore.symm.trans (localCore.symm.trans (sameCore.trans remoteCore)))

omit [Countable Node] [Countable Port] in
/-- If both endpoints save their shared parent port and their final
core agrees, the endpoint installed last must use an earlier Test. -/
theorem same_core_reciprocal_parent_routes_require_old_test
    (run : r.IsExecution (network G)) {b p}
    (leftBest : (r.stateAt b (.inl (G.source p))).bestHop = some p)
    (rightBest : (r.stateAt b (.inl (G.source (G.reverse p)))).bestHop = some (G.reverse p))
    (leftParent : (r.stateAt b (.inl (G.source p))).parent = some p)
    (rightParent : (r.stateAt b (.inl (G.source (G.reverse p)))).parent = some (G.reverse p))
    (sameCore : (r.stateAt b (.inl (G.source p))).core = (r.stateAt b (.inl (G.target p))).core) :
    ∃ q, (q = p ∨ q = G.reverse p) ∧
      (r.stateAt b (.inl (G.source q))).parent = some q ∧ ∃ j k, j < k ∧ k < b ∧
      InstallsOn r (G.source q) j q ∧ NoInstallation r (G.source q) (j+1) b ∧
      ∃ x : AcceptExchange G r k (G.source q) q, x.testSend < j := by
  obtain ⟨j,k,a,d,l,f,mode,t,v,prior,before,install,epoch,sent,received,early,arrives,ordinal,
    left,rest⟩ := saved_parent_accept_chronology run leftBest leftParent
  obtain ⟨j',k',a',d',l',f',mode',t',v',prior',before',install',epoch',sent',received',early',
    arrives',ordinal',right,rest'⟩ := saved_parent_accept_chronology run rightBest rightParent
  rcases le_total j' j with ordered | ordered
  · have remote : NoInstallation r (G.target p) (j'+1) b := by
      rw [G.source_reverse p] at epoch'
      exact epoch'
    exact ⟨p,Or.inl rfl,leftParent,j,k,prior,before,install,epoch,left,
      accept_with_same_final_core_requires_earlier_test run install before ordered epoch remote sameCore left⟩
  · have remote : NoInstallation r (G.target (G.reverse p)) (j+1) b := by
      rw [G.target_reverse p]
      exact epoch
    have same : (r.stateAt b (.inl (G.source (G.reverse p)))).core =
        (r.stateAt b (.inl (G.target (G.reverse p)))).core := by
      rw [G.source_reverse p,G.target_reverse p]
      exact sameCore.symm
    exact ⟨G.reverse p,Or.inr rfl,rightParent,j',k',prior',before',install',epoch',right,
      accept_with_same_final_core_requires_earlier_test run install' before' ordered epoch' remote same right⟩

/-- For genuinely unbounded reciprocal routing, the reciprocal-parent
alternative can be restricted to different installed cores. -/
theorem reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores_with_cutoff
    [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    {p} (forward : UnboundedChangeRootOn r p) (backward : UnboundedChangeRootOn r (W.reverse p)) :
    ∃ b, MutualBranchBest W.toLinks (r.stateAt b) p ∧
      (∀ i n, b ≤ n → NoInstallation r i b n) ∧
      ((∃ q, (q = p ∨ q = W.reverse p) ∧
          (r.stateAt b (.inl (W.source q))).parent = some q ∧ ∃ j k, j < k ∧ k < b ∧
          InstallsOn r (W.source q) j q ∧ NoInstallation r (W.source q) (j+1) b ∧
          ∃ x : AcceptExchange W.toLinks r k (W.source q) q, x.testSend < j) ∨
        ((r.stateAt b (.inl (W.source p))).parent = some p ∧
          (r.stateAt b (.inl (W.target p))).parent = some (W.reverse p) ∧
          (r.stateAt b (.inl (W.source p))).core ≠ (r.stateAt b (.inl (W.target p))).core)) := by
  obtain ⟨b,selected,cutoff,old | ⟨leftParent,rightParent⟩⟩ :=
    reciprocal_changeRoot_requires_stale_test_or_reciprocal_parents_with_cutoff
      W fair live onePort forest forward backward
  · obtain ⟨q,edge,parent,j,k,prior,before,installation,epoch,x,older,stale⟩ := old
    exact ⟨b,selected,cutoff,Or.inl ⟨q,edge,parent,j,k,prior,before,installation,epoch,x,older⟩⟩
  refine ⟨b,selected,cutoff,?_⟩
  by_cases same : (r.stateAt b (.inl (W.source p))).core = (r.stateAt b (.inl (W.target p))).core
  · have right : (r.stateAt b (.inl (W.source (W.reverse p)))).parent = some (W.reverse p) :=
      (W.source_reverse p).symm ▸ rightParent
    exact Or.inl (same_core_reciprocal_parent_routes_require_old_test fair.1 selected.1
      selected.2.2.1 leftParent right same)
  · exact Or.inr ⟨leftParent,rightParent,same⟩

theorem reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores
    [Finite Node] [Finite Port]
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
          (r.stateAt b (.inl (W.source p))).core ≠ (r.stateAt b (.inl (W.target p))).core)) := by
  obtain ⟨b,selected,_,cases⟩ :=
    reciprocal_changeRoot_requires_old_test_or_distinct_reciprocal_cores_with_cutoff
      W fair live onePort forest forward backward
  exact ⟨b,selected,cases⟩


end DistributedAlgorithms.GHS.Protocol


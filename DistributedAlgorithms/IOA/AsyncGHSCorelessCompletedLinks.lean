import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem coreless_before (run : r.IsExecution (network G)) {i : Node} {a b : Nat}
    (ordered : a ≤ b) (empty : (r.stateAt b (.inl i)).core = none) :
    (r.stateAt a (.inl i)).core = none := by
  by_contra named
  exact core_present_persists run ordered named empty

private theorem coreless_best_is_branch (run : r.IsExecution (network G)) {n i p}
    (empty : (r.stateAt n (.inl i)).core = none)
    (best : (r.stateAt n (.inl i)).bestHop = some p) :
    HasBranch (r.stateAt n) i p := by
  obtain ⟨j,jn,t,tail,event,⟨head,_⟩ | ⟨v,head,_,_⟩⟩ :=
    best_hop_has_accept_or_report run best
  · exact (inbox_reply_receiver_has_core run (head ▸ List.mem_cons_self ..)
      (Or.inl rfl) (coreless_before run jn.le empty)).elim
  · have nonbasic := nonbasic_persists run.2 jn.le
      (inbox_report_uses_nonbasic_port run (head ▸ List.mem_cons_self ..))
    have unrejected := coreless_port_not_rejected run n i empty p
    unfold HasBranch
    cases status : (r.stateAt n (.inl i)).status p with
    | basic => exact (nonbasic status).elim
    | branch => rfl
    | rejected => exact (unrejected status).elim

/-- A marked port at a node that has not installed any core is its
unique wake choice. Reports on non-Basic ports cannot change that
choice, and a coreless node cannot absorb at level zero. -/
theorem coreless_branch_is_wake_choice (run : r.IsExecution (network G)) {n i p}
    (empty : (r.stateAt n (.inl i)).core = none)
    (branch : HasBranch (r.stateAt n) i p) :
    least G.weight (G.incident i) = some p := by
  classical
  let marked (k : Nat) := HasBranch (r.stateAt k) i p
  have existsMark : ∃ k, marked k := ⟨n,branch⟩
  have first : marked (Nat.find existsMark) := Nat.find_spec existsMark
  have byN : Nat.find existsMark ≤ n := Nat.find_min' existsMark branch
  cases atFirst : Nat.find existsMark with
  | zero =>
    rw [atFirst] at first
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [marked,HasBranch,Path.stateAt,initialized,initial] at first
  | succ j =>
    rw [atFirst] at first byN
    have earlier : j ≤ n := (Nat.le_succ j).trans byN
    have old : ¬ marked j := Nat.find_min existsMark (by rw [atFirst]; exact Nat.lt_succ_self _)
    have noneHere := coreless_before run earlier empty
    cases event : r.events.get? j with
    | none => exact (old (by simpa only [marked,Path.stateAt,event] using first)).elim
    | some next =>
      obtain ⟨action,t⟩ := next
      have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
      rcases new_branch_stages_connect_or_absorbs run event old (post ▸ first) with
        ⟨l,queued⟩ | ⟨l,tail,level,core,mode,internal,head,lower,staged⟩
      · have absent : (p,Packet.connect l) ∉ (r.stateAt j (.inl i)).outbox := by
          intro prior
          exact old (network_connect_sound.stateAt run j i p l prior)
        rcases actual_connect_generation run event absent queued with ⟨_,woke⟩ |
          ⟨q,msg,tail,_,_,cause⟩
        · exact woke.2.1
        · cases cause with
          | wakingConnect woke | wakingTest woke => exact woke.2.1
          | changeRoot route | parentReport route =>
            exact (old (coreless_best_is_branch run noneHere route.1)).elim
      · have zero := coreless_level_invariant.stateAt run j i noneHere
        have awakeZero := (wake_coreless_level (ports := G.incident i) (w := G.weight)
          (s := {r.stateAt j (.inl i) with inbox := tail})
          (sleeping_core_invariant.stateAt run j i) noneHere zero).2
        rw [awakeZero] at lower
        exact (Nat.not_lt_zero _ lower).elim

private theorem wake_keeps_unrejected {s : State Port} {ports : List Port} {w : Port → Nat}
    {p : Port} (unrejected : s.status p ≠ .rejected) :
    (wake ports w s).status p ≠ .rejected := by
  unfold wake
  split
  · split
    · exact unrejected
    · rename_i q _
      by_cases same : p = q
      · simp [same,emit,select]
      · simpa [emit,select,same] using unrejected
  · exact unrejected

/-- A coreless node's side of any already completed incident link
has a Branch mark, including when it was the recipient of Connect. -/
theorem coreless_completed_receiver_marked (run : r.IsExecution (network G)) {n j e}
    (done : JoinCompletedAt G r e j) (earlier : j < n)
    (empty : (r.stateAt n (.inl (G.target e))).core = none) :
    HasBranch (r.stateAt n) (G.target e) (G.reverse e) := by
  obtain ⟨l,t,tail,event,head,completed⟩ := done
  let i := G.target e
  let s : State Port := {r.stateAt j (.inl i) with inbox := tail}
  let woken := wake (G.incident i) G.weight s
  have startEmpty := coreless_before run earlier.le empty
  have zero := coreless_level_invariant.stateAt run j i startEmpty
  have wokenZero : woken.level = 0 :=
    (wake_coreless_level (s := s) (sleeping_core_invariant.stateAt run j i) startEmpty zero).2
  have unrejected : woken.status (G.reverse e) ≠ .rejected :=
    wake_keeps_unrejected (coreless_port_not_rejected run j i startEmpty (G.reverse e))
  have noAbsorb : ¬ l < woken.level := by simp [wokenZero]
  have nonbasic : woken.status (G.reverse e) ≠ .basic := completed.resolve_left noAbsorb
  have marked : woken.status (G.reverse e) = .branch := by
    cases status : woken.status (G.reverse e) with
    | basic => exact (nonbasic status).elim
    | branch => rfl
    | rejected => exact (unrejected status).elim
  have effect := service_head_effect run.2 event head
  have after : HasBranch (r.stateAt (j+1)) i (G.reverse e) := by
    unfold HasBranch
    have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
    change t (.inl i) = dispatch (G.incident i) G.weight s (G.reverse e) (.connect l) at effect
    rw [post,effect]
    change (receiveConnect (G.incident i) G.weight s (G.reverse e) l).status (G.reverse e) = .branch
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right noAbsorb,ite_eq_right nonbasic]
    exact marked
  exact branch_persists run.2 earlier after

/-- The completed graph has at most one neighbor at a coreless node,
and that neighbor is the physical target of its wake port. -/
theorem coreless_completed_neighbor_is_wake_target (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e y}
    (empty : (r.stateAt n (.inl (W.source e))).core = none)
    (wakeMark : HasBranch (r.stateAt n) (W.source e) e)
    (adj : (CompletedJoinGraph W r n).Adj (W.source e) y) :
    y = W.target e := by
  have selected := coreless_branch_is_wake_choice run empty wakeMark
  rcases adj with ⟨p,source,target,j,jn,done⟩ | ⟨p,source,target,j,jn,done⟩
  · have marked := branch_persists run.2 jn.le (done.sender_branch run)
    rw [source] at marked
    have chosen := coreless_branch_is_wake_choice run empty marked
    have same := Option.some.inj (chosen.symm.trans selected)
    exact target.symm.trans (congrArg W.target same)
  · have receiverEmpty : (r.stateAt n (.inl (W.target p))).core = none := target.symm ▸ empty
    have marked := coreless_completed_receiver_marked run done jn receiverEmpty
    rw [target] at marked
    have chosen := coreless_branch_is_wake_choice run empty marked
    have same := Option.some.inj (chosen.symm.trans selected)
    exact source.symm.trans ((W.target_reverse p).symm.trans (congrArg W.target same))

/-- A Connect advertised at level zero is already on a completed
link once its sender installs a first core, provided all earlier
physical Initiates used completed links. -/
theorem zero_connect_is_completed_when_sender_named
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {a n e t}
    (sent : r.events.get? a = some (.send e (.connect 0),t))
    (named : (r.stateAt n (.inl (W.source e))).core ≠ none)
    (good : InitiatesUseCompletedLinks W r n) :
    (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) := by
  classical
  let i := W.source e
  have zero := (sent_connect_advertises_level run sent).symm
  have beforeCore : (r.stateAt a (.inl i)).core = none := by
    cases core : (r.stateAt a (.inl i)).core with
    | none => rfl
    | some name =>
      have positive := (stored_core_has_seed run core).positive_level_and_edge.1
      exact (positive.ne' zero).elim
  let hasCore (k : Nat) := (r.stateAt k (.inl i)).core ≠ none
  have existsCore : ∃ k, hasCore k := ⟨n,named⟩
  have firstNamed := Nat.find_spec existsCore
  have byN := Nat.find_min' existsCore named
  have afterSend : a < Nat.find existsCore := by
    by_contra! earlier
    exact (core_present_persists run earlier firstNamed) beforeCore
  cases first : Nat.find existsCore with
  | zero => exact (Nat.not_lt_zero _ (first ▸ afterSend)).elim
  | succ k =>
    rw [first] at byN afterSend firstNamed
    have ak := Nat.le_of_lt_succ afterSend
    have kn : k < n := Nat.lt_of_succ_le byN
    have coreless : (r.stateAt k (.inl i)).core = none := by
      by_contra notEmpty
      exact (Nat.find_min existsCore (by rw [first]; exact Nat.lt_succ_self _)) notEmpty
    obtain ⟨tag,stored⟩ : ∃ tag, (r.stateAt (k+1) (.inl i)).core = some tag :=
      Option.ne_none_iff_exists'.mp firstNamed
    obtain ⟨j,prior,u,p,mode,tail,event,head,_⟩ := stored_core_parent_has_initiate run (k+1) stored
    have afterInstall : (r.stateAt (j+1) (.inl i)).core = some tag := by
      have effect := service_head_effect run.2 event head
      exact ((congrArg (fun q : Config Node Port => (q (.inl i)).core)
        (show r.stateAt (j+1) = u from by simp only [Path.stateAt,event])).trans
          ((congrArg State.core effect).trans (dispatch_initiate_stores_core ..)))
    have jk : j = k := by
      apply Nat.le_antisymm (Nat.le_of_lt_succ prior)
      by_contra notAfter
      have earlier := Nat.lt_of_not_ge notAfter
      have atK := core_present_persists run (Nat.succ_le_of_lt earlier)
        (show (r.stateAt (j+1) (.inl i)).core ≠ none from by rw [afterInstall]; simp)
      exact atK coreless
    subst j
    obtain ⟨d,dk,labels,v,occurrence,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨b,bd,w,incoming,ordinal⟩ := receive_has_wire_occurrence run received
    have source : W.source p = i := (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
    have marked := branch_persists run.2 ak (sent_connect_has_branch run sent)
    have link := completed_join_graph_mono W (bd.trans dk).le
      (good b (bd.trans (dk.trans kn)) (W.reverse p) _ tag mode w incoming)
    rw [W.source_reverse,W.target_reverse,source] at link
    have same := coreless_completed_neighbor_is_wake_target W run coreless marked link.symm
    rw [same] at link
    exact completed_join_graph_mono W kn.le link.symm

/-- The outstanding earlier request at a first premature relay cannot
be the sender's level-zero wake request. -/
theorem first_premature_initiate_requires_positive_connect
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e l f mode t}
    (sent : r.events.get? n = some (.send e (.initiate l f mode),t))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (old : InitiatesUseCompletedLinks W r n) :
    ∃ a < n, ∃ level u, 0 < level ∧ r.events.get? a = some (.send e (.connect level),u) := by
  obtain ⟨j,p,tail,v,a,level,u,b,d,w,z,aj,bd,dj,jn,_,_,connect,_,_,_,_,_,service,head⟩ :=
    first_initiate_before_completion_has_pending_connect_and_completed_input W run sent uncompleted old
  refine ⟨a,aj.trans jn,level,u,?_,connect⟩
  by_contra! missing
  have zero := Nat.eq_zero_of_le_zero missing
  have namedHere : (r.stateAt (j+1) (.inl (W.source e))).core = some f := by
    have post : r.stateAt (j+1) = v := by simp only [Path.stateAt,service]
    rw [post,service_head_effect run.2 service head]
    exact dispatch_initiate_stores_core ..
  have named := core_present_persists run (Nat.succ_le_of_lt jn)
    (show (r.stateAt (j+1) (.inl (W.source e))).core ≠ none from by rw [namedHere]; simp)
  rw [zero] at connect
  exact uncompleted (zero_connect_is_completed_when_sender_named W run connect named old)

/-- A first premature Initiate requires an actual winning Report
earlier in the causal history of the outstanding Connect. -/
theorem first_premature_initiate_traces_to_winning_connect
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e l f mode t}
    (sent : r.events.get? n = some (.send e (.initiate l f mode),t))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (old : InitiatesUseCompletedLinks W r n) :
    ∃ a < n, ∃ level u, 0 < level ∧ r.events.get? a = some (.send e (.connect level),u) ∧
      ∃ j < a, WinningConnectAt W r e j := by
  obtain ⟨a,an,level,u,positive,connect⟩ :=
    first_premature_initiate_requires_positive_connect W run sent uncompleted old
  obtain ⟨j,ja,woke | winning⟩ := sent_connect_has_wake_or_winning_component_bound W run connect
  · exact (positive.ne' woke.2.2).elim
  · exact ⟨a,an,level,u,positive,connect,j,ja,winning⟩


end DistributedAlgorithms.GHS.Protocol


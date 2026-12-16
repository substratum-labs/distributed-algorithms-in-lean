import DistributedAlgorithms.IOA.AsyncGHSCompletedLevels
import DistributedAlgorithms.IOA.AsyncGHSSleepingQuiet
import DistributedAlgorithms.IOA.AsyncGHSChannelOrder
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem one_le_joinedLevel (a b : Nat) : 1 ≤ joinedLevel a b := by
  unfold joinedLevel
  split <;> omega

omit [DecidableEq Node] in
/-- Any node incident to an edge in `CompletedJoinGraph W r n` has
positive `completedLevels W r n`. -/
theorem completedLevels_pos_of_adj {n x y}
    (edge : (CompletedJoinGraph W r n).Adj x y) :
    0 < completedLevels W r n x := by
  induction n with
  | zero =>
      rcases edge with ⟨_,_,_,_,lt,_⟩ | ⟨_,_,_,_,lt,_⟩ <;> exact (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
      rcases completed_join_graph_step W (r := r) (n := k) with unchanged | ⟨e,done,fresh,_⟩
      · rw [completedLevels_at_unchanged_graph W unchanged]
        exact ih (unchanged ▸ edge)
      · by_cases adjK : (CompletedJoinGraph W r k).Adj x y
        · exact (ih adjK).trans_le (completedLevels_mono W (Nat.le_succ k) x)
        · have touched : (CompletedJoinGraph W r k).Reachable (W.source e) x ∨
              (CompletedJoinGraph W r k).Reachable (W.target e) x := by
            rcases edge with ⟨p,hp1,hp2,j,jk,comp⟩ | ⟨p,hp1,hp2,j,jk,comp⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp jk with lt | rfl
              · exact (adjK (Or.inl ⟨p,hp1,hp2,j,lt,comp⟩)).elim
              · have eqP := completed_join_event_unique comp done
                subst eqP
                exact Or.inl (hp1 ▸ Reachable.refl _)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp jk with lt | rfl
              · exact (adjK (Or.inr ⟨p,hp1,hp2,j,lt,comp⟩)).elim
              · have eqP := completed_join_event_unique comp done
                subst eqP
                exact Or.inr (hp2 ▸ Reachable.refl _)
          rw [completedLevels_at_fresh_join W done fresh,joinedLevels,ite_eq_left touched]
          exact one_le_joinedLevel _ _

omit [DecidableEq Node] in
/-- A node with `completedLevels W r n i = 0` is isolated in
`CompletedJoinGraph W r n`: every node reachable from `i` equals `i`. -/
theorem eq_of_reachable_of_completedLevels_zero {n i x}
    (zero : completedLevels W r n i = 0)
    (reach : (CompletedJoinGraph W r n).Reachable i x) :
    x = i := by
  rcases reach with ⟨walk⟩
  cases walk with
  | nil => rfl
  | cons adj _ =>
      have pos := completedLevels_pos_of_adj adj
      omega

omit [DecidableEq Node] in
/-- In a spanning completed component with more than one process,
every process has positive completed rank. -/
theorem completedLevels_pos_of_preconnected [Nontrivial Node] {n}
    (span : (CompletedJoinGraph W r n).Preconnected) (i : Node) :
    0 < completedLevels W r n i := by
  obtain ⟨j, different⟩ := exists_ne i
  by_contra! nonpositive
  exact different (eq_of_reachable_of_completedLevels_zero
    (Nat.eq_zero_of_le_zero nonpositive) (span i j))

private theorem wake_of_awake (ports : List Port) (w : Port → Nat) {s : State Port}
    (h : s.phase ≠ .asleep) : wake ports w s = s := by
  unfold wake
  simp [h]

private theorem awake_at_zero_rank_has_branch
    (run : r.IsExecution (network W.toLinks)) {n i}
    (nonempty : W.incident i ≠ [])
    (rankZero : completedLevels W r n i = 0)
    (linked : InitiatesUseCompletedLinks W r n)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep) :
    ∃ p, W.source p = i ∧ HasBranch (r.stateAt n) i p := by
  induction n with
  | zero =>
      have initI : r.stateAt 0 (.inl i) = initial := run.1 (.inl i)
      exact (awake (by simp [initI,initial])).elim
  | succ k ih =>
      have rankZeroK : completedLevels W r k i = 0 :=
        Nat.eq_zero_of_le_zero ((completedLevels_mono W (Nat.le_succ k) i).trans_eq rankZero)
      have linkedK : InitiatesUseCompletedLinks W r k :=
        fun a ak => linked a (ak.trans (Nat.lt_succ_self k))
      by_cases already : (r.stateAt k (.inl i)).phase ≠ .asleep
      · obtain ⟨p,src,br⟩ := ih rankZeroK linkedK already
        exact ⟨p,src,branch_persists run.2 (Nat.le_succ k) br⟩
      · have asleepK : (r.stateAt k (.inl i)).phase = .asleep := not_not.mp already
        cases ev : r.events.get? k with
        | none =>
            have same : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt,ev]
            exact (awake (same ▸ asleepK)).elim
        | some pair =>
            obtain ⟨a,t⟩ := pair
            have post : r.stateAt (k + 1) = t := by simp only [Path.stateAt,ev]
            have part : Participates (process W.toLinks i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
              (run.2 k a t ev).2 (.inl i)
            unfold Participates at part
            split at part
            · exact (awake (post ▸ part.symm ▸ asleepK)).elim
            · cases hLeast : least W.weight (W.incident i) with
              | none =>
                  cases hInc : W.incident i with
                  | nil => exact (nonempty hInc).elim
                  | cons hd tl =>
                      rw [hInc] at hLeast
                      cases hLeast' : least W.weight tl <;> simp [least,hLeast'] at hLeast
              | some p =>
                  have memP : p ∈ W.incident i := (least_spec W.weight hLeast).1
                  have srcP : W.source p = i := (W.incident_exact i p).1 memP
                  have wakeBranch : ∀ s : State Port, s.phase = .asleep →
                      (wake (W.incident i) W.weight s).status p = .branch := by
                    intro s hs
                    simp [wake,hs,hLeast,emit,select,Function.update]
                  cases a with
                  | invoke l x =>
                      cases x
                      obtain ⟨rfl,eff⟩ := part
                      refine ⟨p,srcP,?_⟩
                      unfold HasBranch
                      rw [post,eff]
                      unfold wakeInput
                      by_cases hStop : (r.stateAt k (.inl l)).stopped = true
                      · exfalso
                        rw [post,eff] at awake
                        simp [wakeInput,hStop,asleepK] at awake
                      · simp only [hStop,Bool.false_eq_true,↓reduceIte]
                        exact wakeBranch _ asleepK
                  | respond _ x => exact x.elim
                  | stop _ =>
                      obtain ⟨_,eff⟩ := part
                      exact (awake (by rw [post,eff]; exact asleepK)).elim
                  | receive _ _ =>
                      obtain ⟨_,eff⟩ := part
                      exact (awake (by rw [post,eff]; exact asleepK)).elim
                  | send _ _ =>
                      obtain ⟨_,_,_,_,eff⟩ := part
                      exact (awake (by rw [post,eff]; exact asleepK)).elim
                  | internal l x =>
                      cases x
                      obtain ⟨rfl,_,_,_,_,eff⟩ := part
                      cases hIn : (r.stateAt k (.inl l)).inbox with
                      | nil =>
                          exfalso
                          rw [post,eff] at awake
                          simp [handle,hIn,asleepK] at awake
                      | cons hd tl =>
                          obtain ⟨q,pkt⟩ := hd
                          have headMem : (q,pkt) ∈ (r.stateAt k (.inl l)).inbox :=
                            hIn ▸ List.mem_cons_self ..
                          have quietK := sleeping_quiet_at run k l asleepK
                          have coreNone : (r.stateAt k (.inl l)).core = none :=
                            sleeping_core_invariant.stateAt run k l asleepK
                          cases pkt with
                          | connect lvl =>
                              refine ⟨p,srcP,?_⟩
                              unfold HasBranch
                              rw [post,eff]
                              have brWake : (wake (W.incident l) W.weight
                                  {r.stateAt k (.inl l) with inbox := tl}).status p = .branch :=
                                wakeBranch _ asleepK
                              have wokeNe : (wake (W.incident l) W.weight
                                  {r.stateAt k (.inl l) with inbox := tl}).phase ≠ .asleep := by
                                simp [wake,asleepK,hLeast,emit,select]
                              have wakeIdem : wake (W.incident l) W.weight
                                  (wake (W.incident l) W.weight {r.stateAt k (.inl l) with inbox := tl}) =
                                  wake (W.incident l) W.weight {r.stateAt k (.inl l) with inbox := tl} :=
                                wake_of_awake (W.incident l) W.weight wokeNe
                              have hEq : handle (W.incident l) W.weight (r.stateAt k (.inl l)) =
                                  dispatch (W.incident l) W.weight
                                    (wake (W.incident l) W.weight {r.stateAt k (.inl l) with inbox := tl})
                                    q (.connect lvl) := by
                                simp only [handle,hIn,dispatch,receiveConnect,wakeIdem]
                              rw [hEq]
                              exact (dispatch_keeps_marks (W.incident l) W.weight _ q (.connect lvl)).branch p brWake
                          | test lvl core =>
                              refine ⟨p,srcP,?_⟩
                              unfold HasBranch
                              rw [post,eff]
                              have brWake : (wake (W.incident l) W.weight
                                  {r.stateAt k (.inl l) with inbox := tl}).status p = .branch :=
                                wakeBranch _ asleepK
                              have wokeNe : (wake (W.incident l) W.weight
                                  {r.stateAt k (.inl l) with inbox := tl}).phase ≠ .asleep := by
                                simp [wake,asleepK,hLeast,emit,select]
                              have wakeIdem : wake (W.incident l) W.weight
                                  (wake (W.incident l) W.weight {r.stateAt k (.inl l) with inbox := tl}) =
                                  wake (W.incident l) W.weight {r.stateAt k (.inl l) with inbox := tl} :=
                                wake_of_awake (W.incident l) W.weight wokeNe
                              have hEq : handle (W.incident l) W.weight (r.stateAt k (.inl l)) =
                                  dispatch (W.incident l) W.weight
                                    (wake (W.incident l) W.weight {r.stateAt k (.inl l) with inbox := tl})
                                    q (.test lvl core) := by
                                simp only [handle,hIn,dispatch,receiveTest,wakeIdem]
                              rw [hEq]
                              exact (dispatch_keeps_marks (W.incident l) W.weight _ q (.test lvl core)).branch p brWake
                          | initiate lvl core mode =>
                              exfalso
                              have ownerQ : W.source q = l :=
                                (inbox_packet_has_receive run k headMem).1
                              obtain ⟨d,dk,_,_,_,recv⟩ :=
                                inbox_head_occurrence_has_delivery W.toLinks run hIn
                              obtain ⟨s,sd,_,sent,_⟩ := receive_has_wire_occurrence run recv
                              have sLt : s < k + 1 :=
                                (sd.trans dk).trans (Nat.lt_succ_self k)
                              have adjS := linked s sLt (W.reverse q) lvl core mode _ sent
                              rw [W.target_reverse,ownerQ] at adjS
                              have posS := completedLevels_pos_of_adj adjS.symm
                              have leN := completedLevels_mono (r := r) W sLt.le l
                              omega
                          | accept =>
                              exfalso
                              exact (inbox_reply_receiver_has_core run headMem (Or.inl rfl)) coreNone
                          | reject =>
                              exfalso
                              exact (inbox_reply_receiver_has_core run headMem (Or.inr rfl)) coreNone
                          | report w =>
                              exfalso
                              exact (inbox_report_uses_nonbasic_port run headMem) (quietK.2.2 q)
                          | changeRoot =>
                              exfalso
                              rw [post,eff] at awake
                              simp [handle,hIn,dispatch,followBest,quietK.2.1,asleepK] at awake

/-- Rules out the level-0 quiet minimum-frontier subcase: any awake node `i`
at an aligned state `n` with `InitiatesUseCompletedLinks W r n` whose
completed component has no outgoing `Branch` marks (`unmarked`) and at
least one incident port `e` (`(CompletedJoinGraph W r n).Reachable i (W.source e)`)
must have strictly positive level `0 < (r.stateAt n (.inl i)).level`. -/
theorem quiet_minimum_component_level_positive
    (run : r.IsExecution (network W.toLinks))
    {n i e}
    (aligned : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (linked : InitiatesUseCompletedLinks W r n)
    (unmarked : ¬ ∃ p, (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
      HasBranch (r.stateAt n) (W.source p) p)
    (inside : (CompletedJoinGraph W r n).Reachable i (W.source e)) :
    0 < (r.stateAt n (.inl i)).level := by
  by_contra! hZero
  have levZero : (r.stateAt n (.inl i)).level = 0 := Nat.eq_zero_of_le_zero hZero
  have rankZero : completedLevels W r n i = 0 := aligned.symm.trans levZero
  have srcEq : W.source e = i := eq_of_reachable_of_completedLevels_zero rankZero inside
  have nonempty : W.incident i ≠ [] := by
    intro hNil
    have memE : e ∈ W.incident i := (W.incident_exact i e).2 srcEq
    rw [hNil] at memE
    cases memE
  obtain ⟨p,srcP,brP⟩ := awake_at_zero_rank_has_branch run nonempty rankZero linked awake
  apply unmarked
  refine ⟨p,srcP ▸ Reachable.refl _,?_,srcP ▸ brP⟩
  intro reachTgt
  have tgtEq : W.target p = i := eq_of_reachable_of_completedLevels_zero rankZero reachTgt
  exact W.graph.loopless.irrefl i ((W.adjacent_iff i i).2 ⟨p,srcP,tgtEq⟩)


end DistributedAlgorithms.GHS.Protocol


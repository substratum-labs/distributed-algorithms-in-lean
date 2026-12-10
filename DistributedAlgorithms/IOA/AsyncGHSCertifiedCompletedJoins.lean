import DistributedAlgorithms.IOA.AsyncGHSCompletedLevels
import DistributedAlgorithms.IOA.AsyncGHSPendingFragmentExit

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A fresh completed link needs a minimum exit from the lower-level
fragment, and from both fragments when the logical levels agree. -/
def CompletedJoinCertificate (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (k : Nat) (e : Port) : Prop :=
  let H := CompletedJoinGraph W r k
  let level := completedLevels W r k
  let u := W.source e
  let v := W.target e
  (level u ≤ level v → MinimumFragmentExit W.graph W.edgeWeight H u v) ∧
    (level v ≤ level u → MinimumFragmentExit W.graph W.edgeWeight H v u)

private theorem joinedLevels_swap {V : Type} (H : SimpleGraph V) (levels : V → Nat)
    (u v : V) (next : Nat) :
    joinedLevels H levels v u next = joinedLevels H levels u v next := by
  classical
  funext x
  by_cases member : H.Reachable u x ∨ H.Reachable v x
  · have swapped := (or_comm).mp member
    simp [joinedLevels,member,swapped]
  · have swapped : ¬ (H.Reachable v x ∨ H.Reachable u x) := fun path =>
      member ((or_comm).mp path)
    simp [joinedLevels,member,swapped]

/-- Certificates for all prior first completions replay the actual
completed graph and its logical levels as an abstract fragment history. -/
theorem completed_joins_form_merge_absorb_history (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (n : Nat)
    (certified : ∀ k < n, ∀ e, JoinCompletedAt W.toLinks r e k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r k e) :
    MergeAbsorbHistory W.graph W.edgeWeight (CompletedJoinGraph W r n) (completedLevels W r n) := by
  induction n with
  | zero =>
    have empty : CompletedJoinGraph W r 0 = ⊥ := by
      ext x y
      constructor
      · rintro (⟨_,_,_,k,before,_⟩ | ⟨_,_,_,k,before,_⟩) <;>
          exact (Nat.not_lt_zero k before).elim
      · exact False.elim
    rw [empty,completedLevels]
    exact .initial
  | succ k ih =>
    have previous := ih (fun h hk => certified h (hk.trans (Nat.lt_succ_self k)))
    rcases completed_join_graph_step W (r := r) (n := k) with same | ⟨e,done,fresh,step⟩
    · rw [completedLevels_at_unchanged_graph W same,same]
      exact previous
    · obtain ⟨left,right⟩ := certified k (Nat.lt_succ_self k) e done fresh
      rw [completedLevels_at_fresh_join W done fresh,step]
      unfold joinedLevel
      split
      · rename_i sameLevel
        exact .merge previous sameLevel (left sameLevel.le) (right sameLevel.symm.le)
      · rename_i different
        rcases lt_or_gt_of_ne different with lower | higher
        · rw [max_eq_right lower.le]
          exact .absorb previous lower (left lower.le)
        · rw [max_eq_left higher.le,← joinedLevels_swap,edge_comm]
          exact .absorb previous higher (right higher.le)

/-- A selected minimum that is still pending survives certified first
completions with the same source-fragment level. A merge on a different
edge cannot involve it. An absorption on a different edge can involve it
only as the retaining fragment. -/
theorem pending_minimum_and_level_survive_certified_interval
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {a b x y}
    (ordered : a ≤ b)
    (selected : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) x y)
    (uncompleted : ¬ (CompletedJoinGraph W r b).Adj x y)
    (certified : ∀ k, a ≤ k → k < b → ∀ e, JoinCompletedAt W.toLinks r e k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r k e) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) x y ∧
      completedLevels W r b x = completedLevels W r a x := by
  classical
  induction ordered with
  | refl => exact ⟨selected,rfl⟩
  | @step k ak ih =>
    have oldMissing : ¬ (CompletedJoinGraph W r k).Adj x y :=
      fun edge => uncompleted (completed_join_graph_mono W (Nat.le_succ k) edge)
    obtain ⟨oldMinimum,oldRank⟩ :=
      ih oldMissing (fun j aj jk => certified j aj (jk.trans (Nat.lt_succ_self k)))
    rcases completed_join_graph_step W (r := r) (n := k) with same | ⟨e,done,fresh,step⟩
    · rw [completedLevels_at_unchanged_graph W same,same]
      exact ⟨oldMinimum,oldRank⟩
    · have notSelected : s(x,y) ≠ s(W.source e,W.target e) := by
        intro same
        have edge : (CompletedJoinGraph W r (k+1)).Adj (W.source e) (W.target e) :=
          Or.inl ⟨e,rfl,rfl,k,Nat.lt_succ_self k,done⟩
        rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact uncompleted edge
        · exact uncompleted edge.symm
      obtain ⟨left,right⟩ := certified k ak (Nat.lt_succ_self k) e done fresh
      have nextMinimum : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r (k+1)) x y := by
        rcases le_total (completedLevels W r k (W.source e))
          (completedLevels W r k (W.target e)) with lower | higher
        · rw [step]
          exact (minimum_fragment_exit_persists_or_joins distinct oldMinimum (left lower)).resolve_left
            notSelected
        · rw [step,edge_comm]
          exact (minimum_fragment_exit_persists_or_joins distinct oldMinimum (right higher)).resolve_left
            (fun swapped => notSelected (swapped.trans Sym2.eq_swap))
      refine ⟨nextMinimum,?_⟩
      rw [completedLevels_at_fresh_join W done fresh]
      unfold joinedLevels
      split
      · rename_i member
        rcases member with joined | joined
        · have higher : completedLevels W r k (W.target e) < completedLevels W r k (W.source e) :=
            lt_of_not_ge (fun lower => notSelected
              (equal_minimum_exits_of_same_component distinct oldMinimum (left lower) joined.symm))
          simp only [joinedLevel,ite_eq_right (Nat.ne_of_gt higher),max_eq_left higher.le]
          exact (completedLevels_eq_of_reachable W joined).trans oldRank
        · have higher : completedLevels W r k (W.source e) < completedLevels W r k (W.target e) :=
            lt_of_not_ge (fun lower => notSelected
              ((equal_minimum_exits_of_same_component distinct oldMinimum
                (right lower) joined.symm).trans Sym2.eq_swap))
          simp only [joinedLevel,ite_eq_right (Nat.ne_of_lt higher),max_eq_right higher.le]
          exact (completedLevels_eq_of_reachable W joined).trans oldRank
      · exact oldRank

section Execution

variable [DecidableEq Node]

/-- A physical Connect whose send agrees with a certified selected
minimum and its logical level still gives that minimum and the same
level at every certified pre-completion boundary. -/
theorem pending_connect_retains_certified_exit_and_tag
    (run : r.IsExecution (network W.toLinks)) {a b e tag t}
    (sent : r.events.get? a = some (.send e (.connect tag),t))
    (before : a ≤ b)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (selected : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
      (W.source e) (W.target e))
    (sameLevel : (r.stateAt a (.inl (W.source e))).level = completedLevels W r a (W.source e))
    (fresh : ¬ (CompletedJoinGraph W r b).Adj (W.source e) (W.target e))
    (certified : ∀ k, a ≤ k → k < b → ∀ p, JoinCompletedAt W.toLinks r p k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r k p) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source e) (W.target e) ∧
      completedLevels W r b (W.source e) = tag := by
  obtain ⟨minimum,retained⟩ := pending_minimum_and_level_survive_certified_interval W distinct
    before selected fresh certified
  exact ⟨minimum,retained.trans (sameLevel.symm.trans (sent_connect_advertises_level run sent).symm)⟩

/-- If the absorbed Connect carried a certified minimum and its
fragment level at the exact earlier send, an actual strict absorption
is a certified abstract absorption at its first completion. -/
theorem certify_strict_absorption_of_supported_connect
    (run : r.IsExecution (network W.toLinks)) {e k tag}
    (done : ConnectCompletedAt W.toLinks r (W.target e) (W.reverse e) tag k)
    (lower : tag < (r.stateAt k (.inl (W.target e))).level)
    (receiverBound : (r.stateAt k (.inl (W.target e))).level ≤ completedLevels W r k (W.target e))
    (fresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (supported : ∀ a < k, ∀ t, r.events.get? a = some (.send e (.connect tag),t) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
        (r.stateAt a (.inl (W.source e))).level = completedLevels W r a (W.source e))
    (previous : ∀ j < k, ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p) :
    CompletedJoinCertificate W r k e ∧
      completedLevels W r k (W.source e) < completedLevels W r k (W.target e) := by
  obtain ⟨_,tail,_,head,_⟩ := done
  obtain ⟨_,a,ak,t,sent,_,_⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  rw [W.reverse_reverse] at sent
  obtain ⟨selected,sameLevel⟩ := supported a ak t sent
  obtain ⟨minimum,retained⟩ := pending_connect_retains_certified_exit_and_tag run
    sent ak.le distinct selected sameLevel fresh (fun j _ jk => previous j jk)
  have strictlyLower : completedLevels W r k (W.source e) < completedLevels W r k (W.target e) := by
    rw [retained]
    exact lower.trans_le receiverBound
  exact ⟨⟨fun _ => minimum, fun reverse => (Nat.not_le_of_gt strictlyLower reverse).elim⟩,strictlyLower⟩

/-- A first fresh completion lacking a rank-aware certificate is a
successor announcement, or its exact earlier Connect send lacks a
certified minimum exit or agreement with its source's logical level. -/
theorem first_uncertified_completed_join_has_announcement_or_unsupported_send
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (failure : ∃ j < n, ∃ e, JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      ¬ CompletedJoinCertificate W r j e) :
    ∃ k < n, ∃ e, JoinCompletedAt W.toLinks r e k ∧
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) ∧
      ¬ CompletedJoinCertificate W r k e ∧
      (∀ j < k, ∀ p, JoinCompletedAt W.toLinks r p j →
        ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
        CompletedJoinCertificate W r j p) ∧
      ((∃ level, CoreAnnouncementAt W.toLinks r (W.reverse e) k level) ∨
        ∃ tag a d t u, a < d ∧ d < k ∧
          r.events.get? a = some (.send e (.connect tag),t) ∧
          r.events.get? d = some (.receive e (.connect tag),u) ∧
          WireOccurrenceMatch r e a d ∧
          ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
            (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))) := by
  classical
  let bad := fun k => ∃ e, JoinCompletedAt W.toLinks r e k ∧
    ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) ∧
    ¬ CompletedJoinCertificate W r k e
  obtain ⟨j,jn,badAtJ⟩ := failure
  have existsBad : ∃ k, bad k := ⟨j,badAtJ⟩
  let k := Nat.find existsBad
  have kn := (Nat.find_min' existsBad badAtJ).trans_lt jn
  obtain ⟨e,completed,fresh,missing⟩ := Nat.find_spec existsBad
  have certBefore : ∀ h < k, ∀ p, JoinCompletedAt W.toLinks r p h →
      ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r h p := by
    intro h hk p done new
    by_contra absent
    exact (Nat.not_le_of_lt hk) (Nat.find_min' existsBad (show bad h from ⟨p,done,new,absent⟩))
  refine ⟨k,kn,e,completed,fresh,missing,certBefore,?_⟩
  obtain ⟨tag,v,tail,service,head,done⟩ := completed
  let woken := wake (W.incident (W.target e)) W.weight
    {r.stateAt k (.inl (W.target e)) with inbox := tail}
  by_cases below : tag < woken.level
  · have wakeLevel : woken.level = (r.stateAt k (.inl (W.target e))).level :=
      wake_keeps_level_of_sleep_zero fun asleep => coreless_level_invariant.stateAt run k _
        (sleeping_core_invariant.stateAt run k _ asleep)
    have lower : tag < (r.stateAt k (.inl (W.target e))).level := wakeLevel ▸ below
    obtain ⟨tag',a,d,t,u,rest,labels,ad,dk,sent,received,_,wire,level,front⟩ :=
      JoinCompletedAt.wire_origin run (e := e)
        (show JoinCompletedAt W.toLinks r e k from ⟨tag,v,tail,service,head,done⟩)
    have tagEq : tag = tag' :=
      Packet.connect.inj (Prod.mk.inj (List.cons.inj (head.symm.trans front)).1).2
    rw [← tagEq] at sent received level
    refine Or.inr ⟨tag,a,d,t,u,ad,dk,sent,received,wire,?_⟩
    intro support
    obtain ⟨minimum,retained⟩ := pending_connect_retains_certified_exit_and_tag run sent
      (ad.trans dk).le distinct support.1 (level.symm.trans support.2) fresh
      (fun h _ hk => certBefore h hk)
    have strictlyLower := lower.trans_le (bounded k kn (W.target e))
    rw [← retained] at strictlyLower
    exact missing ⟨fun _ => minimum, fun reverse => (Nat.not_le_of_gt strictlyLower reverse).elim⟩
  · have raw : CoreAnnouncementAt W.toLinks r (W.reverse e) k (woken.level+1) := by
      unfold CoreAnnouncementAt
      rw [W.source_reverse]
      exact ⟨tag,tail,v,service,head,done.resolve_left below,Nat.le_of_not_gt below,rfl⟩
    exact Or.inl ⟨_,raw⟩

end Execution


end DistributedAlgorithms.GHS.Protocol


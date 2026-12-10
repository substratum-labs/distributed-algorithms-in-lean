import DistributedAlgorithms.IOA.AsyncGHSFirstSafetyViolation
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder
import DistributedAlgorithms.IOA.AsyncGHSCoreOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem installed_level_ordered_without_drop {i a b} (ordered : a ≤ b)
    (quiet : ∀ h, a ≤ h → h < b →
      (r.stateAt h (.inl i)).level ≤ (r.stateAt (h+1) (.inl i)).level) :
    (r.stateAt a (.inl i)).level ≤ (r.stateAt b (.inl i)).level := by
  induction ordered with
  | refl => exact le_rfl
  | @step h ah ih =>
    exact (ih (fun k ak kh => quiet k ak (kh.trans (Nat.lt_succ_self _)))).trans
      (quiet h ah (Nat.lt_succ_self _))

/-- For the first premature Initiate, the earlier pending Connect's
tag still equals the logical rank. Under the installed-level upper
bound, its relayed tag arose at a same-level reinstall or the sender
had an actual earlier installed-level drop. The received occurrence is
matched to its physical send, and the no-drop branch retains the Connect
sender's old core, the core immediately before the reinstall, and the
incoming core along with their actual announcement origins. -/
theorem first_premature_initiate_has_same_level_reinstall_or_drop
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n e l f mode t} (sent : r.events.get? n = some (.send e (.initiate l f mode),t))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (old : InitiatesUseCompletedLinks W r n)
    (upper : ∀ j ≤ n, (r.stateAt j (.inl (W.source e))).level ≤ completedLevels W r j (W.source e))
    (supported : ∀ b < n, ∀ p tag t, r.events.get? b = some (.send p (.connect tag),t) →
      ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p) ∧
        tag = completedLevels W r b (W.source p))
    (previous : ∀ j < n, ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p) :
    ∃ b k p connectTag s u tail sentAt deliveredAt v w, b < k ∧ k < n ∧
      r.events.get? b = some (.send e (.connect connectTag),s) ∧
      r.events.get? k = some (.internal (W.source e) (),u) ∧
      (r.stateAt k (.inl (W.source e))).inbox = (p,.initiate l f mode) :: tail ∧
      W.source p = W.source e ∧ W.target p ≠ W.target e ∧
      (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) ∧
      completedLevels W r n (W.source e) = connectTag ∧ l ≤ connectTag ∧
      sentAt < deliveredAt ∧ deliveredAt < k ∧
      r.events.get? sentAt = some (.send (W.reverse p) (.initiate l f mode), v) ∧
      r.events.get? deliveredAt = some (.receive (W.reverse p) (.initiate l f mode), w) ∧
      WireOccurrenceMatch r (W.reverse p) sentAt deliveredAt ∧
      CoreSeedBefore W.toLinks r sentAt l f ∧
      ((∃ j, b ≤ j ∧ j ≤ k ∧
        (r.stateAt (j+1) (.inl (W.source e))).level < (r.stateAt j (.inl (W.source e))).level) ∨
        (l = connectTag ∧ (r.stateAt k (.inl (W.source e))).level = connectTag ∧
          ∃ sendCore oldCore,
            (r.stateAt b (.inl (W.source e))).core = some sendCore ∧
            (r.stateAt k (.inl (W.source e))).core = some oldCore ∧
            CoreSeedBefore W.toLinks r b l sendCore ∧
            CoreSeedBefore W.toLinks r k l oldCore)) := by
  classical
  obtain ⟨k, p, tail, u, b, tag, state, sentAt, deliveredAt, v, w, bk, sentBefore, deliveredBefore,
    kn, owner, distinctTarget, connect, _, incoming, delivered, occurrence, link, install, head⟩ :=
    first_initiate_before_completion_has_pending_connect_and_completed_input W run sent uncompleted old
  have bn := bk.trans kn
  have openAtSend : ¬ (CompletedJoinGraph W r b).Adj (W.source e) (W.target e) :=
    fun edge => uncompleted (completed_join_graph_mono W bn.le edge)
  obtain ⟨chosen,tagAtSend⟩ := supported b bn e tag state connect openAtSend
  have physicalTag := sent_connect_advertises_level run connect
  obtain ⟨_,rank⟩ := pending_connect_retains_certified_exit_and_tag run connect bn.le distinct
    chosen (physicalTag.symm.trans tagAtSend) uncompleted (fun j _ jn => previous j jn)
  have installed : (r.stateAt (k+1) (.inl (W.source e))).level = l := by
    have post : r.stateAt (k+1) = u := by simp only [Path.stateAt,install]
    rw [post,service_head_effect run.2 install head,dispatch_initiate_sets_level]
  have nextBefore : k+1 ≤ n := kn
  have tagUpper : l ≤ tag :=
    installed ▸ ((upper (k+1) nextBefore).trans ((completedLevels_mono W nextBefore _).trans rank.le))
  have seed := sent_initiate_has_seed run incoming
  refine ⟨b, k, p, tag, state, u, tail, sentAt, deliveredAt, v, w, bk, kn, connect,
    install, head, owner, distinctTarget, link, rank, tagUpper, sentBefore, deliveredBefore,
    incoming, delivered, occurrence, seed, ?_⟩
  by_cases drop : ∃ j, b ≤ j ∧ j ≤ k ∧
      (r.stateAt (j+1) (.inl (W.source e))).level < (r.stateAt j (.inl (W.source e))).level
  · exact Or.inl drop
  · have noDrop (j) (bj : b ≤ j) (jk : j < k+1) :
        (r.stateAt j (.inl (W.source e))).level ≤ (r.stateAt (j+1) (.inl (W.source e))).level :=
      Nat.le_of_not_gt (fun bad => drop ⟨j,bj,Nat.le_of_lt_succ jk,bad⟩)
    have toService := installed_level_ordered_without_drop bk.le
      (fun j bj jk => noDrop j bj (jk.trans (Nat.lt_succ_self k)))
    have onService := noDrop k bk.le (Nat.lt_succ_self k)
    rw [installed] at onService
    have oldLe := physicalTag.trans_le toService
    have lTag := le_antisymm tagUpper (oldLe.trans onService)
    have beforeTag := le_antisymm (onService.trans tagUpper) oldLe
    have positive := seed.positive_level_and_edge.1
    have coreAt (j : Nat) (same : (r.stateAt j (.inl (W.source e))).level = l) :
        ∃ c, (r.stateAt j (.inl (W.source e))).core = some c ∧
          CoreSeedBefore W.toLinks r j l c := by
      cases core : (r.stateAt j (.inl (W.source e))).core with
      | none =>
        have zero := (coreless_level_invariant (G := W.toLinks)).stateAt run j _ core
        exact (Nat.ne_of_gt positive (same.symm.trans zero)).elim
      | some c => exact ⟨c, rfl, same ▸ stored_core_has_seed run core⟩
    obtain ⟨sendCore, sendOld, sendSeed⟩ := coreAt b (physicalTag.symm.trans lTag.symm)
    obtain ⟨oldCore, old, oldSeed⟩ := coreAt k (beforeTag.trans lTag.symm)
    exact Or.inr ⟨lTag, beforeTag, sendCore, oldCore, sendOld, old, sendSeed, oldSeed⟩


end DistributedAlgorithms.GHS.Protocol


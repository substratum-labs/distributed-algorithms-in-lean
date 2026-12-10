import DistributedAlgorithms.IOA.AsyncGHSSameLevelSearchingDescent
import DistributedAlgorithms.IOA.AsyncGHSFirstPrematureInitiate

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A first premature `Initiate` send at `n` (under certified prefix
`earlier : ∀ m < n, BoundaryCertificate W r m`, Branch forestness, and
earlier completed-join/Connect certificates) cannot arise from a benign
same-level reinstallation: discharging both `.searching` (via
`aligned_same_level_searching_reinstall_reduces_to_exception`) and
`.settled` (via `different_stored_cores_at_one_completed_rank_require_prior_exception`
and `settled_reinstall_exact_input_has_prior_absorption`) reduces every
premature `Initiate` send to a concrete protocol exception before `n`. -/
theorem first_premature_initiate_reduces_to_protocol_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n e l f mode t}
    (sent : r.events.get? n = some (.send e (.initiate l f mode),t))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ m < n, BoundaryCertificate W r m)
    (upperN : (r.stateAt n (.inl (W.source e))).level ≤ completedLevels W r n (W.source e))
    (supported : ∀ b < n, ∀ p tag s, r.events.get? b = some (.send p (.connect tag),s) →
      ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p) ∧
        tag = completedLevels W r b (W.source p))
    (previous : ∀ j < n, ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p) :
    (∃ d < n, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q0 birth, birth < n ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q0) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q0) cert.tag stage birth) ∨
    (∃ b < n, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ m < n, ∃ core', CoreRankOriginException W r (m+1) core' l) ∨
    (∃ root absorbed, absorbed < n ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
    (∃ m < n, ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage l f last ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) := by
  have old : InitiatesUseCompletedLinks W r n := fun m hm => (earlier m hm).completedInitiate
  have upperAll : ∀ j ≤ n, (r.stateAt j (.inl (W.source e))).level ≤ completedLevels W r j (W.source e) := by
    intro j jn
    rcases jn.eq_or_lt with rfl | lt
    · exact upperN
    · exact (earlier j lt).upper (W.source e)
  obtain ⟨b,k,p,connectTag,_,u,tail,sentAt,_,_,_,_,kLtN,_,kEv,kHead,_,_,_,
      rankN,_,_,_,_,_,_,seed,drop | ⟨rfl,kLev,_,oldCore,_,kCore,_,_⟩⟩ :=
    first_premature_initiate_has_same_level_reinstall_or_drop
      run distinct sent uncompleted old upperAll supported previous
  · obtain ⟨j,_,jk,desc⟩ := drop
    exact Or.inl ⟨j,jk.trans_lt kLtN,W.source e,desc⟩
  · have posL : 0 < l := by
      obtain ⟨jSeed,_,pSeed,_,tagSeed,tailSeed,uSeed,_,_,_,_,succSeed⟩ := seed
      omega
    have rankK : completedLevels W r k (W.source e) = l := by
      have u1 := (earlier k kLtN).upper (W.source e)
      have m1 := completedLevels_mono W (r := r) kLtN.le (W.source e)
      omega
    cases mode with
    | searching =>
        exact aligned_same_level_searching_reinstall_reduces_to_exception
          run distinct onePort forest earlier kLtN posL kEv kHead kLev rankK
    | settled =>
        by_cases sameCore : oldCore = f
        · subst oldCore
          have linkedK : InitiatesUseCompletedLinks W r k :=
            fun a ak => (earlier a (ak.trans kLtN)).completedInitiate
          obtain ⟨_,_,_,_,_,_,root,absorbed,absLtK,absWitness,_⟩ :=
            settled_reinstall_exact_input_has_prior_absorption run kEv kHead kCore linkedK
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,absorbed,absLtK.trans kLtN,absWitness⟩))))
        · have postK : r.stateAt (k+1) = u := by simp only [Path.stateAt,kEv]
          have newLev : (r.stateAt (k+1) (.inl (W.source e))).level = l := by
            rw [postK,service_head_effect run.2 kEv kHead]
            exact dispatch_initiate_sets_level ..
          have newCore : (r.stateAt (k+1) (.inl (W.source e))).core = some f := by
            rw [postK,service_head_effect run.2 kEv kHead]
            simp [dispatch,receiveInitiate]
          have unchanged := congrFun (completedLevels_at_unchanged_graph W
            (completed_graph_unchanged_at_initiate_installation kEv kHead)) (W.source e)
          have rankKSucc : completedLevels W r (k+1) (W.source e) = l := unchanged.trans rankK
          have forestKSucc : (BranchGraph W (r.stateAt (k+1))).IsAcyclic :=
            forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt kLtN))
          have earlierKSucc : ∀ m < k+1, BoundaryCertificate W r m :=
            fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt kLtN))
          rcases different_stored_cores_at_one_completed_rank_require_prior_exception
              run distinct onePort (Nat.le_succ k) le_rfl kCore newCore kLev newLev sameCore
              (SimpleGraph.Reachable.refl (W.source e)) rankKSucc forestKSucc earlierKSucc with
            excOld | excNew
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtN,oldCore,excOld⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtN,f,excNew⟩)))


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSSameWireSearchingSend

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Two strictly ordered physical sends `a1 < a2 < bound` of the same
searching `Initiate(hi, f, .searching)` on port `e` cannot occur while
`completedLevels W r a2 (W.source e) < hi`: both sends would have to
originate from `CoreAnnouncementAt` on `e`, but `initiate_send_drains_its_port`
separates their `CompletedConnect` handlers (`j1 < a1 < j2`), contradicting
`completed_connect_index_unique`. -/
theorem two_same_wire_searching_sends_require_rank_reached
    (run : r.IsExecution (network W.toLinks))
    {e a1 a2 hi f v1 v2}
    (ordered : a1 < a2)
    (sent1 : r.events.get? a1 = some (.send e (.initiate hi f .searching),v1))
    (sent2 : r.events.get? a2 = some (.send e (.initiate hi f .searching),v2))
    (upper1 : (r.stateAt a1 (.inl (W.source e))).level ≤ completedLevels W r a1 (W.source e))
    (upper2 : (r.stateAt a2 (.inl (W.source e))).level ≤ completedLevels W r a2 (W.source e)) :
    hi ≤ completedLevels W r a2 (W.source e) := by
  by_contra! below
  have a2Below : (r.stateAt a2 (.inl (W.source e))).level < hi :=
    lt_of_le_of_lt upper2 below
  have a1Below : (r.stateAt a1 (.inl (W.source e))).level < hi :=
    lt_of_le_of_lt (upper1.trans (completedLevels_mono W ordered.le (W.source e))) below
  obtain ⟨j1,j1LtA1,ann1,_,_⟩ := physical_higher_initiate_has_successor_handler run sent1 a1Below
  obtain ⟨tag1,tail1,u1,j1Ev,j1Head,marked1,_,_⟩ := ann1
  obtain ⟨j2,_,u2,j2Ev,win2,cases2⟩ := sent_initiate_handler_cases_with_branch run sent2
  have a1LtJ2 : a1 < j2 := by
    by_contra! j2LeA1
    have queued := win2 (a1+1) (Nat.lt_succ_of_le j2LeA1) (Nat.succ_le_of_lt ordered)
    have next1 : r.stateAt (a1+1) = v1 := by simp only [Path.stateAt,sent1]
    rw [next1] at queued
    exact initiate_send_drains_its_port run sent1 hi f .searching queued
  rcases cases2 with ⟨eqHi,_⟩ | ⟨tag2,tail2,j2Head,comp2,⟨_,eqHi⟩ | _⟩
  · omega
  · omega
  · have eqJ : j1 = j2 :=
      completed_connect_index_unique run j1Ev j1Head (Or.inr marked1) j2Ev j2Head comp2
    omega

/-- Well-founded induction on `k < bound` eliminating every aligned
positive-level same-level `.searching` reinstallation across the entire
execution: any internal service of `(p, .initiate hi f .searching)` at
`k < bound` when `i` already holds `(r.stateAt k (.inl i)).level = hi =
completedLevels W r k i > 0` reduces unconditionally to a protocol
exception before `bound` (installed-level drop, core-overlap obstruction,
strict Connect absorption, `CoreRankOriginException`, earlier
`SettledAbsorption`, or off-core reciprocal wave). -/
theorem aligned_same_level_searching_reinstall_reduces_to_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {bound}
    (forest : (BranchGraph W (r.stateAt bound)).IsAcyclic)
    (earlier : ∀ m < bound, BoundaryCertificate W r m)
    {k i p hi f u tail}
    (kLtBound : k < bound)
    (pos : 0 < hi)
    (kEvent : r.events.get? k = some (.internal i (),u))
    (kHead : (r.stateAt k (.inl i)).inbox = (p,.initiate hi f .searching) :: tail)
    (sameLev : (r.stateAt k (.inl i)).level = hi)
    (rankEq : completedLevels W r k i = hi) :
    (∃ d < bound, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q0 birth, birth < bound ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q0) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q0) cert.tag stage birth) ∨
    (∃ b < bound, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ m < bound, ∃ core', CoreRankOriginException W r (m+1) core' hi) ∨
    (∃ root absorbed, absorbed < bound ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed hi f)) ∨
    (∃ m < bound, ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage hi f last ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) := by
  induction k using Nat.strong_induction_on generalizing i p u tail with
  | ind k ih =>
      have ownerP : W.source p = i :=
        (inbox_packet_has_receive run k (kHead ▸ List.mem_cons_self ..)).1
      have hasCore : (r.stateAt k (.inl i)).core ≠ none := by
        intro noCore
        have zero := coreless_level_invariant.stateAt run k i noCore
        exact (Nat.not_lt_zero _ (zero ▸ sameLev ▸ pos))
      obtain ⟨prevName,prevCore'⟩ := Option.ne_none_iff_exists.mp hasCore
      have prevCore : (r.stateAt k (.inl i)).core = some prevName := prevCore'.symm
      by_cases sameCore : prevName = f
      · subst prevName
        obtain ⟨j0,_,u0,prevParent,_,rest0,ev0,head0,_⟩ :=
          stored_core_parent_has_initiate run k prevCore
        have ownerPrev : W.source prevParent = i :=
          (inbox_packet_has_receive run j0 (head0 ▸ List.mem_cons_self ..)).1
        have parentAtOwner : (r.stateAt k (.inl (W.source prevParent))).parent = some prevParent := by
          rwa [ownerPrev]
        obtain ⟨prev⟩ := latest_parent_has_precise_initiate run parentAtOwner
        have prevCoreEq : prev.core = f := by
          have c1 := prev.coreAtObservation
          rw [ownerPrev] at c1
          exact Option.some.inj (c1.symm.trans prevCore)
        let j := prev.installation
        have jLtK : j < k := prev.installedBeforeObservation
        have jLtBound : j < bound := jLtK.trans kLtBound
        cases hPrevMode : prev.mode with
        | settled =>
            have sentPrev := prev.sent
            rw [ownerPrev,sameLev,prevCoreEq,hPrevMode] at sentPrev
            have linkedK : InitiatesUseCompletedLinks W r k :=
              fun a ak => (earlier a (ak.trans kLtBound)).completedInitiate
            have chain := sent_settled_initiate_has_chain run prev.sentAt sentPrev rfl
            obtain ⟨root,absorbed,absLtK,absWitness,_⟩ :=
              chain.completed_absorption_origin run (prev.sendBeforeInstallation.trans jLtK) linkedK
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,absorbed,absLtK.trans kLtBound,absWitness⟩))))
        | searching =>
            by_cases samePort : prevParent = p
            · subst samePort
              obtain ⟨uOld,_,_,_,_,oldEv,_⟩ := prev.actual
              rw [ownerPrev] at oldEv
              obtain ⟨_,vOld,oldRecv,_⟩ := inbox_occurrence_label_is_delivery W.toLinks
                (prev.installedHead ▸ List.mem_cons_self ..)
              rw [ownerPrev] at oldRecv
              have oldHeadOcc := prev.installedHead
              rw [ownerPrev] at oldHeadOcc
              obtain ⟨dNew,dNewLtK,labelsNew,vNew,newHeadOcc,newRecv⟩ :=
                inbox_head_occurrence_has_delivery W.toLinks run kHead
              obtain ⟨a2,a2LtD,uA2,sent2,ord2⟩ := receive_has_wire_occurrence run newRecv
              have oldHere : W.target (W.reverse prevParent) = i :=
                (W.target_reverse prevParent).trans ownerPrev
              have delLt : prev.delivery < dNew :=
                ordered_installations_have_ordered_deliveries run jLtK oldEv oldHeadOcc newHeadOcc oldRecv oldHere
              have a1LtA2 : prev.sentAt < a2 :=
                wire_occurrence_send_lt_of_receive_lt delLt oldRecv prev.ordinal ord2
              have a2LtK : a2 < k := a2LtD.trans dNewLtK
              have a2LtBound : a2 < bound := a2LtK.trans kLtBound
              have sent1 := prev.sent
              rw [ownerPrev,sameLev,prevCoreEq,hPrevMode] at sent1
              have rankGe : hi ≤ completedLevels W r a2 (W.source (W.reverse prevParent)) :=
                two_same_wire_searching_sends_require_rank_reached run a1LtA2 sent1 sent2
                  ((earlier prev.sentAt (a1LtA2.trans a2LtBound)).upper _)
                  ((earlier a2 a2LtBound).upper _)
              have linkA2 : (CompletedJoinGraph W r a2).Adj (W.source (W.reverse prevParent)) i := by
                have adj := (earlier a2 a2LtBound).completedInitiate _ _ _ _ _ sent2
                rwa [W.target_reverse,ownerPrev] at adj
              have rankLe : completedLevels W r a2 (W.source (W.reverse prevParent)) ≤ hi := by
                have eq1 := completedLevels_eq_of_reachable W linkA2.reachable
                have m1 := completedLevels_mono W (r := r) a2LtK.le i
                omega
              have rankA2 : completedLevels W r a2 (W.source (W.reverse prevParent)) = hi :=
                le_antisymm rankLe rankGe
              have forestA2 : (BranchGraph W (r.stateAt a2)).IsAcyclic :=
                forest.anti (branch_graph_mono W run.2 a2LtBound.le)
              have earlierA2 : ∀ m < a2, BoundaryCertificate W r m :=
                fun m hm => earlier m (hm.trans a2LtBound)
              rcases two_same_wire_searching_sends_reduces_to_earlier_reinstall_or_exception
                  run distinct onePort a1LtA2 sent1 sent2 rankA2 forestA2 earlierA2 with
                ⟨d,dLt,x,desc⟩ | ⟨q0,birth,_,bLt,cert,stage,stageLt,obs⟩ |
                ⟨b,bLt,q0,_,tag,u',tail',bEv,bHead,bStrict⟩ |
                ⟨j2,j2Lt,exc⟩ | ⟨j2,j2Lt,root,stage,r0,r0LtS,sLtJ2,wNe,jca,notAdj,last,sLtL,lLtJ2,swr,rankOrObs⟩ |
                ⟨j2,_,j2LtA2,q',u2,tail2,_,j2Ev,j2Head,j2Lev⟩
              · exact Or.inl ⟨d,dLt.trans a2LtBound,x,desc⟩
              · exact Or.inr (Or.inl ⟨q0,birth,bLt.trans a2LtBound,cert,stage,stageLt,obs⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨b,bLt.trans a2LtBound,q0,tag,u',tail',bEv,bHead,bStrict⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j2,j2Lt.trans a2LtBound,f,exc⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨j2,j2Lt.trans a2LtBound,root,stage,r0,r0LtS,sLtJ2,wNe,jca,notAdj,last,sLtL,lLtJ2,swr,rankOrObs⟩))))
              · have rankJ2 : completedLevels W r j2 (W.source (W.reverse prevParent)) = hi := by
                  have u1 := (earlier j2 (j2LtA2.trans a2LtBound)).upper (W.source (W.reverse prevParent))
                  have m1 := completedLevels_mono W (r := r) j2LtA2.le (W.source (W.reverse prevParent))
                  omega
                exact ih j2 (j2LtA2.trans a2LtK) (j2LtA2.trans a2LtBound) j2Ev j2Head j2Lev rankJ2
            · obtain ⟨uOld,_,_,_,_,jEvent,_⟩ := prev.actual
              rw [ownerPrev] at jEvent
              have jHead : (r.stateAt j (.inl i)).inbox =
                  (prevParent,.initiate hi f .searching) :: prev.deliveryLabels.map Prod.snd := by
                have ihOcc := prev.installedHead
                rw [ownerPrev,sameLev,prevCoreEq,hPrevMode] at ihOcc
                rw [← inbox_occurrences_erase W.toLinks run i j,ihOcc]
                rfl
              have jSuccLtBound : j + 1 < bound := (Nat.succ_le_of_lt jLtK).trans_lt kLtBound
              have rankJ : completedLevels W r j i = hi := by
                have postJ : (r.stateAt (j+1) (.inl i)).level = hi := by
                  have nxt : r.stateAt (j+1) = uOld := by simp only [Path.stateAt,j,jEvent]
                  rw [nxt,service_head_effect run.2 jEvent jHead]
                  exact dispatch_initiate_sets_level ..
                have u1 := (earlier (j+1) jSuccLtBound).upper i
                have unchanged := congrFun (completedLevels_at_unchanged_graph W
                  (completed_graph_unchanged_at_initiate_installation jEvent jHead)) i
                have u2 := completedLevels_mono W (r := r) jLtK.le i
                change completedLevels W r (j + 1) i = completedLevels W r j i at unchanged
                omega
              have posJ : 0 < completedLevels W r j i := rankJ.symm ▸ pos
              have posK : 0 < completedLevels W r k i := rankEq.symm ▸ pos
              obtain ⟨coreJ,birthJ,logJ⟩ := positive_rank_has_logical_participation_core posJ
              obtain ⟨coreK,birthK,logK⟩ := positive_rank_has_logical_participation_core posK
              have forestJSucc : (BranchGraph W (r.stateAt (j+1))).IsAcyclic :=
                forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt jLtBound))
              have forestKSucc : (BranchGraph W (r.stateAt (k+1))).IsAcyclic :=
                forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt kLtBound))
              have earlierJSucc : ∀ m < j+1, BoundaryCertificate W r m :=
                fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt jLtBound))
              have earlierKSucc : ∀ m < k+1, BoundaryCertificate W r m :=
                fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt kLtBound))
              obtain ⟨_,classJ⟩ := current_rank_initiate_parent_or_protocol_history run distinct onePort
                jEvent jHead logJ rankJ.symm forestJSucc earlierJSucc
              obtain ⟨_,classK⟩ := current_rank_initiate_parent_or_protocol_history run distinct onePort
                kEvent kHead logK rankEq.symm forestKSucc earlierKSucc
              rcases classJ with childJ | coreEdgeJ | excJ | ⟨root,stage,r0,r0LtS,sLtJ,wNe,jca,notAdj,wave,rankOrObs⟩
              · rcases classK with childK | coreEdgeK | excK | ⟨root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,wave,rankOrObs⟩
                · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankEq.trans rankJ.symm)
                  have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
                    forest.anti (branch_graph_mono W run.2 kLtBound.le)
                  obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
                  subst coreK
                  have compForestK : (CompletedJoinGraph W r k).IsAcyclic :=
                    forestK.anti (completed_join_graph_le_branch W run k)
                  have childJAtK := childJ.mono_forest (completed_join_graph_mono W jLtK.le) compForestK
                  have targetEq := (logK.child_roots_and_unique_parent compForestK).2 _ _ _ childJAtK childK
                  exact (samePort (onePort (ownerPrev.trans ownerP.symm) targetEq)).elim
                · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankEq.trans rankJ.symm)
                  have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
                    forest.anti (branch_graph_mono W run.2 kLtBound.le)
                  obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
                  subst coreK
                  have compForestK : (CompletedJoinGraph W r k).IsAcyclic :=
                    forestK.anti (completed_join_graph_le_branch W run k)
                  have childJAtK := childJ.mono_forest (completed_join_graph_mono W jLtK.le) compForestK
                  have iMem : i = W.source coreJ ∨ i = W.target coreJ := by
                    have mem : i ∈ s(W.target p,i) := Sym2.mem_mk_right _ _
                    rw [coreEdgeK] at mem
                    exact Sym2.mem_iff.mp mem
                  have noRoot := (logK.child_roots_and_unique_parent compForestK).1 (W.target prevParent)
                  rcases iMem with rfl | rfl
                  · exact (noRoot.1 childJAtK).elim
                  · exact (noRoot.2 childJAtK).elim
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtBound,f,excK⟩)))
                · rcases wave with ⟨bad,_⟩ | ⟨_,last,sLtL,lLtK,swr⟩
                  · cases bad
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨k,kLtBound,root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,last,sLtL,lLtK,swr,rankOrObs⟩))))
              · rcases classK with childK | coreEdgeK | excK | ⟨root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,wave,rankOrObs⟩
                · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankEq.trans rankJ.symm)
                  have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
                    forest.anti (branch_graph_mono W run.2 kLtBound.le)
                  obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
                  subst coreK
                  have compForestK : (CompletedJoinGraph W r k).IsAcyclic :=
                    forestK.anti (completed_join_graph_le_branch W run k)
                  have iMem : i = W.source coreJ ∨ i = W.target coreJ := by
                    have mem : i ∈ s(W.target prevParent,i) := Sym2.mem_mk_right _ _
                    rw [coreEdgeJ] at mem
                    exact Sym2.mem_iff.mp mem
                  have noRoot := (logK.child_roots_and_unique_parent compForestK).1 (W.target p)
                  rcases iMem with rfl | rfl
                  · exact (noRoot.1 childK).elim
                  · exact (noRoot.2 childK).elim
                · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankEq.trans rankJ.symm)
                  have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
                    forest.anti (branch_graph_mono W run.2 kLtBound.le)
                  obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
                  subst coreK
                  have eqSym : s(W.target prevParent,i) = s(W.target p,i) :=
                    coreEdgeJ.trans coreEdgeK.symm
                  have targetEq : W.target prevParent = W.target p := by
                    rcases Sym2.eq_iff.mp eqSym with ⟨h1,_⟩ | ⟨h1,h2⟩
                    · exact h1
                    · exact h1.trans h2
                  exact (samePort (onePort (ownerPrev.trans ownerP.symm) targetEq)).elim
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtBound,f,excK⟩)))
                · rcases wave with ⟨bad,_⟩ | ⟨_,last,sLtL,lLtK,swr⟩
                  · cases bad
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨k,kLtBound,root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,last,sLtL,lLtK,swr,rankOrObs⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,jLtBound,f,excJ⟩)))
              · rcases wave with ⟨bad,_⟩ | ⟨_,last,sLtL,lLtJ,swr⟩
                · cases bad
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨j,jLtBound,root,stage,r0,r0LtS,sLtJ,wNe,jca,notAdj,last,sLtL,lLtJ,swr,rankOrObs⟩))))
      · have postK : r.stateAt (k+1) = u := by simp only [Path.stateAt,kEvent]
        have newLev : (r.stateAt (k+1) (.inl i)).level = hi := by
          rw [postK,service_head_effect run.2 kEvent kHead]
          exact dispatch_initiate_sets_level ..
        have newCore : (r.stateAt (k+1) (.inl i)).core = some f := by
          rw [postK,service_head_effect run.2 kEvent kHead]
          simp only [dispatch,receiveInitiate,ite_true]
          unfold probe
          split
          · unfold relayReport
            split
            · split <;> rfl
            · rfl
          · rfl
        have unchanged := congrFun (completedLevels_at_unchanged_graph W
          (completed_graph_unchanged_at_initiate_installation kEvent kHead)) i
        have rankKSucc : completedLevels W r (k+1) i = hi := unchanged.trans rankEq
        have forestKSucc : (BranchGraph W (r.stateAt (k+1))).IsAcyclic :=
          forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt kLtBound))
        have earlierKSucc : ∀ m < k+1, BoundaryCertificate W r m :=
          fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt kLtBound))
        rcases different_stored_cores_at_one_completed_rank_require_prior_exception
            run distinct onePort (Nat.le_succ k) le_rfl prevCore newCore sameLev newLev sameCore
            (SimpleGraph.Reachable.refl i) rankKSucc forestKSucc earlierKSucc with
          excPrev | excNew
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtBound,prevName,excPrev⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtBound,f,excNew⟩)))


end DistributedAlgorithms.GHS.Protocol


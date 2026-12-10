import DistributedAlgorithms.IOA.AsyncGHSBasicAcceptQuietTag
import DistributedAlgorithms.IOA.AsyncGHSSettledQuietRejectedBestReduction

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sharpens `same_core_basic_test_classifies_installation` (`AsyncGHSCoreSeedOrder.lean`)
under `ProbeMessageInvariant` (`counts`) and `QuietSettledWaveAt` (`quietBefore`):
via `buffered_basic_accept_tag_preserved_of_quiet_settled_wave`, the
requester-installation arm (`x.testSend ≤ k < j`) is impossible, leaving ONLY
the two peer-installation arms on `G.target p`:
1. `s ≤ k < x.replyService`: peer installs a different core `other ≠ name`, or
2. `x.replyService ≤ k < s`: peer installs `(l, name)` at the exact same level `l`
   while changing core to `some name`. -/
theorem same_core_basic_test_forces_peer_installation_of_quiet_settled_wave
    (run : r.IsExecution (network G))
    {n i p l f t tail} (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (cause : RejectedBestCause (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p (.test l f))
    (noDrop : ∀ k < n, ∀ x : Node,
      (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level)
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (quietBefore : ∀ k < n, QuietSettledWaveAt r k) :
    ∃ name j, j < n ∧ f = some name ∧ ∃ x : AcceptExchange G r j i p,
      ∃ s < n, ∃ v, r.events.get? s = some (.send (G.reverse p) (.test l f), v) ∧
        ((∃ k, s ≤ k ∧ k < x.replyService ∧ ∃ u q level core mode rest,
          core ≠ name ∧ r.events.get? k = some (.internal (G.target p) (), u) ∧
          (r.stateAt k (.inl (G.target p))).inbox = (q, .initiate level core mode) :: rest ∧
          (r.stateAt x.replyService (.inl (G.target p))).core = some core) ∨
        (∃ k, x.replyService ≤ k ∧ k < s ∧ ∃ u q mode rest,
          r.events.get? k = some (.internal (G.target p) (), u) ∧
          (r.stateAt k (.inl (G.target p))).inbox = (q, .initiate l name mode) :: rest ∧
          (r.stateAt k (.inl (G.target p))).core ≠ some name ∧
          (r.stateAt k (.inl (G.target p))).level = l ∧ (u (.inl (G.target p))).level = l)) := by
  obtain ⟨name, j, before, rfl, oldCore, uJ, restJ, _, acceptHead, _, _, window, s, sBefore, v, sent⟩ :=
    same_core_test_of_basic_best_has_accept run event head cause
  have memAcc : (p, Packet.accept) ∈ (r.stateAt j (.inl i)).inbox :=
    acceptHead ▸ List.mem_cons_self ..
  have basicJ : (r.stateAt j (.inl i)).status p = .basic := by
    have hBasicN : (r.stateAt n (.inl i)).status p = .basic := (window n before le_rfl).2.1
    by_contra hNonBasic
    exact nonbasic_persists run.2 before.le hNonBasic hBasicN
  obtain ⟨exchange, _, probeLevel, probeCore⟩ :=
    buffered_basic_accept_tag_preserved_of_quiet_settled_wave run memAcc basicJ
      (fun k hk => counts k (Nat.lt_of_le_of_lt hk before))
      (fun k hk => quietBefore k (Nat.lt_trans hk before))
  refine ⟨name, j, before, rfl, exchange, s, sBefore, v, sent, ?_⟩
  have probeName : exchange.testCore = some name := probeCore.symm.trans oldCore
  let peer := G.target p
  have currentPeer := sent_test_has_current_metadata run sent
  rw [G.source_reverse] at currentPeer
  have wakeCore (state : State Port) :
      (wake (G.incident peer) G.weight state).core = state.core := by
    unfold wake
    split
    · split <;> rfl
    · rfl
  have foreign := exchange.replyForeign
  rw [probeName, wakeCore] at foreign
  have awakeLevel (a : Node) (k : Nat) (rest : List (Port × Packet)) :
      (wake (G.incident a) G.weight {r.stateAt k (.inl a) with inbox := rest}).level =
        (r.stateAt k (.inl a)).level := by
    apply wake_keeps_level_of_sleep_zero
    intro asleep
    exact coreless_level_invariant.stateAt run k a (sleeping_core_invariant.stateAt run k a asleep)
  have replyReady := exchange.replyReady
  rw [awakeLevel] at replyReady
  rcases le_total exchange.replyService s with late | early
  · right
    have ready : l ≤ (r.stateAt n (.inl i)).level := by
      cases cause with
      | test _ _ _ ready _ =>
        exact ready.trans_eq (awakeLevel i n tail)
    have savedLevel := (window n before le_rfl).2.2.2.1
    have lower : l ≤ (r.stateAt exchange.replyService (.inl peer)).level :=
      ready.trans (savedLevel.trans probeLevel).le |>.trans replyReady
    have orderedLevels {a b : Nat} (ordered : a ≤ b) : b ≤ n → ∀ node : Node,
        (r.stateAt a (.inl node)).level ≤ (r.stateAt b (.inl node)).level := by
      induction ordered with
      | refl => exact fun _ _ => le_rfl
      | @step k _ ih =>
        intro limit node
        exact (ih (Nat.le_of_succ_le limit) node).trans
          (noDrop k (Nat.lt_of_succ_le limit) node)
    obtain ⟨k, start, finish, u, q, level, mode, rest, installed, front, previous, _, installedLevel⟩ :=
      enter_core_has_initiate run late (Ne.symm foreign) currentPeer.2
    have beforeStage := orderedLevels start (finish.trans sBefore).le peer
    have beforeSend := orderedLevels finish.le sBefore.le peer
    have post : r.stateAt (k + 1) = u := by simp only [Path.stateAt, installed]
    have postLower := orderedLevels (start.trans (Nat.le_succ k)) (finish.trans sBefore) peer
    have postUpper := orderedLevels (show k + 1 ≤ s from finish) sBefore.le peer
    rw [post] at postLower postUpper
    dsimp only [peer] at lower beforeStage beforeSend postLower postUpper
    have levelBefore : (r.stateAt k (.inl peer)).level = l := by
      dsimp only [peer]; omega
    have levelAfter : (u (.inl peer)).level = l := by
      dsimp only [peer]; omega
    have sameLevel : level = l := installedLevel.symm.trans levelAfter
    rw [sameLevel] at front
    exact ⟨k, start, finish, u, q, mode, rest, installed, front, previous, levelBefore, levelAfter⟩
  · left
    have request : r.events.get? exchange.testSend =
        some (.send p (.test exchange.testLevel (some name)), exchange.afterTestSend) := by
      rw [← probeName]
      exact exchange.testSendEvent
    have positive := (sent_test_has_core_seed run request).positive_level_and_edge.1
    have peerNamed : ∃ other, (r.stateAt exchange.replyService (.inl peer)).core = some other := by
      cases eq : (r.stateAt exchange.replyService (.inl peer)).core with
      | none =>
        have zero := coreless_level_invariant.stateAt run exchange.replyService peer eq
        exact (Nat.not_lt_of_ge (replyReady.trans_eq zero) positive).elim
      | some other => exact ⟨other, rfl⟩
    obtain ⟨other, tag⟩ := peerNamed
    have distinct : other ≠ name := by
      intro same
      exact foreign (same ▸ tag.symm)
    have old : (r.stateAt s (.inl peer)).core ≠ some other := by
      rw [currentPeer.2]
      intro same
      exact distinct (Option.some.inj same).symm
    obtain ⟨k, start, finish, u, q, level, mode, rest, installed, front, _, _, _⟩ :=
      enter_core_has_initiate run early old tag
    exact ⟨k, start, finish, u, q, level, other, mode, rest, distinct, installed, front, tag⟩

/-- Combines `rejected_best_hop_has_accept_and_same_core_test` with
`same_core_basic_test_forces_peer_installation_of_quiet_settled_wave`: under
an acyclic branch forest, completed-link `Initiate`s, `noDrop`,
`ProbeMessageInvariant`, and `QuietSettledWaveAt` before `n`, any rejected saved
`bestHop = some q` at `(n, x)` forces one of the two peer-side core-changing
`Initiate` installations on `W.target q` strictly before `n`. -/
theorem rejected_best_hop_forces_peer_installation_of_quiet_settled_wave
    {W : WeightedLinks Node Port}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (n : Nat) {x q}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (noDrop : ∀ k < n, ∀ y : Node,
      (r.stateAt k (.inl y)).level ≤ (r.stateAt (k + 1) (.inl y)).level)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (quietBefore : ∀ k < n, QuietSettledWaveAt r k)
    (best : (r.stateAt n (.inl x)).bestHop = some q)
    (rejected : (r.stateAt n (.inl x)).status q = .rejected) :
    ∃ k < n, ∃ name j, j < k ∧ ∃ xchg : AcceptExchange W.toLinks r j x q,
      ∃ s < k, ∃ l v, r.events.get? s = some (.send (W.reverse q) (.test l (some name)), v) ∧
        ((∃ m, s ≤ m ∧ m < xchg.replyService ∧ ∃ u p_in level core mode rest,
          core ≠ name ∧ r.events.get? m = some (.internal (W.target q) (), u) ∧
          (r.stateAt m (.inl (W.target q))).inbox = (p_in, .initiate level core mode) :: rest ∧
          (r.stateAt xchg.replyService (.inl (W.target q))).core = some core) ∨
        (∃ m, xchg.replyService ≤ m ∧ m < s ∧ ∃ u p_in mode rest,
          r.events.get? m = some (.internal (W.target q) (), u) ∧
          (r.stateAt m (.inl (W.target q))).inbox = (p_in, .initiate l name mode) :: rest ∧
          (r.stateAt m (.inl (W.target q))).core ≠ some name ∧
          (r.stateAt m (.inl (W.target q))).level = l ∧ (u (.inl (W.target q))).level = l)) := by
  obtain ⟨k, hkn, _, _, l, f, t, tail, _, evK, headK, bestK, basicK, testK, readyK, coreK⟩ :=
    rejected_best_hop_has_accept_and_same_core_test run distinct onePort n forest linked counts best rejected
  have causeK : RejectedBestCause (W.incident x) W.weight
      {r.stateAt k (.inl x) with inbox := tail} q (.test l f) :=
    RejectedBestCause.test bestK basicK testK readyK coreK
  obtain ⟨name, j, hjk, rfl, xchg, s, hsk, v, sentS, hPeer⟩ :=
    same_core_basic_test_forces_peer_installation_of_quiet_settled_wave run evK headK causeK
      (fun m hm => noDrop m (Nat.lt_trans hm hkn))
      (fun m hm => counts m (Nat.lt_trans hm hkn))
      (fun m hm => quietBefore m (Nat.lt_trans hm hkn))
  exact ⟨k, hkn, name, j, hjk, xchg, s, hsk, l, v, sentS, hPeer⟩

end DistributedAlgorithms.GHS.Protocol


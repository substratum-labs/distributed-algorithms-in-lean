import DistributedAlgorithms.IOA.AsyncGHSUnsupportedWinningConnect

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Before the earliest unsupported physical Connect on an uncompleted
link, every other such send has its certificate and every completed join
can be replayed in the abstract history. -/
theorem earliest_unsupported_connect_has_certified_history
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ∃ a < n, ∃ e tag t, r.events.get? a = some (.send e (.connect tag),t) ∧
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) ∧
      ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))) :
    ∃ a < n, (∃ e tag t, r.events.get? a = some (.send e (.connect tag),t) ∧
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) ∧
      ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))) ∧
      (∀ h < a, ∀ e tag t, r.events.get? h = some (.send e (.connect tag),t) →
        ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h)
          (W.source e) (W.target e) ∧ tag = completedLevels W r h (W.source e)) ∧
      (∀ h < a, ∀ e, JoinCompletedAt W.toLinks r e h →
        ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) →
        CompletedJoinCertificate W r h e) ∧
      MergeAbsorbHistory W.graph W.edgeWeight (CompletedJoinGraph W r a) (completedLevels W r a) := by
  classical
  let bad := fun a => ∃ e tag t, r.events.get? a = some (.send e (.connect tag),t) ∧
    ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) ∧
    ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
      (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))
  obtain ⟨b,bn,badAtB⟩ := failure
  have existsBad : ∃ a, bad a := ⟨b,badAtB⟩
  let a := Nat.find existsBad
  have an := (Nat.find_min' existsBad badAtB).trans_lt bn
  have supported {h e tag t} (ha : h < a)
      (sent : r.events.get? h = some (.send e (.connect tag),t))
      (uncompleted : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e)) :
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h)
        (W.source e) (W.target e) ∧ tag = completedLevels W r h (W.source e) := by
    by_contra absent
    exact (Nat.find_min existsBad ha) ⟨e,tag,t,sent,uncompleted,absent⟩
  have earlierCertified : ∀ h < a, ∀ e, JoinCompletedAt W.toLinks r e h →
      ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r h e := by
    intro h ha e complete fresh
    by_contra missing
    have priorForest := forest.anti (branch_graph_mono W run.2 an.le)
    have priorLinked : InitiatesUseCompletedLinks W r a :=
      fun j ja => linked j (ja.trans an)
    obtain ⟨k,ka,q,tag,t,sent,uncompleted,unsupported⟩ :=
      missing_join_certificate_requires_unsupported_connect run distinct onePort
        (fun j ja => bounded j (ja.trans an)) priorForest priorLinked
        ⟨h,ha,e,complete,fresh,missing⟩
    exact unsupported (supported ka sent uncompleted)
  exact ⟨a,an,Nat.find_spec existsBad,(fun _ ha _ _ _ => supported ha),earlierCertified,
    completed_joins_form_merge_absorb_history W a earlierCertified⟩


end DistributedAlgorithms.GHS.Protocol


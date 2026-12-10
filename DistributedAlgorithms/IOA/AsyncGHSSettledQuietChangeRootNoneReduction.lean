import DistributedAlgorithms.IOA.AsyncGHSSettledQuietMasterV3
import DistributedAlgorithms.IOA.AsyncGHSChangeRootComponent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Whenever `(W.reverse p', .changeRoot)` is at the head of `W.target p'`'s
inbox at `j''` while `(r.stateAt j'' (.inl (W.target p'))).bestHop = none`,
tracing the physical `.changeRoot` send via
`sent_changeRoot_candidate_at_next_node` and
`bestWeight_some_has_bestHop_invariant` rules out uninterrupted persistence
of a finite `bestWeight` at `W.target p'`. Thus either:
1. `W.source p'` has an earlier `AcceptExchange` on `p'` (`a0 < j''`), or
2. a finite `Report (some v)` is sent on `W.reverse p'` (whose source is
   `W.target p'`) at `b < j''` and `W.target p'` undergoes an `Initiate`
   installation `k` (`b ≤ k < j''`) before `j''`. -/
theorem changeRoot_service_with_empty_bestHop_has_accept_or_reinstall
    (run : r.IsExecution (network W.toLinks))
    {p' j'' tail''}
    (head : (r.stateAt j'' (.inl (W.target p'))).inbox = (W.reverse p', .changeRoot) :: tail'')
    (bhNone : (r.stateAt j'' (.inl (W.target p'))).bestHop = none) :
    (∃ a0 < j'', Nonempty (AcceptExchange W.toLinks r a0 (W.source p') p')) ∨
    (∃ b < j'', ∃ v u,
      r.events.get? b = some (.send (W.reverse p') (.report (some v)), u) ∧
      ∃ k, b ≤ k ∧ k < j'' ∧ ∃ q, InstallsOn r (W.target p') k q) := by
  have head' : (r.stateAt j'' (.inl (W.source (W.reverse p')))).inbox =
      (W.reverse p', .changeRoot) :: tail'' := by
    rwa [W.source_reverse]
  obtain ⟨d, dLtJ'', _, _, _, recEv⟩ := inbox_head_occurrence_has_delivery W.toLinks run head'
  rw [W.reverse_reverse] at recEv
  obtain ⟨a, aLtD, _, sentA, _⟩ := receive_has_wire_occurrence run recEv
  have aLtJ'' : a < j'' := aLtD.trans dLtJ''
  obtain ⟨j0, j0LtA, accOrRep⟩ := sent_changeRoot_candidate_at_next_node run sentA aLtJ''.le
  rcases accOrRep with ⟨a0, a0LtJ0, acc, _⟩ |
      ⟨b, bLtJ0, v, u, sentRep, _, _, leCand | ⟨k, bk, kj'', w, q, l, f, mode, tailK, evK, headK⟩⟩
  · exact Or.inl ⟨a0, (a0LtJ0.trans j0LtA).trans aLtJ'', acc⟩
  · exfalso
    have bwNe : (r.stateAt j'' (.inl (W.target p'))).bestWeight ≠ none := by
      intro hnone
      rw [hnone] at leCand
      simp [candidateWeight] at leCand
    have hopNe : (r.stateAt j'' (.inl (W.target p'))).bestHop ≠ none :=
      bestWeight_some_has_bestHop_invariant W.toLinks |>.stateAt run j'' (W.target p') bwNe
    exact hopNe bhNone
  · have instK : InstallsOn r (W.target p') k q := ⟨w, l, f, mode, tailK, evK, headK⟩
    exact Or.inr ⟨b, (bLtJ0.trans j0LtA).trans aLtJ'', v, u, sentRep, k, bk, kj'', q, instK⟩


end DistributedAlgorithms.GHS.Protocol


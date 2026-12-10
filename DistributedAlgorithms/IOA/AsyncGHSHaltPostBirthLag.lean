import DistributedAlgorithms.IOA.AsyncGHSHaltNormalizedSpanning

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sharpens the `postBirth` lagged-relay residual of
`HaltReportTrace.aligned_unmarked_halt_spans_or_has_reduced_history`:
when `i` installs `(q, .initiate lo trace.peerInstall.core trace.peerInstall.mode)`
at `k < h` with `q ≠ trace.parent`, `trace.localInstall.epoch` (no installation
at `i` in `[trace.localInstall.installation + 1, h)`) and `trace.localInstall.actual`
(installation on `trace.parent`) unconditionally force
`k < trace.localInstall.installation`. Moreover, either `k` itself is an
installed-level drop at `i` strictly before `h`, or
`(r.stateAt k (.inl i)).level ≤ lo` and `(r.stateAt (k+1) (.inl i)).level = lo`. -/
theorem HaltReportTrace.post_birth_relay_is_pre_local_and_drop_or_lag
    (run : r.IsExecution (network W.toLinks))
    {i h k q u tail} (trace : HaltReportTrace W r i h)
    (kLtH : k < h)
    (qNe : q ≠ trace.parent)
    (kEv : r.events.get? k = some (.internal i (),u))
    (kHead : (r.stateAt k (.inl i)).inbox = (q,.initiate
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
      trace.peerInstall.core trace.peerInstall.mode) :: tail) :
    k < trace.localInstall.installation ∧
      ((∃ d < h, (r.stateAt (d+1) (.inl i)).level < (r.stateAt d (.inl i)).level) ∨
        ((r.stateAt k (.inl i)).level ≤
            (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
          (r.stateAt (k+1) (.inl i)).level =
            (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level)) := by
  have ownerP : W.source trace.parent = i := trace.owner
  have kLtLocal : k < trace.localInstall.installation := by
    by_contra! geLocal
    rcases lt_or_eq_of_le geLocal with gtLocal | eqLocal
    · have noInst := trace.localInstall.epoch k (Nat.succ_le_of_lt gtLocal) kLtH
      rw [ownerP] at noInst
      exact noInst u q _ _ _ tail kEv kHead
    · have actual := trace.localInstall.actual
      rw [ownerP,eqLocal] at actual
      obtain ⟨l',f',m',tail',u',ev',head'⟩ := actual
      have eqInbox := kHead.symm.trans head'
      have eqQ := (Prod.mk.inj (List.cons.inj eqInbox).1).1
      exact qNe eqQ
  let lo := (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
  have postEq : r.stateAt (k+1) = u := by simp only [Path.stateAt,kEv]
  have postLev : (r.stateAt (k+1) (.inl i)).level = lo := by
    rw [postEq,service_head_effect run.2 kEv kHead,dispatch_initiate_sets_level]
  refine ⟨kLtLocal,?_⟩
  by_cases dropAtK : lo < (r.stateAt k (.inl i)).level
  · exact Or.inl ⟨k,kLtH,by simpa only [postLev] using dropAtK⟩
  · exact Or.inr ⟨Nat.le_of_not_gt dropAtK,postLev⟩


end DistributedAlgorithms.GHS.Protocol


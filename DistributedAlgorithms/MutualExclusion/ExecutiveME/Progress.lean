import DistributedAlgorithms.MutualExclusion.ExecutiveME.Waiting
import DistributedAlgorithms.MutualExclusion.ExecutiveME.Quiet
import DistributedAlgorithms.MutualExclusion.ExecutiveME.Pivot

/-! Weak process fairness rules out a grant-free active suffix without a holder. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

private theorem noPortSuffix_of_grant_free (run : r.IsExecution (closed (machine n) U))
    {k : Nat} (noGrant : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∃ m ≥ k, NoPortSuffix r m := by
  obtain ⟨m, hm, free⟩ := PortSuffix.eventually_port_free run noGrant
  refine ⟨m, hm, fun l le a t event => ?_⟩
  obtain ⟨i,op⟩ := a
  cases op <;> simp [isPortLabel]
  case port d a =>
    have h := free l le ⟨i, .port d a⟩ t event
    change (1 : Nat) = 0 at h
    cases h

private theorem no_move_on_constant_tail (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} (portsQuiet : NoPortSuffix r k)
    (stable : ∀ l ≥ k, snapshot (r.stateAt l) = snapshot (r.stateAt k)) :
    ¬ HasControlledMove (snapshot (r.stateAt k)) := by
  intro move
  rcases move with ⟨i,output⟩ | ⟨i,ready,changes⟩
  · obtain ⟨b, ready⟩ : ∃ b, pcAt (r.stateAt k) i = replyPC b := by
      cases output with
      | inl h => exact ⟨.grant, h⟩
      | inr h => exact ⟨.done, h⟩
    obtain ⟨l,le,t,event⟩ := eventually_reply_from_ready run fair ready
    exact portsQuiet l le ⟨i,.port .output b⟩ t event trivial
  · have enabled : ∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i := by
      intro l le
      have thisProc := congrArg (fun s : LocalConfig n => s.proc i) (stable l le)
      rw [enabled_iff_local]
      refine ⟨.access .cell .step, ?_⟩
      change ((snapshot (r.stateAt l)).proc i).pc.rmwReady = true
      rw [thisProc]
      exact ready
    obtain ⟨l,le,op,t,_,event⟩ := fair i k enabled
    have st := run.2 l ⟨i,op⟩ t event
    cases op with
    | port d a => exact portsQuiet l le ⟨i,.port d a⟩ t event trivial
    | internal a => exact nomatch a
    | user a => exact nomatch a
    | access x a =>
      cases x
      cases a
      have accessStep :
          accessOutcome .step ((snapshot (r.stateAt l)).proc i) (snapshot (r.stateAt l)).cell
            ((snapshot t).proc i) (snapshot t).cell := st.1.1.2.1
      have post : snapshot t = snapshot (r.stateAt k) := by
        rw [← stable (l + 1) (le.trans (Nat.le_succ l))]
        simp [Path.stateAt, event]
      rw [post, stable l le] at accessStep
      exact changes accessStep.2.symm

private theorem contradiction_of_active_grant_free (hn : 2 ≤ n)
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r) {k : Nat}
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant)
    (active : ∀ l ≥ k, ∃ i, Active (At r l i))
    (noCrit : ∀ l ≥ k, ∀ i, At r l i ≠ .critical)
 :
    False := by
  obtain ⟨m, hm, quiet⟩ := noPortSuffix_of_grant_free run noGrant
  obtain ⟨stop, stopLe, stable⟩ := closedRun_snapshot_stabilizes hn run
    (fun _ => phase_localSteps) (fun l _ => run.2 l) quiet
  have stopQuiet : NoPortSuffix r stop := fun l le => quiet l (stopLe.trans le)
  apply no_move_on_constant_tail run fair stopQuiet stable
  have aligned := regionAligned_reachable (run.reachable_at stop)
  apply hasControlledMove_localSteps_of_phase hn (fun _ => phase_localSteps) (snapshot_path run stop)
  · obtain ⟨i,h⟩ := active stop (hm.trans stopLe)
    exact ⟨i, (aligned i) ▸ h⟩
  · intro i h
    apply noCrit stop (hm.trans stopLe) i
    exact (aligned i).trans (congrArg PC.region h)

theorem entryProgress_large (hn : 2 ≤ n)
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)

    {k : Nat} (trying : ∃ i, At r k i = .trying)
    (noCrit : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  by_contra none
  have noGrant : ∀ l ≥ k, ¬ Emits r l .grant := fun l le h => none ⟨l,le,h⟩
  obtain ⟨i, wait⟩ := trying
  have unserved : ∀ l ≥ k, ¬ ReplyAt r l i .grant := by
    intro l le ⟨t,event⟩
    exact noGrant l le ⟨i,t,event⟩
  have stays := waiting_persists run wait unserved
  exact contradiction_of_active_grant_free hn run fair noGrant
    (fun l le => ⟨i, .inl (stays l le)⟩) (noCrit_persists_without_grant run noCrit noGrant)

theorem exitService_large (hn : 2 ≤ n)
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
 :
    IndividualService r .done := by
  intro k i exiting
  by_contra none
  have unserved : ∀ l ≥ k, ¬ ReplyAt r l i .done := fun l le h => none ⟨l,le,h⟩
  have stays := waiting_persists run exiting unserved
  have owner : ∀ l ≥ k, (pcAt (r.stateAt l) i).isOwner = true := by
    intro l le
    have region : (pcAt (r.stateAt l) i).region = .exit :=
      (regionAligned_reachable (run.reachable_at l) i).symm.trans (stays l le)
    have notReady : pcAt (r.stateAt l) i ≠ .emitRem := by
      intro ready
      obtain ⟨m, lm, output⟩ := eventually_reply_from_ready run fair (b := .done) ready
      exact unserved m (le.trans lm) output
    cases hp : pcAt (r.stateAt l) i <;> simp [hp, PC.region, PC.isOwner] at region notReady ⊢
  have isExiting : ∀ l ≥ k, (pcAt (r.stateAt l) i).region = .exit :=
    fun l le => (regionAligned_reachable (run.reachable_at l) i).symm.trans (stays l le)
  have noGrants : ∀ l ≥ k, ¬ Emits r l .grant := by
    intro l le ⟨j,t,event⟩
    have st := run.2 l ⟨j,.port .output .grant⟩ t event
    have ready : pcAt (r.stateAt l) j = .emitCrit := st.1.1.1.1
    have same := owner_unique_localSteps (snapshot_path run l) (owner l le)
      (show (pcAt (r.stateAt l) j).isOwner = true by rw [ready]; rfl)
    have impossible := isExiting l le
    rw [same, ready] at impossible
    cases impossible
  have noCrit : ∀ l ≥ k, ∀ j, At r l j ≠ .critical := by
    intro l le j crit
    have region : (pcAt (r.stateAt l) j).region = .critical :=
      (regionAligned_reachable (run.reachable_at l) j).symm.trans crit
    have owns : (pcAt (r.stateAt l) j).isOwner = true := by
      cases hp : pcAt (r.stateAt l) j <;> simp [hp, PC.region, PC.isOwner] at region ⊢
    have same := owner_unique_localSteps (snapshot_path run l) (owner l le) owns
    exact Region.noConfusion ((isExiting l le).symm.trans (same ▸ region))
  exact contradiction_of_active_grant_free hn run fair noGrants
    (fun l le => ⟨i, .inr (stays l le)⟩) noCrit

end DistributedAlgorithms.MutualExclusion.ExecutiveME

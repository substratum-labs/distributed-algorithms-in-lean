import DistributedAlgorithms.IOA.AsyncGHSSettledAncestry
import DistributedAlgorithms.IOA.AsyncGHSCorelessCompletedLinks
import DistributedAlgorithms.IOA.AsyncGHSBranchPromotion

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem wake_preserves_core_and_zero_reportsDue
    {ports : List Port} {w : Port → Nat} {s : State Port} :
    (wake ports w s).core = s.core ∧ (s.reportsDue = 0 → (wake ports w s).reportsDue = 0) := by
  unfold wake
  split
  · split
    · exact ⟨rfl, id⟩
    · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, id⟩

omit [DecidableEq Port] in
private theorem relayReport_preserves_core_and_reportsDue
    {s : State Port} :
    (relayReport s).core = s.core ∧ (relayReport s).reportsDue = s.reportsDue := by
  unfold relayReport
  split
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

omit [DecidableEq Port] in
private theorem probe_preserves_core_and_reportsDue
    {ports : List Port} {w : Port → Nat} {s : State Port} :
    (probe ports w s).core = s.core ∧ (probe ports w s).reportsDue = s.reportsDue := by
  unfold probe
  split
  · exact relayReport_preserves_core_and_reportsDue
  · exact ⟨rfl, rfl⟩

private theorem followBest_preserves_core_and_reportsDue
    {s : State Port} :
    (followBest s).core = s.core ∧ (followBest s).reportsDue = s.reportsDue := by
  unfold followBest
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

private theorem dispatch_coreless_reportsDue_zero
    {ports : List Port} {w : Port → Nat} {s : State Port} {p : Port} {m : Packet}
    (h : s.core = none → s.reportsDue = 0) :
    (dispatch ports w s p m).core = none → (dispatch ports w s p m).reportsDue = 0 := by
  cases m with
  | connect tag =>
    unfold dispatch receiveConnect
    dsimp only
    have hw := wake_preserves_core_and_zero_reportsDue (ports := ports) (w := w) (s := s)
    split
    · cases hc : (wake ports w s).core with
      | none =>
        intro _
        exact hw.2 (h (hw.1.symm.trans hc))
      | some f =>
        intro hnone
        dsimp only at hnone
        by_cases hsp : (wake ports w s).phase = .searching
        · rw [ite_eq_left hsp] at hnone
          change (wake ports w s).core = none at hnone
          rw [hc] at hnone; cases hnone
        · rw [ite_eq_right hsp] at hnone
          change (wake ports w s).core = none at hnone
          rw [hc] at hnone; cases hnone
    · split
      · intro hnone
        exact hw.2 (h (hw.1.symm.trans hnone))
      · intro hnone
        exact hw.2 (h (hw.1.symm.trans hnone))
  | initiate l f mode =>
    unfold dispatch receiveInitiate
    dsimp only
    split
    · intro hnone
      rw [probe_preserves_core_and_reportsDue.1] at hnone
      cases hnone
    · intro hnone
      cases hnone
  | test l f =>
    unfold dispatch receiveTest
    dsimp only
    have hw := wake_preserves_core_and_zero_reportsDue (ports := ports) (w := w) (s := s)
    split
    · intro hnone
      exact hw.2 (h (hw.1.symm.trans hnone))
    · split
      · intro hnone
        exact hw.2 (h (hw.1.symm.trans hnone))
      · intro hnone
        have hr : (rejectBasic (wake ports w s) p).core = (wake ports w s).core ∧
            (rejectBasic (wake ports w s) p).reportsDue = (wake ports w s).reportsDue := by
          unfold rejectBasic; split <;> exact ⟨rfl, rfl⟩
        by_cases htst : (wake ports w s).testing = some p
        · rw [ite_eq_left htst] at hnone ⊢
          have hp := probe_preserves_core_and_reportsDue (ports := ports) (w := w)
            (s := rejectBasic (wake ports w s) p)
          rw [hp.2, hr.2]
          exact hw.2 (h (hw.1.symm.trans (hr.1.symm.trans (hp.1.symm.trans hnone))))
        · rw [ite_eq_right htst] at hnone ⊢
          change (rejectBasic (wake ports w s) p).reportsDue = 0
          rw [hr.2]
          exact hw.2 (h (hw.1.symm.trans (hr.1.symm.trans hnone)))
  | accept =>
    unfold dispatch
    dsimp only
    intro hnone
    have hr := relayReport_preserves_core_and_reportsDue
      (s := updateBest {s with testing := none} p (some (w p)))
    rw [hr.2]
    have hcore : s.core = none := by
      rw [hr.1] at hnone
      unfold updateBest at hnone
      split at hnone <;> exact hnone
    have hupd : (updateBest {s with testing := none} p (some (w p))).reportsDue = s.reportsDue := by
      unfold updateBest; split <;> rfl
    rw [hupd]
    exact h hcore
  | reject =>
    unfold dispatch
    dsimp only
    intro hnone
    have hr : (rejectBasic s p).core = s.core ∧ (rejectBasic s p).reportsDue = s.reportsDue := by
      unfold rejectBasic; split <;> exact ⟨rfl, rfl⟩
    have hp := probe_preserves_core_and_reportsDue (ports := ports) (w := w) (s := rejectBasic s p)
    rw [hp.2, hr.2]
    exact h (hr.1.symm.trans (hp.1.symm.trans hnone))
  | report v =>
    unfold dispatch receiveReport
    dsimp only
    split
    · intro hnone
      have hr := relayReport_preserves_core_and_reportsDue
        (s := updateBest {s with reportsDue := s.reportsDue - 1} p v)
      rw [hr.2]
      have hcore : s.core = none := by
        rw [hr.1] at hnone
        unfold updateBest at hnone
        split at hnone <;> exact hnone
      have hupd : (updateBest {s with reportsDue := s.reportsDue - 1} p v).reportsDue = s.reportsDue - 1 := by
        unfold updateBest; split <;> rfl
      rw [hupd, h hcore]
    · split
      · exact h
      · split
        · intro hnone
          have hf := followBest_preserves_core_and_reportsDue (s := s)
          rw [hf.2]
          exact h (hf.1.symm.trans hnone)
        · split
          · exact h
          · exact h
  | changeRoot =>
    unfold dispatch
    dsimp only
    intro hnone
    have hf := followBest_preserves_core_and_reportsDue (s := s)
    rw [hf.2]
    exact h (hf.1.symm.trans hnone)

/-- Unconditional network invariant: every coreless process (`core = none`) has
`reportsDue = 0`. -/
theorem coreless_reports_due_zero :
    (network G).IsInvariant (fun s => ∀ i, (s (.inl i)).core = none → (s (.inl i)).reportsDue = 0) := by
  apply Automaton.isInvariant_of_step
  · intro s start i _
    have hinit : s (.inl i) = initial := start (.inl i)
    rw [hinit]
    rfl
  · intro s a t _ ih step i
    have part := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]; exact ih i
    · have actual : localStep G i (s (.inl i)) a (t (.inl i)) := by
        simpa [endpoints, process, PointToPoint.family, PointToPoint.role, PointToPoint.control] using part
      cases a with
      | invoke j _ =>
        obtain ⟨rfl, hEq⟩ := actual
        rw [hEq]
        unfold wakeInput
        cases hst : (s (.inl j)).stopped
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hnone
          have hw := wake_preserves_core_and_zero_reportsDue (ports := G.incident j) (w := G.weight) (s := s (.inl j))
          exact hw.2 (ih j (hw.1.symm.trans hnone))
        · simp only [↓reduceIte]
          exact ih j
      | stop j =>
        obtain ⟨rfl, hEq⟩ := actual
        rw [hEq]; exact ih j
      | send p m =>
        obtain ⟨_, _, _, _, hEq⟩ := actual
        rw [hEq]; exact ih i
      | receive p m =>
        obtain ⟨_, hEq⟩ := actual
        rw [hEq]; exact ih i
      | internal j _ =>
        obtain ⟨rfl, _, _, hIn, _, hEq⟩ := actual
        rw [hEq]
        cases hbox : (s (.inl j)).inbox with
        | nil => exact (hIn hbox).elim
        | cons hd tl =>
          obtain ⟨p, m⟩ := hd
          unfold handle
          rw [hbox]
          dsimp only
          exact dispatch_coreless_reportsDue_zero (ih j)
      | respond _ x => exact nomatch x

/-- Every process at `level = 0` is coreless (`core = none`). -/
theorem level_zero_is_coreless
    (run : r.IsExecution (network G)) (n : Nat) (i : Node)
    (lev0 : (r.stateAt n (.inl i)).level = 0) :
    (r.stateAt n (.inl i)).core = none := by
  cases hc : (r.stateAt n (.inl i)).core with
  | none => rfl
  | some f =>
    have seed := stored_core_has_seed run hc
    have hpos := seed.positive_level_and_edge.1
    omega

/-- Every coreless process is quiet (`testing = none ∧ reportsDue = 0`). -/
theorem coreless_quiet_at
    (run : r.IsExecution (network G)) (n : Nat) (i : Node)
    (empty : (r.stateAt n (.inl i)).core = none) :
    (r.stateAt n (.inl i)).testing = none ∧ (r.stateAt n (.inl i)).reportsDue = 0 :=
  ⟨coreless_slot_empty run n i empty, coreless_reports_due_zero.stateAt run n i empty⟩

/-- Every level-0 process is quiet (`core = none ∧ testing = none ∧ reportsDue = 0`). -/
theorem level_zero_quiet_at
    (run : r.IsExecution (network G)) (n : Nat) (i : Node)
    (lev0 : (r.stateAt n (.inl i)).level = 0) :
    (r.stateAt n (.inl i)).core = none ∧
    (r.stateAt n (.inl i)).testing = none ∧
    (r.stateAt n (.inl i)).reportsDue = 0 := by
  have hc := level_zero_is_coreless run n i lev0
  exact ⟨hc, coreless_quiet_at run n i hc⟩

/-- For any `SettledAbsorption` with `incomingLevel = 0`, the absorbed sender
`G.target root` at `abs.connectSend` is coreless and quiet
(`core = none`, `testing = none`, `reportsDue = 0`) and has `G.reverse root` as
its unique `Branch` port. -/
theorem settled_absorption_zero_incoming_sender_quiet
    (run : r.IsExecution (network G)) {root stage l f}
    (abs : SettledAbsorption G r root stage l f)
    (zero : abs.incomingLevel = 0) :
    (r.stateAt abs.connectSend (.inl (G.target root))).core = none ∧
    (r.stateAt abs.connectSend (.inl (G.target root))).testing = none ∧
    (r.stateAt abs.connectSend (.inl (G.target root))).reportsDue = 0 ∧
    (∀ q, HasBranch (r.stateAt abs.connectSend) (G.target root) q → q = G.reverse root) := by
  have hLev0 : (r.stateAt abs.connectSend (.inl (G.target root))).level = 0 := by
    rw [abs.connectSenderLevel, zero]
  obtain ⟨hCore, hTest, hDue⟩ := level_zero_quiet_at run abs.connectSend (G.target root) hLev0
  refine ⟨hCore, hTest, hDue, fun q hbr => ?_⟩
  have h1 := coreless_branch_is_wake_choice run hCore hbr
  have h2 := coreless_branch_is_wake_choice run hCore abs.connectSenderBranch
  exact Option.some.inj (h1.symm.trans h2)

end DistributedAlgorithms.GHS.Protocol


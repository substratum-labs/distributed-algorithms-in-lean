import DistributedAlgorithms.MutualExclusion.ExecutiveME.Closed

/-! Cyclic user regions and the eventual grant or done of a ready Executive process. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

theorem closedRun_persists (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {P : Config U → Prop} (initial : P (r.stateAt k))
    (step : ∀ l ≥ k, P (r.stateAt l) →
      ∀ a t, r.events.get? l = some (a,t) →
        (closed (machine n) U).step (r.stateAt l) a t → P t) :
    ∀ l ≥ k, P (r.stateAt l) := by
  intro l le
  induction le with
  | refl => exact initial
  | @step l le ih =>
    cases event : r.events.get? l with
    | none => simpa [Path.stateAt, event] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      simpa [Path.stateAt, event] using step l le ih a t event (run.2 l a t event)

theorem waiting_persists (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n} {b : Reply} (initial : At r k i = b.source)
    (unserved : ∀ l ≥ k, ¬ ReplyAt r l i b) :
    ∀ l ≥ k, At r l i = b.source := by
  apply closedRun_persists (P := fun s => regionAt U s i = b.source) run initial
  intro l le prior a t event st
  obtain ⟨j, op⟩ := a
  by_cases actor : j = i
  · subst j
    cases op with
    | port d kind =>
      cases d with
      | input =>
        have user : regionAt U (r.stateAt l) i = kind.source := (U.sends st.2.1).1
        cases b <;> cases kind <;> cases prior.symm.trans user
      | output =>
        by_cases reply : kind = b
        · subst kind
          exact (unserved l le ⟨t,event⟩).elim
        · have legal := wellFormed (run.reachable_at l) st
          have same : kind.source = b.source := legal.symm.trans prior
          cases b <;> cases kind <;> first | exact (reply rfl).elim | cases same
    | access x a =>
      have same : regionAt U t i = regionAt U (r.stateAt l) i := congrArg U.region st.2.1
      exact same.trans prior
    | internal a => exact nomatch a
    | user a => exact nomatch a
  · exact (congrArg U.region (st.2.2 i (Ne.symm actor))).trans prior

theorem noCrit_persists_without_grant (run : r.IsExecution (closed (machine n) U))
    {k : Nat} (initial : ∀ i, At r k i ≠ .critical)
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∀ l ≥ k, ∀ i, At r l i ≠ .critical := by
  apply closedRun_persists (P := fun s => ∀ i, regionAt U s i ≠ .critical) run initial
  intro l le prior a t event st i
  obtain ⟨j, op⟩ := a
  by_cases actor : j = i
  · subst j
    cases op with
    | port d b =>
      cases d with
      | input =>
        have user : regionAt U t i = b.target := (U.sends st.2.1).2
        cases b <;> rw [user] <;> decide
      | output =>
        cases b with
        | grant => exact (noGrant l le ⟨i,t,event⟩).elim
        | done =>
          have user : regionAt U t i = Reply.done.target := U.receives st.2.1
          rw [user]
          decide
    | access x a =>
      have same : regionAt U t i = regionAt U (r.stateAt l) i := congrArg U.region st.2.1
      rw [same]
      exact prior i
    | internal a => exact nomatch a
    | user a => exact nomatch a
  · have same : regionAt U t i = regionAt U (r.stateAt l) i :=
      congrArg U.region (st.2.2 i (Ne.symm actor))
    rw [same]
    exact prior i

def replyPC : Reply → PC
  | .grant => .emitCrit
  | .done => .emitRem

theorem eventually_reply_from_ready (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n} {b : Reply}
    (ready : pcAt (r.stateAt k) i = replyPC b) :
    ∃ l ≥ k, ReplyAt r l i b := by
  by_contra noReply
  have noReplyAt : ∀ l ≥ k, ¬ ReplyAt r l i b := fun l le he => noReply ⟨l,le,he⟩
  have stable : ∀ l ≥ k, pcAt (r.stateAt l) i = replyPC b := by
    apply closedRun_persists (P := fun s => pcAt s i = replyPC b) run ready
    intro l le prior a t event st
    obtain ⟨j, op⟩ := a
    by_cases actor : j = i
    · subst j
      cases op with
      | port d kind =>
        have port := st.1.1.1
        cases d with
        | input =>
          change portStep (d := .input) kind (procAt (r.stateAt l) i) (procAt t i) at port
          cases kind <;> cases b <;>
            simp only [replyPC] at prior ⊢ <;>
            simp [portStep, prior] at port <;>
            exact (congrArg ProcState.pc port).trans prior
        | output =>
          change portStep (d := .output) kind (procAt (r.stateAt l) i) (procAt t i) at port
          cases b <;> cases kind <;> first
            | exact (noReplyAt l le ⟨t,event⟩).elim
            | cases prior.symm.trans port.1
      | access x a =>
        cases x
        cases a
        have hr : (pcAt (r.stateAt l) i).rmwReady = true := st.1.1.1
        cases b <;> simp [prior, replyPC, PC.rmwReady] at hr
      | internal a => exact nomatch a
      | user a => exact nomatch a
    · have peer : pcAt t i = pcAt (r.stateAt l) i := congrArg ProcState.pc (st.1.2 i (Ne.symm actor))
      exact peer.trans prior
  have enabled : ∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i := by
    intro l le
    apply enabled_iff_active.mpr
    rw [stable l le]
    cases b <;> simp [replyPC, PC.region, Active]
  obtain ⟨l, le, op, t, owned, event⟩ := fair i k enabled
  have st := run.2 l ⟨i,op⟩ t event
  have pc := stable l le
  cases op with
  | port d reply =>
    cases d with
    | input => simp [processOp] at owned
    | output =>
      have port : portStep (d := .output) reply (procAt (r.stateAt l) i) (procAt t i) := st.1.1.1
      cases b <;> cases reply <;> first
        | exact noReply ⟨l, le, t, event⟩
        | cases pc.symm.trans port.1
  | access x op =>
    cases x
    cases op
    have hr : (pcAt (r.stateAt l) i).rmwReady = true := st.1.1.1
    cases b <;> simp [pc, replyPC, PC.rmwReady] at hr
  | internal a => exact nomatch a
  | user a => exact nomatch a

end DistributedAlgorithms.MutualExclusion.ExecutiveME

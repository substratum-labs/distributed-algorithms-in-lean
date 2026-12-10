import DistributedAlgorithms.IOA.AsyncLayeredBFSControlSupport

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def returnTag (h : Nat) : Frame → Bool
  | .done j _ => decide (j = h)
  | _ => false

private def queuedReturns (e : Edge) (h : Nat) (s : Local Edge) : Nat :=
  (s.pending e).countP (returnTag h)

private theorem append_returns (s : Local Edge) (e d : Edge) (m : Frame) (h : Nat) :
    queuedReturns e h (appendOn s d m) =
      queuedReturns e h s + (if d = e ∧ returnTag h m = true then 1 else 0) := by
  by_cases same : e = d
  · subst d
    cases mark : returnTag h m <;> simp [queuedReturns,appendOn,List.countP_append,mark]
  · simp [queuedReturns,appendOn,Function.update_of_ne same,Ne.symm same]

private theorem start_preserves_returns (s : Local Edge) (i : Node) (e : Edge) (h k : Nat) :
    queuedReturns e h (startLayer G i k s) = queuedReturns e h s := by
  unfold startLayer
  split <;> simp only [queuedReturns] <;> split <;> simp [returnTag,List.countP_append]

omit [DecidableEq Edge] in
private theorem finish_preserves_returns (s : Local Edge) (i : Node) (e : Edge) (h : Nat) :
    queuedReturns e h (finishNotify G i s) = queuedReturns e h s := by
  unfold finishNotify
  simp only [queuedReturns]
  split <;> simp [returnTag,List.countP_append]

private noncomputable def indicator (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

private theorem local_returns_step {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root (G.source e) s a t) (h : Nat) :
    queuedReturns e h t + sentOn e (returnTag h) a ≤
      queuedReturns e h s + indicator (a = .internal (G.source e) .complete ∧ s.mode = .active h) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := step
    exact Nat.le_add_right _ _
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := step
    exact Nat.le_add_right _ _
  | send d m =>
    obtain ⟨_,_,tail,pending,rfl⟩ := step
    by_cases same : e = d
    · subst d
      cases mark : returnTag h m <;> simp [queuedReturns,sentOn,pending,mark]
    · simp [queuedReturns,sentOn,Function.update_of_ne same,Ne.symm same]
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,j,_,rfl⟩ := step
      rw [start_preserves_returns]
      exact Nat.le_add_right _ _
    | complete =>
      obtain ⟨rfl,_,_,j,active,close⟩ := step
      unfold closeLayer at close
      split at close
      · split at close
        · subst t
          exact Nat.le_add_right _ _
        · subst t
          rw [finish_preserves_returns]
          exact Nat.le_add_right _ _
      · obtain ⟨d,_,rfl⟩ := close
        rw [append_returns]
        simp only [sentOn,Nat.add_zero,returnTag,decide_eq_true_eq,indicator, true_and,active,Mode.active.injEq]
        by_cases matchTag : j = h
        · simp [matchTag,queuedReturns]; split <;> decide
        · simp [matchTag,queuedReturns]
  | receive d m =>
    obtain ⟨_,rfl⟩ := step
    unfold receiveFrame
    split
    · exact Nat.le_add_right _ _
    · cases m <;> simp only [handleFrame]
      case phase j =>
        unfold phaseReceived
        split
        · rw [start_preserves_returns]
          exact Nat.le_add_right _ _
        · exact Nat.le_add_right _ _
      case search j =>
        unfold searchReceived
        split <;> rw [append_returns] <;> simp [queuedReturns,returnTag,sentOn]
      case answer j found => simp only [answerReceived]; split <;> exact Nat.le_add_right _ _
      case done j found => simp only [doneReceived]; split <;> exact Nat.le_add_right _ _
      case finished =>
        split
        · rw [finish_preserves_returns]
          exact Nat.le_add_right _ _
        · exact Nat.le_add_right _ _

private noncomputable def phaseCompletions (r : Path (Config Node Edge) (Act Node Edge))
    (i : Node) (h k : Nat) : Finset Nat := by
  classical
  exact (Finset.range k).filter fun j => CompletedAt r i h j

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem phaseCompletions_succ (i : Node) (h k : Nat) :
    (phaseCompletions r i h (k+1)).card = (phaseCompletions r i h k).card +
      indicator (CompletedAt r i h k) := by
  classical
  by_cases completed : CompletedAt r i h k
  · have insertEq : phaseCompletions r i h (k+1) = insert k (phaseCompletions r i h k) := by
      ext j
      simp only [phaseCompletions,Finset.range_add_one,Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨same | prior,done⟩
        · exact Or.inl same
        · exact Or.inr ⟨prior,done⟩
      · rintro (rfl | ⟨prior,done⟩)
        · exact ⟨Or.inl rfl,completed⟩
        · exact ⟨Or.inr prior,done⟩
    rw [insertEq,Finset.card_insert_of_notMem (by simp [phaseCompletions])]
    simp [indicator,completed]
  · have same : phaseCompletions r i h (k+1) = phaseCompletions r i h k := by
      ext j
      simp only [phaseCompletions,Finset.range_add_one,Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨rfl | prior,done⟩
        · exact (completed done).elim
        · exact ⟨prior,done⟩
      · rintro ⟨prior,done⟩
        exact ⟨Or.inr prior,done⟩
    simp [same,indicator,completed]

private theorem return_credit_balance (run : r.IsExecution (network G root))
    (e : Edge) (h k : Nat) :
    queuedReturns e h (node (r.stateAt k) (G.source e)) + occurrences r (sentOn e (returnTag h)) k ≤
      (phaseCompletions r (G.source e) h k).card := by
  classical
  induction k with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    simp [initial,start,occurrences,queuedReturns,phaseCompletions]
  | succ k ih =>
    rw [phaseCompletions_succ]
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      have noCompletion : ¬ CompletedAt r (G.source e) h k := by
        rintro ⟨_,t,event⟩
        rw [hit] at event
        cases event
      simpa [same,occurrences,hit,indicator,noCompletion] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      simp only [occurrences,hit]
      by_cases here : actor G a = G.source e
      · have nodeMove := actor_step step
        rw [here] at nodeMove
        have capacity := local_returns_step nodeMove h
        have iffCompletion :
            (a = .internal (G.source e) .complete ∧ (node (r.stateAt k) (G.source e)).mode = .active h) ↔
              CompletedAt r (G.source e) h k := by
          constructor
          · rintro ⟨rfl,active⟩
            exact ⟨active,t,hit⟩
          · rintro ⟨active,u,occurs⟩
            exact ⟨congrArg Prod.fst (Option.some.inj (hit.symm.trans occurs)),active⟩
        rw [iffCompletion] at capacity
        omega
      · have noSend : sentOn e (returnTag h) a = 0 := by
          cases a <;> simp [sentOn]
          case send d m => intro same; exact (here (congrArg G.source same)).elim
        rw [other_endpoint step here,noSend,Nat.add_zero]
        omega

/-- A given sender can complete each active phase once, so a directed port
carries at most one actual convergecast return with that phase's tag. -/
theorem return_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (h k : Nat) :
    occurrences r (sentOn e (returnTag h)) k ≤ 1 := by
  classical
  have budget := return_credit_balance run e h k
  have atMost : (phaseCompletions r (G.source e) h k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a inA b inB
    have first := (Finset.mem_filter.mp inA).2
    have second := (Finset.mem_filter.mp inB).2
    have noEarlier {a b : Nat} (lt : a < b) (left : CompletedAt r (G.source e) h a)
        (right : CompletedAt r (G.source e) h b) : False :=
      phase_complete_deactivates run left
        (active_between run left.1 right.1 (Nat.le_succ _) lt)
    rcases lt_trichotomy a b with early | same | late
    · exact (noEarlier early first second).elim
    · exact same
    · exact (noEarlier late second first).elim
  omega

end DistributedAlgorithms.LayeredBFS

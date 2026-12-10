import DistributedAlgorithms.IOA.AsyncLayeredBFSChildren

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def PhaseTrigger (i : Node) (h : Nat) (s : Local Edge) (a : Act Node Edge) : Prop :=
  (a = .internal i .begin ∧ i = root) ∨
    ∃ d, a = .receive d (.phase h) ∧ s.parent = some d ∧
      ∃ depth ≤ h, s.depth = some depth

private theorem local_activation {i : Node} {h : Nat} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t)
    (before : s.mode ≠ .active h) (after : t.mode = .active h) :
    t = startLayer G i h s ∧ PhaseTrigger (root := root) i h s a := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact (before after).elim
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact (before after).elim
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact (before after).elim
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨rfl,atRoot,_,j,_,rfl⟩ := move
      have same : j = h := by unfold startLayer at after; split at after <;> cases after <;> rfl
      subst j
      exact ⟨rfl,Or.inl ⟨rfl,atRoot⟩⟩
    | complete =>
      obtain ⟨_,_,_,_,_,closes⟩ := move
      unfold closeLayer at closes
      split at closes
      · split at closes <;> subst t <;> cases after
      · obtain ⟨_,_,rfl⟩ := closes
        cases after
  | receive d m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at after ⊢
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped] at after
      exact (before after).elim
    · rw [ite_eq_right stopped] at after ⊢
      cases m <;> simp only [handleFrame] at after ⊢
      case phase j =>
        unfold phaseReceived at after ⊢
        split at after
        · rename_i guard
          rw [ite_eq_left guard]
          have same : j = h := by unfold startLayer at after; split at after <;> cases after <;> rfl
          subst j
          have ready := guard.2.2.1
          have within : ∃ depth ≤ h, s.depth = some depth := by
            cases known : s.depth with
            | none => simp [known] at ready
            | some depth => exact ⟨depth,by simpa [known] using ready,rfl⟩
          exact ⟨rfl,Or.inr ⟨d,rfl,guard.2.1,within⟩⟩
        · exact (before after).elim
      case search j => unfold searchReceived at after; split at after <;> exact (before after).elim
      case answer j found => simp only [answerReceived] at after; split at after <;> exact (before after).elim
      case done j found => simp only [doneReceived] at after; split at after <;> exact (before after).elim
      case finished =>
        split at after
        · cases after
        · exact (before after).elim

/-- An active local phase has an actual prior triggering event and the
state at entry is the transition's own startLayer state. -/
theorem active_has_activation (run : r.IsExecution (network G root))
    {b : Nat} {i : Node} {h : Nat} (active : (node (r.stateAt b) i).mode = .active h) :
    ∃ j < b, ∃ a t, r.events.get? j = some (a,t) ∧
      node (r.stateAt (j+1)) i = startLayer G i h (node (r.stateAt j) i) ∧
      PhaseTrigger (root := root) i h (node (r.stateAt j) i) a := by
  induction b with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init] at active
    by_cases same : i = root <;> simp [start,same] at active
  | succ b ih =>
    by_cases prior : (node (r.stateAt b) i).mode = .active h
    · obtain ⟨j,before,a,t,hit,started,trigger⟩ := ih prior
      exact ⟨j,before.trans (Nat.lt_succ_self _),a,t,hit,started,trigger⟩
    · cases hit : r.events.get? b with
      | none => exfalso; apply prior; simpa [Path.stateAt,hit] using active
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at active
        by_cases here : actor G a = i
        · subst i
          obtain ⟨began,trigger⟩ := local_activation (actor_step move) prior active
          exact ⟨b,Nat.lt_succ_self _,a,t,hit,(congrArg (fun s => node s (actor G a)) (Path.poststate hit)).trans began,trigger⟩
        · rw [other_endpoint move here] at active
          exact (prior active).elim

end DistributedAlgorithms.LayeredBFS

import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedSteps

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

instance (i : Node) (s : LocalState Edge) : Decidable (owns root i s) :=
  inferInstanceAs (Decidable (i = root ∨ s.engagedVia.isSome))

theorem receive_engagement {i : Node} {s : LocalState Edge} {e : Edge} (job : Job) :
    (receiveWork G root b old parents i e job s).engagedVia =
      if s.stopped = true ∨ owns root i s then s.engagedVia else some e := by
  have fields := handled_wake_fields (G := G) (b := b) (old := old) (parents := parents) i e job s
  unfold receiveWork
  by_cases stopped : s.stopped = true
  · simp [stopped]
  · rw [ite_eq_right stopped]
    unfold engageOrAck
    by_cases active : owns root i s
    · have after : i = root ∨ (perform G b old parents i e job s).engagedVia.isSome := by
        rw [fields.1]
        exact active
      rw [ite_eq_left after,ite_eq_left (Or.inr active)]
      exact fields.1
    · have after : ¬ (i = root ∨ (perform G b old parents i e job s).engagedVia.isSome) := by
        rw [fields.1]
        exact active
      rw [ite_eq_right after,ite_eq_right (fun h => h.elim stopped active)]

/-- A work reception changes the engagement port only when its receiver
was running and unengaged. Every other installed port is retained. -/
theorem local_parent_retained_or_received {i : Node} {s t : LocalState Edge} {a : Act Node Edge} {e : Edge}
    (move : localStep G root b old parents i s a t) (held : t.engagedVia = some e) :
    s.engagedVia = some e ∨
      ∃ job, a = .receive e (.work job) ∧ G.target e = i ∧ ¬ owns root i s := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact Or.inl held
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    exact Or.inl held
  | internal j cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact Or.inl ((activate_credit_fields (G := G) (b := b) (old := old) i s).1.symm.trans held)
    | release =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := move
      contradiction
  | send d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      exact Or.inl held
    | work job =>
      cases job with
      | wake tag =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        exact Or.inl held
      | search _ | register _ =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        exact Or.inl held
  | receive d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      exact Or.inl held
    | work job =>
      obtain ⟨target,rfl⟩ := move
      rw [receive_engagement job] at held
      split at held
      · exact Or.inl held
      · rename_i idle
        have same : d = e := Option.some.inj held
        subst e
        exact Or.inr ⟨job,rfl,target,fun active => idle (Or.inr active)⟩

private theorem stopped_unchanged {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (notStop : ∀ j, a ≠ .stop j) :
    t.stopped = s.stopped := by
  cases a with
  | stop j => exact (notStop j rfl).elim
  | invoke _ x => exact x.elim
  | respond j u =>
    cases u
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    rfl
  | internal j c =>
    cases c with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact (activate_credit_fields (G := G) (b := b) (old := old) i s).2.2.2
    | release =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := move
      rfl
  | send e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      rfl
    | work job =>
      cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := move <;> rfl
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      rfl
    | work job =>
      obtain ⟨_,rfl⟩ := move
      unfold receiveWork
      split
      · rfl
      · unfold engageOrAck
        have fields := handled_wake_fields (G := G) (b := b) (old := old) (parents := parents) i e job s
        split <;> exact fields.2.2.2

theorem actual_running {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) (i : Node) :
    (node (r.stateAt n) i).stopped = false := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
    rw [init]
    rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        refine (stopped_unchanged (actor_step step) ?_).trans ih
        intro j eq
        exact live n j t (eq ▸ hit)
      · rw [other_endpoint step here]
        exact ih

def Inactivity (G : Wiring Node Edge) (root i : Node) (s : LocalState Edge) : Prop :=
  ¬ owns root i s → ready G i s

private theorem local_inactivity {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (before : Inactivity G root i s) :
    Inactivity G root i t := by
  intro idle
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact before idle
  | respond j x =>
    cases x
    exact (idle (Or.inl move.2.1)).elim
  | internal j cmd =>
    cases cmd with
    | begin => exact (idle (Or.inl move.2.1)).elim
    | release =>
      obtain ⟨_,_,_,ready,_,_,rfl⟩ := move
      exact ready
  | send d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      exact before idle
    | work job =>
      cases job <;> obtain ⟨_,_,active,_,_,rfl⟩ := move <;> exact (idle active).elim
  | receive d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      intro e source
      obtain ⟨noWake,noSearch,noRegistration,noDebt⟩ := before idle e source
      refine ⟨noWake,noSearch,noRegistration,?_⟩
      change Function.update s.outstanding (G.reverse d) (s.outstanding (G.reverse d)-1) e = 0
      by_cases here : e = G.reverse d
      · subst e
        rw [Function.update_self,noDebt]
      · rwa [Function.update_of_ne here]
    | work job =>
      obtain ⟨_,rfl⟩ := move
      by_cases stopped : s.stopped = true
      · simp only [receiveWork,stopped,ite_true] at idle ⊢
        exact before idle
      · have eventual := receive_engagement (G := G) (root := root) (b := b)
          (old := old) (parents := parents) (i := i) (e := d) (s := s) job
        simp only [stopped,Bool.false_eq_true,false_or] at eventual
        unfold owns at idle
        rw [eventual] at idle
        by_cases active : owns root i s
        · rw [ite_eq_left active] at idle
          exact (idle active).elim
        · rw [ite_eq_right active] at idle
          exact (idle (Or.inr rfl)).elim

theorem actual_inactivity {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) (i : Node) :
    Inactivity G root i (node (r.stateAt n) i) := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
    rw [init]
    intro _ e _
    exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        exact local_inactivity (actor_step step) ih
      · rw [other_endpoint step here]
        exact ih

theorem actual_parent_target {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) (i : Node) (e : Edge)
    (held : (node (r.stateAt n) i).engagedVia = some e) : G.target e = i := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
    rw [init] at held
    contradiction
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => exact ih (by simpa [Path.stateAt,hit] using held)
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit] at held
      by_cases here : actor G a = i
      · subst i
        rcases local_parent_retained_or_received (actor_step step) held with prior | ⟨_,_,target,_⟩
        · exact ih prior
        · exact target
      · rw [other_endpoint step here] at held
        exact ih held

end DistributedAlgorithms.HybridBFS.Integrated


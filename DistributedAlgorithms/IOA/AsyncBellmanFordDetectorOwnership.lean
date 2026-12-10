import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorSafety

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

def actor (G : Wiring Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .invoke i _ | .respond i _ | .internal i _ | .stop i => i

theorem actor_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) :
    localStep G root w (actor G a) (localAt s (actor G a)) a (localAt t (actor G a)) := by
  have part : Participates (process G root w (actor G a)) (localAt s (actor G a)) a (localAt t (actor G a)) :=
    move.2 (.inl (actor G a))
  cases a <;>
    simpa [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part

theorem other_endpoint {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) {i : Node} (other : actor G a ≠ i) :
    localAt t i = localAt s i := by
  have part : Participates (process G root w i) (localAt s i) a (localAt t i) := move.2 (.inl i)
  cases a <;> simp_all [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

/-- An unengaged process owns neither pending computation nor outstanding work debt. -/
def inactivitySound (G : Wiring Node Edge) (root i : Node) (s : Local Edge) : Prop :=
  ¬ engaged root i s → readyToReturn G i s

private theorem local_preserves_inactivity {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root w i s a t) (sound : inactivitySound G root i s) :
    inactivitySound G root i t := by
  intro off
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,eq⟩ := move
    rw [eq] at off ⊢
    exact sound off
  | respond j x =>
    cases x
    exact (off (Or.inl move.2.1)).elim
  | internal j x =>
    cases x
    obtain ⟨_,_,_,ready,e,_,eq⟩ := move
    simpa [readyToReturn,eq,returnToParent] using ready
  | send e frame =>
    cases frame with
    | work m =>
      obtain ⟨_,active,_,tail,_,eq⟩ := move
      rw [eq] at off
      exact (off active).elim
    | acknowledgment =>
      obtain ⟨_,_,_,eq⟩ := move
      rw [eq] at off ⊢
      exact sound off
  | receive e frame =>
    cases frame with
    | work m =>
      obtain ⟨_,eq⟩ := move
      rw [eq,workReceived] at off ⊢
      by_cases stopped : s.work.stopped = true
      · rw [ite_eq_left stopped] at off ⊢
        exact sound off
      · rw [ite_eq_right stopped] at off ⊢
        by_cases active : i = root ∨ s.engagesVia.isSome
        · rw [ite_eq_left active] at off
          exact (off active).elim
        · rw [ite_eq_right active] at off
          exact (off (Or.inr rfl)).elim
    | acknowledgment =>
      obtain ⟨_,eq⟩ := move
      rw [eq] at off ⊢
      intro d owned
      obtain ⟨pending,debt⟩ := sound off d owned
      refine ⟨pending,?_⟩
      change Function.update s.outstanding (G.reverse e) (s.outstanding (G.reverse e)-1) d = 0
      by_cases here : d = G.reverse e
      · subst d
        rw [Function.update_self,debt]
      · rwa [Function.update_of_ne here]

omit [DecidableEq Edge] in
private theorem initial_inactivity (i : Node) : inactivitySound G root i (start G root i) := by
  intro inactive e owned
  have notRoot : i ≠ root := fun eq => inactive (Or.inl eq)
  simp [start,AsyncBellmanFord.initial,notRoot]

/-- Local ownership is preserved on every initialized execution, including
executions with stop inputs. For stop-free executions it provides both
ownership clauses of the termination invariant. -/
theorem actual_inactivity {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (n : Nat) (i : Node) :
    inactivitySound G root i (localAt (r.stateAt n) i) := by
  induction n with
  | zero =>
    have eq : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
    rw [eq]
    exact initial_inactivity i
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases atI : actor G a = i
      · subst i
        exact local_preserves_inactivity (actor_step step) ih
      · rw [other_endpoint step atI]
        exact ih

/-- Every installed acknowledgment parent points back along a port that
actually terminates at the process. -/
theorem actual_parent_target {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (n : Nat) (i : Node) (e : Edge)
    (holds : (localAt (r.stateAt n) i).engagesVia = some e) : G.target e = i := by
  induction n generalizing i e with
  | zero =>
    have eq : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
    rw [eq] at holds
    contradiction
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => exact ih i e (by simpa [Path.stateAt,hit] using holds)
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit] at holds
      by_cases atI : actor G a = i
      · subst i
        have move := actor_step step
        cases a with
        | invoke _ x => exact x.elim
        | stop j =>
          obtain ⟨_,post⟩ := move
          rw [post] at holds
          exact ih _ _ holds
        | internal j x =>
          cases x
          obtain ⟨_,_,_,_,p,_,post⟩ := move
          rw [post] at holds
          contradiction
        | respond j x =>
          cases x
          obtain ⟨_,_,_,_,_,post⟩ := move
          rw [post] at holds
          exact ih _ _ holds
        | send d frame =>
          cases frame with
          | work m =>
            obtain ⟨_,_,_,tail,_,post⟩ := move
            rw [post] at holds
            exact ih _ _ holds
          | acknowledgment =>
            obtain ⟨_,_,_,post⟩ := move
            rw [post] at holds
            exact ih _ _ holds
        | receive d frame =>
          cases frame with
          | acknowledgment =>
            obtain ⟨_,post⟩ := move
            rw [post] at holds
            exact ih _ _ holds
          | work m =>
            obtain ⟨_,post⟩ := move
            change localAt t (G.target d) =
              workReceived G root w (G.target d) d m (localAt (r.stateAt n) (G.target d)) at post
            change (localAt t (G.target d)).engagesVia = some e at holds
            change G.target e = G.target d
            rw [post,workReceived] at holds
            by_cases stopped : (localAt (r.stateAt n) (G.target d)).work.stopped = true
            · rw [ite_eq_left stopped] at holds
              exact ih _ _ holds
            · rw [ite_eq_right stopped] at holds
              by_cases active : G.target d = root ∨ (localAt (r.stateAt n) (G.target d)).engagesVia.isSome
              · simp only [ite_eq_left active] at holds
                exact ih _ _ holds
              · simp only [ite_eq_right active] at holds
                exact congrArg G.target (Option.some.inj holds).symm
      · rw [other_endpoint step atI] at holds
        exact ih _ _ holds

/-- The initialized network begins with zero in-transit credit and an empty
engagement forest. The root may already have queued computation. -/
theorem initial_credits {s : Config Node Edge} (init : (network G root w).initial s) :
    CreditsGoToRoot G root s := by
  have endpointsAt (i : Node) : localAt s i = start G root i := init (.inl i)
  have fifoAt (e : Edge) : transit s e = [] := init (.inr e)
  have noParent (i : Node) (e : Edge) : (localAt s i).engagesVia ≠ some e := by
    simp [endpointsAt,start]
  refine ⟨?_,fun i e has => (noParent i e has).elim,?_,?_,?_⟩
  · intro e
    simp [returnedCredit,endpointsAt,fifoAt,start]
  · refine ⟨fun i => Acc.intro i ?_⟩
    rintro j ⟨e,_,has⟩
    exact (noParent i e has).elim
  · intro e pending
    by_contra inactive
    have localSound : inactivitySound G root (G.source e) (localAt s (G.source e)) := by
      rw [endpointsAt]
      exact initial_inactivity _
    exact pending ((localSound inactive) e rfl).1
  · intro e owes
    rw [endpointsAt] at owes
    exact (Nat.lt_irrefl 0 owes).elim

end DistributedAlgorithms.AsyncBellmanFord.Detector

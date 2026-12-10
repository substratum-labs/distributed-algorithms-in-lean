import DistributedAlgorithms.IOA.AsyncLayeredBFSDiscoveryFlag

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem advance_waits_for_begin {s t : Local Edge} {a : Act Node Edge} {h : Nat}
    (step : localStep G root root s a t) (inAdvance : s.mode = .advance h)
    (different : a ≠ .internal root .begin) : t.mode = .advance h := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := step
    exact inAdvance
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact inAdvance
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := step
    exact inAdvance
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨rfl,_⟩ := step
      exact (different rfl).elim
    | complete =>
      obtain ⟨_,_,_,_,active,_⟩ := step
      rw [inAdvance] at active
      cases active
  | receive e m =>
    obtain ⟨_,rfl⟩ := step
    unfold receiveFrame
    split
    · exact inAdvance
    · cases m <;> simp only [handleFrame]
      case phase h => simp [phaseReceived,inAdvance]
      case search h => unfold searchReceived; split <;> exact inAdvance
      case answer h found => simp [answerReceived,inAdvance]
      case done h found => simp [doneReceived,inAdvance]
      case finished => simp [inAdvance]

theorem advance_persists_until_begin (run : r.IsExecution (network G root))
    {a b h : Nat} (span : a ≤ b)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (noBegin : ∀ k, a ≤ k → k < b → ∀ t, r.events.get? k ≠ some (.internal root .begin,t)) :
    (node (r.stateAt b) root).mode = .advance h := by
  induction span with
  | refl => exact ready
  | @step k before ih =>
    have prior := ih (fun j lo hi => noBegin j lo (hi.trans (Nat.lt_succ_self _)))
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = root
      · have localMove := actor_step move
        rw [here] at localMove
        exact advance_waits_for_begin localMove prior
          (fun same => noBegin k before (Nat.lt_succ_self _) t (same ▸ hit))
      · rwa [other_endpoint move here]

variable [Countable Node] [Countable Edge]

private def rootBeginTask (G : Wiring Node Edge) (root : Node) : (tasks G root).Task :=
  ⟨.inl root,.inr (.inl .begin)⟩

theorem root_begin_enabled {s : Config Node Edge} {h : Nat}
    (ready : (node s root).mode = .advance h) (running : (node s root).stopped = false) :
    (tasks G root).Enabled (rootBeginTask G root) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
    (PointToPoint.localTasks (endpoints G root) (processTasks G root)) s (.inl root) _).2
  refine ⟨.internal root .begin,startLayer G root h (node s root),?_,rfl,rfl,running,h,ready,rfl⟩
  change taskOf G root (.internal root .begin : Act Node Edge) = some (.inr (.inl .begin))
  simp [taskOf]

/-- Weak fairness forces a root that is ready to advance to activate the
next phase. Its begin task remains enabled until it occurs. -/
theorem root_advance_eventually_begins (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b ≥ a, ∃ t, r.events.get? b = some (.internal root .begin,t) ∧
      (node (r.stateAt b) root).mode = .advance h := by
  classical
  have existsBegin : ∃ b, a ≤ b ∧ ∃ t, r.events.get? b = some (.internal root .begin,t) := by
    rcases fair.2 (rootBeginTask G root) with acts | off
    · obtain ⟨b,after,event,t,hit,member⟩ := acts a
      change taskOf G root event = some (.inr (.inl .begin)) at member
      have same : event = .internal root .begin := by
        cases event with
        | invoke _ x => exact x.elim
        | internal j cmd => by_cases here : j = root <;> simp_all [taskOf]
        | send e m => by_cases here : G.source e = root <;> simp_all [taskOf]
        | respond j x => by_cases here : j = root <;> simp_all [taskOf]
        | stop | receive => simp [taskOf] at member
      exact ⟨b,after,t,same ▸ hit⟩
    · by_contra! absent
      obtain ⟨b,after,disabled⟩ := off a
      have still := advance_persists_until_begin fair.1 after ready (fun k lo _ => absent k lo)
      exact disabled (root_begin_enabled still (actual_running fair.1 live b root))
  obtain ⟨after,t,hit⟩ := Nat.find_spec existsBegin
  refine ⟨Nat.find existsBegin,after,t,hit,?_⟩
  exact advance_persists_until_begin fair.1 after ready
    (fun k lo hi u found => Nat.find_min existsBegin hi ⟨lo,u,found⟩)

end DistributedAlgorithms.LayeredBFS

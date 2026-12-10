import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerCompletion
import DistributedAlgorithms.IOA.AsyncGHSCompletedLevels

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem atomic_completed_guard_ignores_outbox (ports : List Port) (weights : Port → Nat)
    (s : State Port) (p : Port) (level : Nat) :
    CompletedConnect ports weights {s with outbox := []} p level ↔
      CompletedConnect ports weights s p level := by
  by_cases sleeping : s.phase = .asleep
  · cases light : least weights ports <;> simp [CompletedConnect,wake,sleeping,light,emit,select]
  · simp [CompletedConnect,wake,sleeping]

theorem completed_connect_at_retained_atomic_event_iff
    (run : r.IsExecution (network W.toLinks)) {j a t}
    (event : r.events.get? j = some (a,t))
    (retained : signature (atomicHandlerNetwork W.toLinks) a = true) (p : Port) :
    AtomicJoinCompletedAt W.toLinks
      (r.project (atomicHandlerNetwork W.toLinks) (atomicHandlerView W.toLinks)) p
      (r.localCount (atomicHandlerNetwork W.toLinks) j) ↔
    JoinCompletedAt W.toLinks r p j := by
  let A := atomicHandlerNetwork W.toLinks
  let view := atomicHandlerView W.toLinks
  let q := r.project A view
  let count := r.localCount A
  have state := (atomic_handler_execution run).2 j
  have projected := (r.project_event_iff A view (count j) a (view t)).2
    ⟨j,t,event,retained,rfl,rfl⟩
  constructor
  · rintro ⟨level,u,tail,handled,head,guard⟩
    have act : a = .internal (W.target p) () := congrArg Prod.fst (Option.some.inj (projected.symm.trans handled))
    rw [state] at head guard
    exact ⟨level,t,tail,act ▸ event,head,(atomic_completed_guard_ignores_outbox _ _ _ _ _).mp guard⟩
  · rintro ⟨level,v,tail,handled,head,guard⟩
    have act : a = .internal (W.target p) () := congrArg Prod.fst (Option.some.inj (event.symm.trans handled))
    refine ⟨level,view t,tail,act ▸ projected,?_⟩
    rw [state]
    exact ⟨head,(atomic_completed_guard_ignores_outbox _ _ _ _ _).mpr guard⟩

/-- Rank is replayed from the first completion in each direction-free
cut, using the same update as the concrete completed forest. -/
noncomputable def atomicCompletedLevels (W : WeightedLinks Node Port)
    (q : Path (AtomicHandlerState Node Port) (Action Node Port)) : Nat → Node → Nat
  | 0 => fun _ => 0
  | j+1 => by
    classical
    exact if fresh : ∃ p, AtomicJoinCompletedAt W.toLinks q p j ∧
        ¬ (atomicCompletedJoinGraph W q j).Adj (W.source p) (W.target p) then
      let p := Classical.choose fresh
      let levels := atomicCompletedLevels W q j
      joinedLevels (atomicCompletedJoinGraph W q j) levels (W.source p) (W.target p)
        (joinedLevel (levels (W.source p)) (levels (W.target p)))
    else atomicCompletedLevels W q j

theorem atomic_handler_view_preserves_completed_levels
    (run : r.IsExecution (network W.toLinks)) (n : Nat) :
    atomicCompletedLevels W (r.project (atomicHandlerNetwork W.toLinks) (atomicHandlerView W.toLinks))
      (r.localCount (atomicHandlerNetwork W.toLinks) n) = completedLevels W r n := by
  classical
  let A := atomicHandlerNetwork W.toLinks
  let q := r.project A (atomicHandlerView W.toLinks)
  let count := r.localCount A
  change atomicCompletedLevels W q (count n) = completedLevels W r n
  induction n with
  | zero => rfl
  | succ n ih =>
    have skip (silent : (r.events.get? n).any (fun e => signature A e.1) = false)
        (notJoin : ∀ p, ¬ JoinCompletedAt W.toLinks r p n) :
        atomicCompletedLevels W q (count (n+1)) = completedLevels W r (n+1) := by
      have sameCount : count (n+1) = count n := by
        change count n + (if (r.events.get? n).any (fun e => signature A e.1) then 1 else 0) = _
        simp [silent]
      have notFresh : ¬ ∃ p, JoinCompletedAt W.toLinks r p n ∧
          ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) :=
        fun ⟨p,done,_⟩ => notJoin p done
      rw [sameCount,ih,completedLevels,dite_eq_right notFresh]
    cases atStep : r.events.get? n with
    | none =>
      apply skip (by rw [atStep]; rfl)
      rintro p ⟨level,t,tail,event,_,_⟩
      rw [atStep] at event
      cases event
    | some hit =>
      obtain ⟨a,t⟩ := hit
      by_cases retained : signature A a = true
      · have next : count (n+1) = count n+1 := by
          change count n + (if (r.events.get? n).any (fun e => signature A e.1) then 1 else 0) = _
          simp [atStep,retained]
        have graph := atomic_handler_view_preserves_completed_join_graph run n
        have same (p : Port) :
            AtomicJoinCompletedAt W.toLinks q p (count n) ↔ JoinCompletedAt W.toLinks r p n :=
          completed_connect_at_retained_atomic_event_iff run atStep retained p
        let concrete := fun p => JoinCompletedAt W.toLinks r p n ∧
          ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p)
        let abstract := fun p => AtomicJoinCompletedAt W.toLinks q p (count n) ∧
          ¬ (atomicCompletedJoinGraph W q (count n)).Adj (W.source p) (W.target p)
        have corresponding (p) : abstract p ↔ concrete p := by
          unfold abstract concrete
          rw [same p,graph]
        have equations : (∃ p, abstract p) ↔ ∃ p, concrete p := exists_congr corresponding
        by_cases found : ∃ p, concrete p
        · have foundAbstract := equations.mpr found
          let p := Classical.choose found
          let v := Classical.choose foundAbstract
          have cp : concrete p := Classical.choose_spec found
          have cv : concrete v := (corresponding _).mp (Classical.choose_spec foundAbstract)
          have sameChoice : v = p := completed_join_event_unique cv.1 cp.1
          rw [next,atomicCompletedLevels,dite_eq_left foundAbstract,
            completedLevels,dite_eq_left found]
          let L := atomicCompletedLevels W q (count n)
          let R := completedLevels W r n
          change joinedLevels (atomicCompletedJoinGraph W q (count n)) L
            (W.source v) (W.target v) (joinedLevel (L (W.source v)) (L (W.target v))) =
            joinedLevels (CompletedJoinGraph W r n) R (W.source p) (W.target p)
              (joinedLevel (R (W.source p)) (R (W.target p)))
          rw [sameChoice,graph]
          exact congrArg (fun levels => joinedLevels (CompletedJoinGraph W r n) levels
            (W.source p) (W.target p) (joinedLevel (levels (W.source p)) (levels (W.target p)))) ih
        · have notAbstract : ¬ ∃ p, abstract p := fun witness => found (equations.mp witness)
          rw [next,atomicCompletedLevels,dite_eq_right notAbstract,completedLevels,dite_eq_right found,ih]

      · have absent : signature A a = false := Bool.eq_false_iff.mpr retained
        apply skip (by simp [atStep,absent])
        rintro p ⟨level,u,tail,handled,_,_⟩
        have same : a = .internal (W.target p) () :=
          congrArg Prod.fst (Option.some.inj (atStep.symm.trans handled))
        apply retained
        rw [same]
        rfl


end DistributedAlgorithms.GHS.Protocol


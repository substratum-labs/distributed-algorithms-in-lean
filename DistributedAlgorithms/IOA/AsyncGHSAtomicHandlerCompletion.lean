import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerSafety
import DistributedAlgorithms.IOA.AsyncGHSCompletedJoinGraph

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

/-- A Connect at the delivered queue head completes at an atomic
handler under the same dispatch guard. -/
def AtomicJoinCompletedAt (G : Links Node Port)
    (r : Path (AtomicHandlerState Node Port) (Action Node Port)) (p : Port) (j : Nat) : Prop :=
  ∃ level t tail, r.events.get? j = some (.internal (G.target p) (),t) ∧
    ((r.stateAt j).localState (G.target p)).inbox = (G.reverse p,.connect level) :: tail ∧
    CompletedConnect (G.incident (G.target p)) G.weight
      {(r.stateAt j).localState (G.target p) with inbox := tail} (G.reverse p) level

omit [DecidableEq Node] in
private theorem completed_guard_ignores_outbox (ports : List Port) (weights : Port → Nat)
    (s : State Port) (p : Port) (level : Nat) :
    CompletedConnect ports weights {s with outbox := []} p level ↔
      CompletedConnect ports weights s p level := by
  by_cases sleeping : s.phase = .asleep
  · cases light : least weights ports <;> simp [CompletedConnect,wake,sleeping,light,emit,select]
  · simp [CompletedConnect,wake,sleeping]

/-- The projection preserves exact directed Connect completion at
every retained boundary. The physical send alone creates no such
event. -/
theorem completed_connect_before_atomic_boundary_iff
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (p : Port) (n : Nat) :
    (∃ j < r.localCount (atomicHandlerNetwork G) n,
      AtomicJoinCompletedAt G (r.project (atomicHandlerNetwork G) (atomicHandlerView G)) p j) ↔
    JoinCompletedBefore G r p n := by
  let A := atomicHandlerNetwork G
  let view := atomicHandlerView G
  let q := r.project A view
  let count := r.localCount A
  have states := (atomic_handler_execution run).2
  have bound {h : Nat} {a : Action Node Port} {t : Config Node Port}
      (event : r.events.get? h = some (a,t)) (retained : signature A a = true) :
      count h < count n ↔ h < n := by
    constructor
    · intro less
      by_contra! earlier
      exact (Nat.not_lt_of_ge (Word.rank_mono _ earlier)) less
    · intro less
      have increment : count (h+1) = count h + 1 := by
        simp [count,Path.localCount,Word.rank,event,retained]
      have mono : count (h+1) ≤ count n := Word.rank_mono _ less
      rw [increment] at mono
      exact mono
  have internalRetained : signature A (.internal (G.target p) ()) = true := by
    rfl
  constructor
  · rintro ⟨j,jn,level,v,tail,handled,head,complete⟩
    obtain ⟨h,t,event,retained,rfl,rfl⟩ := (r.project_event_iff A view _ _ _).1 handled
    rw [states h] at head complete
    have oldHead : (r.stateAt h (.inl (G.target p))).inbox =
        (G.reverse p,.connect level) :: tail := head
    have oldComplete : CompletedConnect (G.incident (G.target p)) G.weight
        {r.stateAt h (.inl (G.target p)) with inbox := tail} (G.reverse p) level :=
      (completed_guard_ignores_outbox _ _ _ _ _).mp complete
    exact ⟨h,(bound event retained).1 jn,level,t,tail,event,oldHead,oldComplete⟩
  · rintro ⟨h,hn,level,t,tail,event,head,complete⟩
    refine ⟨count h,(bound event internalRetained).2 hn,level,view t,tail,
      (r.project_event_iff A view _ _ _).2 ⟨h,t,event,internalRetained,rfl,rfl⟩,?_⟩
    rw [states h]
    exact ⟨head,(completed_guard_ignores_outbox _ _ _ _ _).mpr complete⟩

/-- A link joins the abstract forest when a handler actually completes
its Connect, irrespective of the direction in which it completed. -/
def atomicCompletedJoinGraph (W : WeightedLinks Node Port)
    (r : Path (AtomicHandlerState Node Port) (Action Node Port)) (n : Nat) : SimpleGraph Node where
  Adj x y :=
    (∃ p, W.source p = x ∧ W.target p = y ∧ ∃ j < n, AtomicJoinCompletedAt W.toLinks r p j) ∨
    (∃ p, W.source p = y ∧ W.target p = x ∧ ∃ j < n, AtomicJoinCompletedAt W.toLinks r p j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro x h
    rcases h with ⟨p,src,dst,_⟩ | ⟨p,src,dst,_⟩ <;>
      exact ((W.adjacent_iff x x).mpr ⟨p,src,dst⟩).ne rfl

/-- The operational merge/absorb history and its atomic view have
the same completed forest at corresponding boundaries. -/
theorem atomic_handler_view_preserves_completed_join_graph {W : WeightedLinks Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) (n : Nat) :
    atomicCompletedJoinGraph W (r.project (atomicHandlerNetwork W.toLinks) (atomicHandlerView W.toLinks))
      (r.localCount (atomicHandlerNetwork W.toLinks) n) = CompletedJoinGraph W r n := by
  ext x y
  simp only [atomicCompletedJoinGraph,CompletedJoinGraph,completed_connect_before_atomic_boundary_iff run]


end DistributedAlgorithms.GHS.Protocol


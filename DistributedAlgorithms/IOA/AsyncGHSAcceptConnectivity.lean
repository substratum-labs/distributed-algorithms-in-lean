import DistributedAlgorithms.IOA.AsyncGHSCoreConnectivity
import DistributedAlgorithms.IOA.AsyncGHSAcceptOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem initiated_edge_at_next {k : Nat} {u v : Node}
    (edge : InitiatedEdge G r (k+1) u v) :
    InitiatedEdge G r k u v ∨
      ∃ e l f mode t, G.source e = u ∧ G.target e = v ∧
        r.events.get? k = some (.send e (.initiate l f mode),t) := by
  obtain ⟨e,src,dst,j,earlier,l,f,mode,t,sent⟩ := edge
  obtain earlier | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ earlier)
  · exact Or.inl ⟨e,src,dst,j,earlier,l,f,mode,t,sent⟩
  · exact Or.inr ⟨e,l,f,mode,t,src,dst,sent⟩

/-- If two components of the Initiate history first join at a given step,
that step physically sent an Initiate across the old component cut. -/
theorem new_initiated_connection_crosses_cut {k : Nat} {x y : Node}
    (separate : ¬ InitiatedConnected G r k x y)
    (joined : InitiatedConnected G r (k+1) x y) :
    ∃ e l f mode t, r.events.get? k = some (.send e (.initiate l f mode),t) ∧
      ¬ (InitiatedConnected G r k x (G.source e) ↔ InitiatedConnected G r k x (G.target e)) := by
  by_contra absent
  have each {u v : Node} (path : InitiatedConnected G r (k+1) u v) :
      InitiatedConnected G r k x u ↔ InitiatedConnected G r k x v := by
    induction path with
    | rel i j edge =>
      rcases initiated_edge_at_next edge with old | ⟨e,l,f,mode,t,rfl,rfl,sent⟩
      · exact ⟨fun left => .trans _ _ _ left (.rel _ _ old),
          fun right => .trans _ _ _ right (.symm _ _ (.rel _ _ old))⟩
      · by_contra crosses
        exact absent ⟨e,l,f,mode,t,sent,crosses⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right => exact left.trans right
  exact separate ((each joined).mp (.refl x))

/-- Find a physical Initiate that crossed the old component cut between an
earlier disconnected observation and the current connected observation. -/
theorem find_initiated_join {m n : Nat} {x y : Node} (before : m ≤ n)
    (separate : ¬ InitiatedConnected G r m x y) (joined : InitiatedConnected G r n x y) :
    ∃ k, m ≤ k ∧ k < n ∧ ¬ InitiatedConnected G r k x y ∧
      ∃ e l f mode t, r.events.get? k = some (.send e (.initiate l f mode),t) ∧
        ¬ (InitiatedConnected G r k x (G.source e) ↔ InitiatedConnected G r k x (G.target e)) := by
  induction before with
  | refl => exact (separate joined).elim
  | @step n before ih =>
    by_cases already : InitiatedConnected G r n x y
    · obtain ⟨k,after,earlier,notYet,witness⟩ := ih already
      exact ⟨k,after,earlier.trans (Nat.lt_succ_self n),notYet,witness⟩
    · exact ⟨n,before,Nat.lt_succ_self n,already,new_initiated_connection_crosses_cut already joined⟩

variable [DecidableEq Node] [DecidableEq Port]

/-- Causal evidence for a pending Accept in any of the three queue stages. -/
theorem pending_accept_has_test_service (run : r.IsExecution (network G)) {n p}
    (pending : Packet.accept ∈ pendingOn G (r.stateAt n) p) :
    ∃ j < n, ∃ t l f tail,
      r.events.get? j = some (.internal (G.source p) (),t) ∧
      (r.stateAt j (.inl (G.source p))).inbox = (p,.test l f) :: tail ∧
      let awake := wake (G.incident (G.source p)) G.weight
        {r.stateAt j (.inl (G.source p)) with inbox := tail}
      l ≤ awake.level ∧ f ≠ awake.core := by
  obtain ⟨k,before,queued⟩ := pending_packet_was_staged G run n pending
  obtain ⟨j,earlier,t,l,f,tail,event,head,level,foreign⟩ :=
    queued_accept_has_test_service run k queued
  exact ⟨j,earlier.trans_le before,t,l,f,tail,event,head,level,foreign⟩

/-- For a pending Accept across vertices already connected in the Initiate
history, either they were connected at its actual generation prestate or an
on-record Initiate crossed the component boundary between then and now. -/
theorem pending_accept_connected_has_explanation (run : r.IsExecution (network G)) {n p}
    (pending : Packet.accept ∈ pendingOn G (r.stateAt n) p)
    (joined : InitiatedConnected G r n (G.source p) (G.target p)) :
    ∃ j < n, ∃ t l f tail,
      r.events.get? j = some (.internal (G.source p) (),t) ∧
      (r.stateAt j (.inl (G.source p))).inbox = (p,.test l f) :: tail ∧
      (InitiatedConnected G r j (G.source p) (G.target p) ∨
        ∃ k, j ≤ k ∧ k < n ∧ ¬ InitiatedConnected G r k (G.source p) (G.target p) ∧
          ∃ e l' f' m u, r.events.get? k = some (.send e (.initiate l' f' m),u) ∧
            ¬ (InitiatedConnected G r k (G.source p) (G.source e) ↔
               InitiatedConnected G r k (G.source p) (G.target e))) := by
  obtain ⟨j,earlier,t,l,f,tail,event,head,_,_⟩ := pending_accept_has_test_service run pending
  refine ⟨j,earlier,t,l,f,tail,event,head,?_⟩
  by_cases already : InitiatedConnected G r j (G.source p) (G.target p)
  · exact Or.inl already
  · exact Or.inr (find_initiated_join earlier.le already joined)


end DistributedAlgorithms.GHS.Protocol


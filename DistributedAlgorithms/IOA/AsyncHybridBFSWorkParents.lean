import DistributedAlgorithms.IOA.AsyncHybridBFSWorkComplete

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {b : Block} {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)} {root : Node}

/-- Each newly installed parent still identifies an incoming port whose
sender advertised a rooted walk one hop shorter than the stored label. -/
theorem work_new_parent_witness (run : r.IsExecution (network G b old parents))
    (live : NoStops r)
    (exactOld : ∀ i d, old i = some d → d ≤ b.base ∧ i ∈ frontier G root d)
    (k : Nat) (i : Node) (d : Nat) (new : b.base < d)
    (stored : (node (r.stateAt k) i).search.distance = some d) :
    ∃ e p, (node (r.stateAt k) i).search.parent = some e ∧
      G.target e = i ∧ p+1 = d ∧ HopWalk G root (G.source e) p := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial G b old parents i := run.1 (.inl i)
    rw [start] at stored
    simp only [initial,seed] at stored
    have prior : old i = some d := by split at stored <;> exact stored
    exact (Nat.not_lt_of_ge (exactOld i d prior).1 new).elim
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have before : (node (r.stateAt (k+1)) i) = node (r.stateAt k) i := by simp [Path.stateAt,hit]
      rw [before] at stored ⊢
      exact ih stored
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit] at stored ⊢
      by_cases here : owner G a = i
      · subst i
        cases a with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop j => exact (live k j t hit).elim
        | send e m =>
          obtain ⟨_,_,_,_,post⟩ := owner_step step
          rw [post] at stored ⊢
          exact ih stored
        | receive e m =>
          obtain ⟨_,post⟩ := receive_step step
          have active := nodes_running run live k (G.target e)
          simp only [active,Bool.false_eq_true,ite_false] at post
          change (node t (G.target e)).search.distance = some d at stored
          change ∃ edge p, (node t (G.target e)).search.parent = some edge ∧
            G.target edge = G.target e ∧ p+1 = d ∧ HopWalk G root (G.source edge) p
          rw [post] at stored ⊢
          simp only [receive] at stored ⊢
          by_cases fit : m.base = b.base ∧ b.base < m.distance+1 ∧ m.distance+1 ≤ b.limit ∧
              Better (m.distance+1) (node (r.stateAt k) (G.target e)).search.distance
          · simp only [ite_eq_left fit] at stored ⊢
            have oldFrame : m ∈ transit (r.stateAt k) e := by
              rw [received_removes step]; simp
            have valid := (work_sound_at run exactOld k).2.2 e m oldFrame
            exact ⟨e,m.distance,rfl,rfl,Option.some.inj stored,valid.2.2.2⟩
          · simp only [ite_eq_right fit] at stored ⊢
            exact ih stored
      · rw [other_node step here] at stored ⊢
        exact ih stored

/-- At an exact boundary the actual recorded port of a newly discovered
endpoint is a shortest-path parent, even if earlier messages chose
different parents during the block. -/
theorem new_parent_is_shortest_at_exact_boundary (run : r.IsExecution (network G b old parents))
    (live : NoStops r)
    (exactOld : ∀ i d, old i = some d → d ≤ b.base ∧ i ∈ frontier G root d)
    {k : Nat} (exactCut : ∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d)
    {i : Node} {d : Nat} (new : b.base < d)
    (stored : (node (r.stateAt k) i).search.distance = some d) :
    ∃ e p, (node (r.stateAt k) i).search.parent = some e ∧ G.target e = i ∧ p+1 = d ∧
      (node (r.stateAt k) (G.source e)).search.distance = some p := by
  obtain ⟨e,p,parent,target,length,witness⟩ := work_new_parent_witness run live exactOld k i d new stored
  obtain ⟨inside,_,least⟩ := (exactCut i d).mp stored
  have parentLayer : G.source e ∈ frontier G root p := by
    refine ⟨witness,?_⟩
    intro h shorter route
    have earlier : HopWalk G root i (h+1) := target ▸ HopWalk.extend (e := e) route
    exact least (h+1) (by omega) earlier
  exact ⟨e,p,parent,target,length,(exactCut _ _).mpr ⟨by omega,parentLayer⟩⟩

variable [Countable Node] [Countable Edge] [Fintype Edge]

/-- A single fair asynchronous block reaches the new exact ball with
shortest-path parent ports for every node added by the block. -/
theorem fair_block_exact_with_parents (fair : r.IsFairExecution (tasks G b old parents))
    (live : NoStops r)
    (exactOld : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d) :
    ∃ k, WorkDrained G (r.stateAt k) ∧ (∀ j ≥ k, r.events.get? j = none) ∧
      (∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d) ∧
      ∀ i d, b.base < d → (node (r.stateAt k) i).search.distance = some d →
        ∃ e p, (node (r.stateAt k) i).search.parent = some e ∧ G.target e = i ∧ p+1 = d ∧
          (node (r.stateAt k) (G.source e)).search.distance = some p := by
  obtain ⟨k,drained,quiet,exactCut⟩ := fair_block_exact fair live exactOld
  exact ⟨k,drained,quiet,exactCut,fun _ _ new stored =>
    new_parent_is_shortest_at_exact_boundary fair.1 live
      (fun i d => (exactOld i d).mp) exactCut new stored⟩

end DistributedAlgorithms.HybridBFS

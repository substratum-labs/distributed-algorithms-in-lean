import DistributedAlgorithms.IOA.AsyncHybridBFSWorkSafety
import DistributedAlgorithms.IOA.AsyncHybridBFSWorkQuiet

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {b : Block} {old : Node → Option Nat} {parents : Node → Option Edge}

def TargetBound (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) (d : Nat) : Prop :=
  ∃ g ≤ d+1, (node s (G.target e)).search.distance = some g

def Advertised (G : Wiring Node Edge) (b : Block) (s : Config Node Edge) : Prop :=
  ∀ e d, (node s (G.source e)).search.distance = some d → b.base ≤ d → d < b.limit →
    (⟨b.base,d⟩ : Frame) ∈ (node s (G.source e)).search.pending e ∨
      (⟨b.base,d⟩ : Frame) ∈ transit s e ∨ TargetBound G s e d

private theorem initial_advertised {s : Config Node Edge}
    (init : (network G b old parents).initial s)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) : Advertised G b s := by
  intro e d label lower upper
  have start : node s (G.source e) = initial G b old parents (G.source e) := init (.inl (G.source e))
  rw [start] at label ⊢
  simp only [initial,seed] at label
  have prior : old (G.source e) = some d := by split at label <;> exact label
  have onlyBase : d = b.base := le_antisymm (oldWithin _ _ prior) lower
  subst d
  exact Or.inl (by simp [initial,seed,prior,advertise,upper])

private theorem advertised_after_send {s t : Config Node Edge} {p : Edge} {m : Frame}
    (move : (network G b old parents).step s (.send p m) t)
    (before : Advertised G b s) : Advertised G b t := by
  obtain ⟨_,_,tail,head,post⟩ := owner_step move
  simp only [owner] at head post
  have labels (i : Node) :
      (node t i).search.distance = (node s i).search.distance := by
    by_cases here : G.source p = i
    · subst i
      rw [post]
    · rw [other_node move here]
  intro e d stored lower upper
  rw [labels] at stored
  rcases before e d stored lower upper with waiting | delivered | reached
  · by_cases port : p = e
    · subst p
      rw [head,List.mem_cons] at waiting
      rcases waiting with first | behind
      · exact Or.inr (Or.inl (by rw [sent_appends move]; simp [first]))
      · exact Or.inl (by simpa [post] using behind)
    · by_cases here : G.source p = G.source e
      · exact Or.inl (by simpa [← here,post,Function.update_of_ne (Ne.symm port)] using waiting)
      · exact Or.inl (by rwa [other_node move here])
  · right
    left
    by_cases port : p = e
    · subst p
      rw [sent_appends move]
      exact List.mem_append_left _ delivered
    · rwa [channel_unchanged move (by simp [trafficPort,port])]
  · right
    right
    unfold TargetBound at reached ⊢
    simpa [labels] using reached

private theorem advertised_after_receive {s t : Config Node Edge} {p : Edge} {m : Frame}
    (move : (network G b old parents).step s (.receive p m) t)
    (active : (node s (G.target p)).stopped = false)
    (before : Advertised G b s) : Advertised G b t := by
  obtain ⟨_,post⟩ := receive_step move
  simp only [active,Bool.false_eq_true,ite_false] at post
  have reduced (i : Node) (d : Nat) (prior : (node s i).search.distance = some d) :
      ∃ new ≤ d, (node t i).search.distance = some new := by
    by_cases arrives : G.target p = i
    · subst i
      rw [post]
      exact receive_never_raises _ b p m _ prior
    · rw [other_node move arrives]
      exact ⟨d,le_rfl,prior⟩
  have pendingKeeps (e : Edge) (f : Frame) (waiting : f ∈ (node s (G.source e)).search.pending e) :
      f ∈ (node t (G.source e)).search.pending e := by
    by_cases here : G.target p = G.source e
    · rw [← here,post]
      simp only [receive]
      split
      · change f ∈ advertise G (G.target p) b (m.distance+1)
          (node s (G.target p)).search.pending e
        unfold advertise
        split
        · exact List.mem_append_left _ (here.symm ▸ waiting)
        · exact here.symm ▸ waiting
      · exact here.symm ▸ waiting
    · rwa [other_node move here]
  intro e d stored lower upper
  by_cases prior : (node s (G.source e)).search.distance = some d
  · rcases before e d prior lower upper with waiting | inTransit | reached
    · exact Or.inl (pendingKeeps e _ waiting)
    · by_cases wire : p = e
      · subst p
        rw [received_removes move,List.mem_cons] at inTransit
        rcases inTransit with consumed | remains
        · right
          right
          subst m
          unfold TargetBound
          rw [post]
          exact eligible_receive_installs_no_more _ b e ⟨b.base,d⟩ _ rfl (Nat.lt_succ_of_le lower) (Nat.succ_le_of_lt upper)
        · exact Or.inr (Or.inl remains)
      · exact Or.inr (Or.inl (by rwa [channel_unchanged move (by simp [trafficPort,wire])]))
    · obtain ⟨g,bound,recorded⟩ := reached
      obtain ⟨next,le,value⟩ := reduced _ g recorded
      exact Or.inr (Or.inr ⟨next,le.trans bound,value⟩)
  · left
    have here : G.target p = G.source e := by
      by_contra off
      rw [other_node move off] at stored
      exact prior stored
    rw [← here,post] at stored ⊢
    simp only [receive] at stored ⊢
    by_cases better : m.base = b.base ∧ b.base < m.distance+1 ∧ m.distance+1 ≤ b.limit ∧
        Better (m.distance+1) (node s (G.target p)).search.distance
    · simp only [ite_eq_left better] at stored ⊢
      have value : m.distance+1 = d := Option.some.inj stored
      subst d
      change (⟨b.base,m.distance+1⟩ : Frame) ∈ advertise G (G.target p) b (m.distance+1)
        (node s (G.target p)).search.pending e
      unfold advertise
      rw [ite_eq_left ⟨here.symm,upper⟩]
      exact List.mem_append_right _ (by simp)
    · simp only [ite_eq_right better] at stored
      exact (prior (here ▸ stored)).elim

variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- Each current in-block label has either been advertised successfully
to a neighbor or still has a corresponding local or in-flight frame. -/
theorem work_advertised_at (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (k : Nat) :
    Advertised G b (r.stateAt k) := by
  induction k with
  | zero => exact initial_advertised run.1 oldWithin
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have legal := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | invoke _ x | internal _ x | respond _ x => exact x.elim
      | stop i => exact (live k i t hit).elim
      | send e m => exact advertised_after_send legal ih
      | receive e m => exact advertised_after_receive legal (nodes_running run live k _) ih

theorem drained_block_exact {root : Node}
    (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (exactOld : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    {k : Nat} (drained : WorkDrained G (r.stateAt k)) :
    ∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
      d ≤ b.limit ∧ i ∈ frontier G root d := by
  have oldWithin (i d) (value : old i = some d) := ((exactOld i d).mp value).1
  have coverage := work_advertised_at run live oldWithin k
  refine exact_at_block_boundary b _ (work_sound_at run (fun i d => (exactOld i d).mp) k).1 ?_ ?_
  · intro i d layer radius
    exact (old_label_preserved run i ((exactOld i d).mpr ⟨radius,layer⟩) radius k).1
  · intro e d known lower upper
    have completed := coverage e d known lower upper
    change TargetBound G (r.stateAt k) e d
    simpa [(drained e).1,(drained e).2] using completed

variable [Countable Node] [Countable Edge] [Fintype Edge]

/-- In a fair stop-free initialized block, every process ends with its
exact minimum-hop depth if and only if it lies within the new radius. -/
theorem fair_block_exact {root : Node}
    (fair : r.IsFairExecution (tasks G b old parents)) (live : NoStops r)
    (exactOld : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d) :
    ∃ k, WorkDrained G (r.stateAt k) ∧ (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d := by
  obtain ⟨k,drained,done⟩ := fair_work_drains fair live (fun i d h => ((exactOld i d).mp h).1)
  exact ⟨k,drained,done,drained_block_exact fair.1 live exactOld drained⟩

end DistributedAlgorithms.HybridBFS

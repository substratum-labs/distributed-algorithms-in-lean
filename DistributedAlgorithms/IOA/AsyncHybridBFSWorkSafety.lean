import DistributedAlgorithms.IOA.AsyncHybridBFSWorkSteps

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

omit [DecidableEq Node] [DecidableEq Edge] in
def FrameSound (G : Wiring Node Edge) (root : Node) (b : Block) (e : Edge) (m : Frame) : Prop :=
  m.base = b.base ∧ b.base ≤ m.distance ∧ m.distance < b.limit ∧
    HopWalk G root (G.source e) m.distance

omit [DecidableEq Node] [DecidableEq Edge] in
def WorkSound (G : Wiring Node Edge) (root : Node) (b : Block) (s : Config Node Edge) : Prop :=
  (∀ i d, (node s i).search.distance = some d → HopWalk G root i d ∧ d ≤ b.limit) ∧
  (∀ e m, m ∈ (node s (G.source e)).search.pending e → FrameSound G root b e m) ∧
  (∀ e m, m ∈ transit s e → FrameSound G root b e m)

omit [DecidableEq Edge] in
private theorem advertise_sound {i : Node} {n : Nat} (lower : b.base ≤ n)
    (route : HopWalk G root i n) {e : Edge} (here : G.source e = i)
    {pending : Edge → List Frame} {m : Frame}
    (prior : ∀ f ∈ pending e, FrameSound G root b e f)
    (queued : m ∈ advertise G i b n pending e) :
    FrameSound G root b e m := by
  unfold advertise at queued
  split at queued
  · rename_i eligible
    rw [List.mem_append] at queued
    rcases queued with old | new
    · exact prior _ old
    · simp only [List.mem_singleton] at new
      subst m
      exact ⟨rfl,lower,eligible.2,here.symm ▸ route⟩
  · exact prior _ queued

omit [DecidableEq Edge] in
private theorem receive_pending_sound {e : Edge} {m : Frame} {s : Local Edge}
    (received : FrameSound G root b e m) {d : Edge} (here : G.source d = G.target e)
    (prior : ∀ f ∈ s.pending d, FrameSound G root b d f)
    {f : Frame} (queued : f ∈ (receive G (G.target e) b e m s).pending d) :
    FrameSound G root b d f := by
  simp only [receive] at queued
  split at queued
  · rename_i fits
    exact advertise_sound fits.2.1.le (.extend (e := e) received.2.2.2) here prior queued
  · exact prior _ queued

private theorem initial_sound (s : Config Node Edge)
    (init : (network G b old parents).initial s)
    (exactOld : ∀ i n, old i = some n → n ≤ b.base ∧ i ∈ frontier G root n) :
    WorkSound G root b s := by
  have start (i : Node) : node s i = initial G b old parents i := init (.inl i)
  refine ⟨?_,?_,?_⟩
  · intro i d stored
    rw [start] at stored
    have known : old i = some d := by
      simp only [initial,seed] at stored
      split at stored <;> exact stored
    obtain ⟨le,path,_⟩ := exactOld i d known
    exact ⟨path,le.trans (Nat.le_add_right _ _)⟩
  · intro e m seen
    rw [start] at seen
    simp only [initial,seed] at seen
    split at seen
    · rename_i seedDepth
      obtain ⟨_,route,_⟩ := exactOld (G.source e) b.base seedDepth
      exact advertise_sound le_rfl route rfl (pending := fun _ => []) (by simp) seen
    · simp at seen
  · intro e m queued
    have empty : transit s e = [] := init (.inr e)
    simp [empty] at queued

private theorem step_preserves_sound {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G b old parents).step s a t) (before : WorkSound G root b s) :
    WorkSound G root b t := by
  have action := owner_step move
  cases a with
  | invoke _ x | internal _ x | respond _ x => exact x.elim
  | stop j =>
    obtain ⟨_,post⟩ := action
    simp only [owner] at post
    have saved (i : Node) : (node t i).search = (node s i).search := by
      by_cases same : j = i
      · subst i
        rw [post]
      · rw [other_node move same]
    exact ⟨fun i d stored => before.1 i d (saved i ▸ stored),
      fun d f waiting => before.2.1 d f (saved (G.source d) ▸ waiting),
      fun d f queued => before.2.2 d f ((channel_unchanged move (by simp [trafficPort])) ▸ queued)⟩
  | send e m =>
    obtain ⟨_,_,tail,head,post⟩ := action
    simp only [owner] at head post
    refine ⟨?_,?_,?_⟩
    · intro i d stored
      by_cases here : G.source e = i
      · subst i
        rw [post] at stored
        exact before.1 _ _ stored
      · rw [other_node move here] at stored
        exact before.1 _ _ stored
    · intro d f queued
      by_cases here : G.source e = G.source d
      · rw [← here,post] at queued
        by_cases same : d = e
        · subst d
          have member : f ∈ tail := by simpa using queued
          apply before.2.1
          rw [head]
          exact List.mem_cons_of_mem _ member
        · apply before.2.1
          simpa [Function.update_of_ne same,here] using queued
      · rw [other_node move here] at queued
        exact before.2.1 _ _ queued
    · intro d f queued
      by_cases here : e = d
      · subst d
        rw [sent_appends move,List.mem_append] at queued
        rcases queued with old | new
        · exact before.2.2 _ _ old
        · simp only [List.mem_singleton] at new
          subst f
          exact before.2.1 e m (by rw [head]; simp)
      · rw [channel_unchanged move (by simp [trafficPort,here])] at queued
        exact before.2.2 _ _ queued
  | receive e m =>
    obtain ⟨_,post⟩ := receive_step move
    have packet := before.2.2 e m (by rw [received_removes move]; simp)
    refine ⟨?_,?_,?_⟩
    · intro i d stored
      by_cases here : G.target e = i
      · subst i
        rw [post] at stored
        by_cases stopped : (node s (G.target e)).stopped = true
        · rw [ite_eq_left stopped] at stored
          exact before.1 _ _ stored
        · rw [ite_eq_right stopped] at stored
          exact receive_preserves_walks b e m _ packet.2.2.2 (before.1 _) d stored
      · rw [other_node move here] at stored
        exact before.1 _ _ stored
    · intro d f queued
      by_cases here : G.target e = G.source d
      · rw [← here,post] at queued
        by_cases stopped : (node s (G.target e)).stopped = true
        · rw [ite_eq_left stopped] at queued
          exact before.2.1 d f (here ▸ queued)
        · rw [ite_eq_right stopped] at queued
          exact receive_pending_sound packet here.symm (by rw [here]; exact before.2.1 d) queued
      · rw [other_node move here] at queued
        exact before.2.1 _ _ queued
    · intro d f queued
      by_cases here : e = d
      · subst d
        exact before.2.2 _ _ (by rw [received_removes move]; exact List.mem_cons_of_mem _ queued)
      · rw [channel_unchanged move (by simp [trafficPort,here])] at queued
        exact before.2.2 _ _ queued

variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- Every stored or in-flight label has a rooted walk of the advertised
length. Every packet retains the block tag, even across unrelated traffic. -/
theorem work_sound_at (run : r.IsExecution (network G b old parents))
    (exactOld : ∀ i n, old i = some n → n ≤ b.base ∧ i ∈ frontier G root n) (k : Nat) :
    WorkSound G root b (r.stateAt k) := by
  induction k with
  | zero => exact initial_sound _ run.1 exactOld
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact step_preserves_sound (run.2 _ _ _ hit) ih

end DistributedAlgorithms.HybridBFS

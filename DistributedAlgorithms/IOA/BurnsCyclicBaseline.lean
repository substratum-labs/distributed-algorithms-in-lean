import DistributedAlgorithms.IOA.BurnsRegionTransport
import DistributedAlgorithms.IOA.BurnsSilentOutput
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace DistributedAlgorithms.Burns

open scoped BigOperators

open IOA
open PointToPoint (Component)
open DistributedAlgorithms.Ring

variable {State Message Private : Type}
variable {P : Protocol State Message Private}
variable {w k : Nat}

def blockCoordinates (w k : Nat) : Fin k × Fin w ≃ Fin (w*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k w))

def place (block : Fin k) (localPos : Fin w) : Fin (w*k) :=
  blockCoordinates w k (block,localPos)

theorem place_value (block : Fin k) (localPos : Fin w) :
    (place block localPos).val = w*block.val + localPos.val := by
  change localPos.val + w*block.val = _
  omega

theorem place_injective (block : Fin k) : Function.Injective (place (w := w) block) := by
  intro i j same
  exact congrArg Prod.snd ((blockCoordinates w k).injective same)

theorem places_disjoint {a b : Fin k} (different : a ≠ b) (i j : Fin w) :
    place a i ≠ place b j := by
  intro same
  exact different (congrArg Prod.fst ((blockCoordinates w k).injective same))

theorem place_is_cyclic [NeZero (w*k)] (positive : 0 < w) (block : Fin k) (i : Fin w) :
    place block i = cyclicEmbedding (blockStart w positive block) i := by
  apply Fin.ext
  rw [place_value]
  change w*block.val+i.val = (w*block.val+i.val) % (w*k)
  have bound := (place block i).isLt
  rw [place_value] at bound
  exact (Nat.mod_eq_of_lt bound).symm

theorem place_preserves_target [NeZero w] [NeZero (w*k)] (j : Fin k) (e : Edge (Fin w))
    (inside : insideLine e) :
    ringTarget (mapEdge (place j) e) = place j (ringTarget e) := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne w)
  have embedding : place (w := w) j = cyclicEmbedding (blockStart w pos j) :=
    funext (place_is_cyclic pos j)
  rw [embedding]
  exact cyclic_embedding_preserves_target _ _ inside

structure LineHistory (P : Protocol State Message Private) (w : Nat) [NeZero w] where
  uid : Fin w → Nat
  initialState : Config (Fin w) State Message
  endState : Config (Fin w) State Message
  actions : List (Act (Fin w) Message Private)
  starts : (network P ringTarget uid).initial initialState
  run : Execution (network P ringTarget uid) initialState actions endState
  quiet : ∀ a ∈ actions, boundaryQuiet insideLine a

variable [NeZero w] [NeZero (w*k)]

def cyclicIDs (lines : Fin k → LineHistory P w) (i : Fin (w*k)) : Nat :=
  let z := (blockCoordinates w k).symm i
  (lines z.1).uid z.2

omit [NeZero (w*k)] in
@[simp] theorem cyclic_ids_place (lines : Fin k → LineHistory P w) (j : Fin k) (i : Fin w) :
    cyclicIDs lines (place j i) = (lines j).uid i := by
  simp [cyclicIDs,place]

omit [NeZero (w*k)] in
theorem cyclic_ids_injective (lines : Fin k → LineHistory P w)
    (distinct : Function.Injective (fun z : Fin k × Fin w => (lines z.1).uid z.2)) :
    Function.Injective (cyclicIDs lines) := by
  intro x y same
  exact (blockCoordinates w k).symm.injective (distinct same)

def blockConfig (blocks : Fin k → Config (Fin w) State Message) :
    Config (Fin (w*k)) State Message
  | .inl p =>
    let z := (blockCoordinates w k).symm p
    node (blocks z.1) z.2
  | .inr e =>
    let z := (blockCoordinates w k).symm e.1
    queue (blocks z.1) (z.2,e.2)

omit [NeZero w] [NeZero (w*k)] in
theorem block_config_image (blocks : Fin k → Config (Fin w) State Message) (j : Fin k)
    (c : Component (Fin w) (Edge (Fin w))) :
    blockConfig blocks (mapComponent (place j) c) =
      imageState (place j) c (blocks j c) := by
  cases c with
  | inl i =>
    change node (blocks ((blockCoordinates w k).symm (place j i)).1)
      ((blockCoordinates w k).symm (place j i)).2 = node (blocks j) i
    simp [place]
  | inr e =>
    obtain ⟨i,d⟩ := e
    change queue (blocks ((blockCoordinates w k).symm (place j i)).1)
      (((blockCoordinates w k).symm (place j i)).2,d) = queue (blocks j) (i,d)
    simp [place]

omit [NeZero w] [NeZero (w*k)] in
theorem block_config_node (blocks : Fin k → Config (Fin w) State Message) (j : Fin k) (i : Fin w) :
    node (blockConfig blocks) (place j i) = node (blocks j) i :=
  block_config_image blocks j (.inl i)

omit [NeZero w] [NeZero (w*k)] in
theorem block_config_queue (blocks : Fin k → Config (Fin w) State Message) (j : Fin k) (e : Edge (Fin w)) :
    queue (blockConfig blocks) (mapEdge (place j) e) = queue (blocks j) e :=
  block_config_image blocks j (.inr e)

omit [NeZero w] [NeZero (w*k)] in
private theorem components_covered (c : Component (Fin (w*k)) (Edge (Fin (w*k)))) :
    ∃ j old, c = mapComponent (place (w := w) j) old := by
  cases c with
  | inl i =>
    obtain ⟨⟨j,p⟩,here⟩ := (blockCoordinates w k).surjective i
    subst i
    exact ⟨j,.inl p,rfl⟩
  | inr e =>
    obtain ⟨i,d⟩ := e
    obtain ⟨⟨j,p⟩,here⟩ := (blockCoordinates w k).surjective i
    subst i
    exact ⟨j,.inr (p,d),rfl⟩

omit [NeZero w] [NeZero (w*k)] in
private theorem overlay_block (blocks : Fin k → Config (Fin w) State Message) (j : Fin k)
    (s : Config (Fin w) State Message) :
    overlay (place j) s (blockConfig blocks) = blockConfig (Function.update blocks j s) := by
  funext c
  obtain ⟨b,old,rfl⟩ := components_covered c
  rw [block_config_image]
  by_cases same : b = j
  · subst b
    rw [Function.update_self]
    exact overlay_image (place_injective j) s (blockConfig blocks) old
  · rw [Function.update_of_ne same]
    cases old with
    | inl i =>
      rw [← block_config_image blocks]
      exact overlay_other_node s _ (fun ⟨p,eq⟩ => places_disjoint (Ne.symm same) p i eq)
    | inr e =>
      rw [← block_config_image blocks]
      exact overlay_other_queue s _ (fun ⟨p,eq⟩ => places_disjoint (Ne.symm same) p e.1 eq)

private theorem blocks_initialized (lines : Fin k → LineHistory P w) :
    (network P ringTarget (cyclicIDs lines)).initial (blockConfig (fun j => (lines j).initialState)) := by
  intro c
  obtain ⟨j,old,rfl⟩ := components_covered c
  cases old with
  | inl i =>
    change P.initial (cyclicIDs lines (place j i)) (node (blockConfig _) (place j i))
    rw [cyclic_ids_place,block_config_node]
    exact (lines j).starts (.inl i)
  | inr e =>
    change queue (blockConfig _) (mapEdge (place j) e) = []
    rw [block_config_queue]
    exact (lines j).starts (.inr e)

def activeBlocks (lines : Fin k → LineHistory P w) (done : Finset (Fin k)) :
    Fin k → Config (Fin w) State Message :=
  fun j => if j ∈ done then (lines j).endState else (lines j).initialState

private theorem append_fragment {S A : Type} {sys : Automaton S A} {s t u : S} {a b : List A}
    (first : Execution sys s a t) (second : Execution sys t b u) :
    Execution sys s (a++b) u := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

private theorem replay_blocks (lines : Fin k → LineHistory P w) (done : Finset (Fin k)) :
    ∃ trace : List (Act (Fin (w*k)) Message Private),
      Execution (network P ringTarget (cyclicIDs lines))
        (blockConfig (fun j => (lines j).initialState)) trace (blockConfig (activeBlocks lines done)) ∧
      sends trace = ∑ j ∈ done, sends (lines j).actions ∧
      (∀ a, a ∈ trace ↔ ∃ j ∈ done, ∃ b ∈ (lines j).actions, mapAction (place j) b = a) := by
  classical
  induction done using Finset.induction_on with
  | empty =>
    refine ⟨[],?_,by simp [sends],by simp⟩
    have start : activeBlocks lines ∅ = fun j => (lines j).initialState := by
      funext j
      simp [activeBlocks]
    rw [start]
    exact .nil _
  | @insert j done fresh ih =>
    obtain ⟨a,first,sendsA,eventsA⟩ := ih
    let line := lines j
    let b := line.actions.map (mapAction (place j))
    have moves := replay_execution (ids' := cyclicIDs lines) (place_injective j)
      (place_preserves_target j) line.run line.quiet (blockConfig (activeBlocks lines done))
    have before : Function.update (activeBlocks lines done) j line.initialState = activeBlocks lines done := by
      funext p
      by_cases same : p = j
      · subst p
        simp [activeBlocks,fresh,line]
      · simp [same]
    have after : Function.update (activeBlocks lines done) j line.endState =
        activeBlocks lines (insert j done) := by
      funext p
      by_cases same : p = j
      · subst p
        simp [activeBlocks,line]
      · simp [activeBlocks,same]
    rw [overlay_block,overlay_block,before,after] at moves
    refine ⟨a++b,append_fragment first moves,?_,?_⟩
    · rw [sends_append,sendsA]
      simp [b,line,Finset.sum_insert fresh,Nat.add_comm]
    · intro act
      rw [List.mem_append,eventsA]
      constructor
      · rintro (⟨p,played,x,member,eq⟩ | latest)
        · exact ⟨p,Finset.mem_insert_of_mem played,x,member,eq⟩
        · obtain ⟨x,member,eq⟩ := List.mem_map.mp latest
          exact ⟨j,Finset.mem_insert_self _ _,x,member,eq⟩
      · rintro ⟨p,played,x,member,eq⟩
        rcases Finset.mem_insert.mp played with same | old
        · subst p
          exact Or.inr (List.mem_map.mpr ⟨x,member,eq⟩)
        · exact Or.inl ⟨p,old,x,member,eq⟩

/-- Arrange any finite number of independent open-line histories around a
ring. This constructs one initialized execution preserving exactly all
original events and every block's terminal process and FIFO states. -/
theorem cyclic_baseline (lines : Fin k → LineHistory P w) :
    ∃ trace : List (Act (Fin (w*k)) Message Private),
      (network P ringTarget (cyclicIDs lines)).initial (blockConfig (fun j => (lines j).initialState)) ∧
      Execution (network P ringTarget (cyclicIDs lines))
        (blockConfig (fun j => (lines j).initialState)) trace (blockConfig (fun j => (lines j).endState)) ∧
      sends trace = ∑ j : Fin k, sends (lines j).actions ∧
      (∀ a, a ∈ trace ↔ ∃ j, ∃ b ∈ (lines j).actions, mapAction (place j) b = a) := by
  obtain ⟨a,run,count,events⟩ := replay_blocks lines Finset.univ
  refine ⟨a,blocks_initialized lines,?_,count,?_⟩
  · have finish : activeBlocks lines Finset.univ = fun j => (lines j).endState := by
      funext j
      simp [activeBlocks]
    rwa [finish] at run
  · simpa only [Finset.mem_univ,true_and] using events

def sourceBlock (i : Fin (w*k)) : Fin k := ((blockCoordinates w k).symm i).1

omit [NeZero w] [NeZero (w*k)] in
theorem source_block_place (j : Fin k) (i : Fin w) : sourceBlock (place j i) = j := by
  simp [sourceBlock,place]

/-- A baseline delivers only messages internal to an original line. Its
old boundary packets remain queued even after the physical ring is closed. -/
theorem baseline_respects_original_cuts (lines : Fin k → LineHistory P w)
    {trace : List (Act (Fin (w*k)) Message Private)}
    (events : ∀ a ∈ trace, ∃ j, ∃ b ∈ (lines j).actions, mapAction (place j) b = a) :
    ∀ act ∈ trace, boundaryQuiet (fun e => sourceBlock e.1 = sourceBlock (ringTarget e)) act := by
  intro act member
  obtain ⟨j,b,h,rfl⟩ := events act member
  have legal := (lines j).quiet b h
  cases b with
  | receive e msg =>
    change sourceBlock (place j e.1) = sourceBlock (ringTarget (mapEdge (place j) e))
    rw [place_preserves_target j e legal,source_block_place,source_block_place]
  | stop i => exact legal
  | invoke _ x => exact x.elim
  | send | respond | internal => trivial

omit [NeZero (w*k)] in
theorem baseline_announcements (lines : Fin k → LineHistory P w)
    {trace : List (Act (Fin (w*k)) Message Private)}
    (events : ∀ a, a ∈ trace ↔ ∃ j, ∃ b ∈ (lines j).actions, mapAction (place j) b = a)
    (j : Fin k) (i : Fin w) :
    .respond (place j i) () ∈ trace ↔ .respond i () ∈ (lines j).actions := by
  constructor
  · intro event
    obtain ⟨p,b,original,mapped⟩ := (events _).1 event
    cases b with
    | respond v result =>
      cases result
      change (.respond (place p v) () : Act (Fin (w*k)) Message Private) = .respond (place j i) () at mapped
      have positions := (PointToPoint.Action.respond.inj mapped).1
      have coords := (blockCoordinates w k).injective positions
      obtain rfl := congrArg Prod.fst coords
      obtain rfl := congrArg Prod.snd coords
      exact original
    | invoke | stop | internal | send | receive => cases mapped
  · intro member
    exact (events _).2 ⟨j,.respond i (),member,rfl⟩

omit [NeZero (w*k)] in
/-- Every node of the assembled baseline comes from exactly one original
line. Its inability to initiate a new send carries over unchanged. -/
theorem baseline_nodes_blocked (lines : Fin k → LineHistory P w)
    (blocked : ∀ j i, ¬ CanSendLocally P (node (lines j).endState i)) :
    ∀ p, ¬ CanSendLocally P (node (blockConfig (fun j => (lines j).endState)) p) := by
  intro p
  obtain ⟨⟨j,i⟩,eq⟩ := (blockCoordinates w k).surjective p
  rw [← eq]
  change ¬ CanSendLocally P (node (blockConfig (fun j => (lines j).endState)) (place j i))
  rw [block_config_node]
  exact blocked j i

omit [NeZero w] in
/-- Relative block coordinates commute with cyclic placement. In particular
the second line of a pair rooted at the last block is placed at block zero. -/
theorem place_cyclic_block {count : Nat} [NeZero k] (positive : 0 < w)
    (start : Fin k) (j : Fin count) (i : Fin w) :
    cyclicEmbedding (blockStart w positive start) (place j i) =
      place (advance start j.val) i := by
  apply Fin.ext
  change (w*start.val+(place j i).val) % (w*k) = (place (advance start j.val) i).val
  rw [place_value,place_value]
  change (w*start.val+(w*j.val+i.val)) % (w*k) = w*((start.val+j.val)%k)+i.val
  rw [← Nat.add_assoc,← Nat.mul_add,← Nat.mod_add_mod,Nat.mul_mod_mul_left]
  apply Nat.mod_eq_of_lt
  have bound := (place (advance start j.val) i).isLt
  rw [place_value] at bound
  exact bound

def consecutiveLines [NeZero k] (lines : Fin k → LineHistory P w)
    (start : Fin k) (j : Fin 2) : LineHistory P w :=
  lines (advance start j.val)

/-- Ordered pair and destination share the same exact start components.
The comparison includes old boundary FIFO contents, not just local states. -/
theorem consecutive_pair_state_agrees [NeZero k] (positive : 0 < w)
    (lines : Fin k → LineHistory P w) (start : Fin k)
    (c : Component (Fin (w*2)) (Edge (Fin (w*2)))) :
    let f := cyclicEmbedding (m := w*2) (blockStart w positive start)
    blockConfig (fun j => (lines j).endState) (mapComponent f c) =
      imageState f c (blockConfig (fun j => (consecutiveLines lines start j).endState) c) := by
  obtain ⟨j,old,rfl⟩ := components_covered c
  cases old with
  | inl p =>
    change node (blockConfig (fun j => (lines j).endState))
      (cyclicEmbedding (blockStart w positive start) (place (k := 2) j p)) =
      node (blockConfig (fun j => (consecutiveLines lines start j).endState)) (place j p)
    rw [place_cyclic_block positive,block_config_node,block_config_node]
    rfl
  | inr e =>
    obtain ⟨p,d⟩ := e
    change queue (blockConfig (fun j => (lines j).endState))
      (cyclicEmbedding (blockStart w positive start) (place (k := 2) j p),d) =
      queue (blockConfig (fun j => (consecutiveLines lines start j).endState)) (mapEdge (place j) (p,d))
    rw [place_cyclic_block positive]
    exact (block_config_queue (fun j => (lines j).endState) (advance start j.val) (p,d)).trans
      (block_config_queue (fun j => (consecutiveLines lines start j).endState) j (p,d)).symm

omit [NeZero w] in
/-- Shift the block partition through a fixed offset to center the cells
on seams. Every vertex belongs to one such cell, including across zero. -/
theorem cyclic_windows_cover (positive : 0 < w) {offset : Nat} (small : offset ≤ w)
    (p : Fin (w*k)) :
    ∃ (j : Fin k) (i : Fin (w*2)), offset ≤ i.val ∧ i.val < offset+w ∧
      cyclicEmbedding (blockStart w positive j) i = p := by
  obtain ⟨v,rfl⟩ := advance_onto p offset
  obtain ⟨⟨j,x⟩,rfl⟩ := (blockCoordinates w k).surjective v
  have bound := x.isLt
  let i : Fin (w*2) := ⟨offset+x.val,by omega⟩
  refine ⟨j,i,by dsimp [i]; omega,by dsimp [i]; omega,?_⟩
  apply Fin.ext
  change (w*j.val+(offset+x.val)) % (w*k) = ((place j x).val+offset) % (w*k)
  rw [place_value]
  congr 1
  omega

private theorem advance_prev_one {size : Nat} [NeZero size] (i : Fin size) :
    advance (prev i) 1 = i := by
  have positive := Nat.pos_of_ne_zero (NeZero.ne size)
  rw [prev,advance_add,show size-1+1 = size by omega,advance_lap]

omit [NeZero w] in
/-- Every originally external queue belongs to the seam at one of its
source line's ends. In the ordered two-line model of that seam, the
queue's source is one of the two middle vertices. -/
theorem old_cut_owned_by_seam [NeZero k] (positive : 0 < w) (j : Fin k)
    (e : Edge (Fin w)) (cut : ¬ insideLine e) :
    ∃ (seam : Fin k) (source : Fin (w*2)),
      (source.val = w-1 ∨ source.val = w) ∧
      cyclicEmbedding (blockStart w positive seam) source = place j e.1 := by
  obtain ⟨i,d⟩ := e
  have bounded := i.isLt
  cases d with
  | left =>
    change ¬ 0 < i.val at cut
    let source := place (0+1 : Fin 2) i
    have value : source.val = w := by
      change (place (1 : Fin 2) i).val = w
      rw [place_value]
      omega
    refine ⟨prev j,source,Or.inr value,?_⟩
    change cyclicEmbedding (blockStart w positive (prev j)) (place (1 : Fin 2) i) = place j i
    rw [place_cyclic_block positive]
    change place (advance (prev j) 1) i = place j i
    rw [advance_prev_one]
  | right =>
    change ¬ i.val+1 < w at cut
    let source := place (0 : Fin 2) i
    have value : source.val = w-1 := by
      change (place (0 : Fin 2) i).val = w-1
      rw [place_value]
      omega
    refine ⟨j,source,Or.inl value,?_⟩
    change cyclicEmbedding (blockStart w positive j) (place (0 : Fin 2) i) = place j i
    rw [place_cyclic_block positive]
    change place (advance j 0) i = place j i
    rw [advance_zero]

/-- A potentially nonempty queue of a baseline made of drained lines is
owned by a middle vertex in an ordered adjacent pair. -/
theorem nonempty_baseline_queue_owned_by_seam [NeZero k] (positive : 0 < w)
    (lines : Fin k → LineHistory P w)
    (emptyInterior : ∀ j e, insideLine e → queue (lines j).endState e = [])
    {edge : Edge (Fin (w*k))}
    (occupied : queue (blockConfig (fun j => (lines j).endState)) edge ≠ []) :
    ∃ (seam : Fin k) (source : Fin (w*2)),
      (source.val = w-1 ∨ source.val = w) ∧
      cyclicEmbedding (blockStart w positive seam) source = edge.1 := by
  obtain ⟨p,d⟩ := edge
  obtain ⟨⟨j,i⟩,here⟩ := (blockCoordinates w k).surjective p
  subst p
  change queue (blockConfig (fun j => (lines j).endState)) (mapEdge (place j) (i,d)) ≠ [] at occupied
  rw [block_config_queue] at occupied
  exact old_cut_owned_by_seam positive j (i,d) (fun inside => occupied (emptyInterior j (i,d) inside))

omit [NeZero w] [NeZero (w*k)] in
theorem place_preserves_inside (j : Fin k) (e : Edge (Fin w)) (inside : insideLine e) :
    insideLine (mapEdge (place j) e) := by
  obtain ⟨i,d⟩ := e
  cases d with
  | left =>
    change 0 < i.val at inside
    change 0 < (place j i).val
    rw [place_value]
    omega
  | right =>
    change i.val+1 < w at inside
    change (place j i).val+1 < w*k
    have next := Nat.mul_le_mul_left w (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ] at next
    rw [place_value]
    omega

omit [NeZero (w*k)] in
theorem baseline_keeps_outer_cut (lines : Fin k → LineHistory P w)
    {trace : List (Act (Fin (w*k)) Message Private)}
    (events : ∀ a ∈ trace, ∃ j, ∃ b ∈ (lines j).actions, mapAction (place j) b = a) :
    ∀ a ∈ trace, boundaryQuiet insideLine a := by
  intro a before
  obtain ⟨j,b,member,rfl⟩ := events a before
  have quiet := (lines j).quiet b member
  cases b with
  | receive edge msg => exact place_preserves_inside j edge quiet
  | stop i => exact quiet
  | invoke _ x => exact x.elim
  | send | respond | internal => trivial

omit [NeZero (w*k)] in
/-- In a baseline made of two drained original lines, standing interior
messages can occur only on the shared seam indexed by `w-1`. -/
theorem two_line_baseline_drained_except_seam [NeZero (w*2)]
    (lines : Fin 2 → LineHistory P w)
    (interior : ∀ j e, insideLine e → queue (lines j).endState e = [])
    {edge : Edge (Fin (w*2))} (allowed : insideLine edge) (away : cutIndex edge ≠ w-1) :
    queue (blockConfig (fun j => (lines j).endState)) edge = [] := by
  obtain ⟨p,d⟩ := edge
  obtain ⟨⟨j,i⟩,here⟩ := (blockCoordinates w 2).surjective p
  subst p
  change queue (blockConfig (fun j => (lines j).endState)) (mapEdge (place j) (i,d)) = []
  rw [block_config_queue]
  apply interior j (i,d)
  by_contra exterior
  apply away
  have size := Nat.pos_of_ne_zero (NeZero.ne w)
  have boundJ := j.isLt
  have boundI := i.isLt
  cases d with
  | left =>
    change ¬ 0 < i.val at exterior
    change 0 < (place j i).val at allowed
    rw [place_value] at allowed
    have jOne : j.val = 1 := by
      by_contra h
      have jZero : j.val = 0 := by omega
      simp [jZero,show i.val = 0 by omega] at allowed
    have pVal : (place j i).val = w := by simp [place_value,jOne,show i.val = 0 by omega]
    change min (place j i).val (((place j i).val+(w*2-1)) % (w*2)) = w-1
    rw [pVal,show w+(w*2-1) = (w-1)+w*2 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  | right =>
    change ¬ i.val+1 < w at exterior
    change (place j i).val+1 < w*2 at allowed
    rw [place_value] at allowed
    have jZero : j.val = 0 := by
      by_contra h
      have jOne : j.val = 1 := by omega
      simp [jOne] at allowed
      omega
    have pVal : (place j i).val = w-1 := by
      simp only [place_value,jZero,Nat.mul_zero,Nat.zero_add]
      omega
    change min (place j i).val (((place j i).val+1) % (w*2)) = w-1
    rw [pVal,Nat.mod_eq_of_lt (by omega)]
    omega

end DistributedAlgorithms.Burns

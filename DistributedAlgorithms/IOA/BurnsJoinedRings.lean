import DistributedAlgorithms.IOA.BurnsCyclicBaseline
import DistributedAlgorithms.IOA.BurnsSeamAssembly

namespace DistributedAlgorithms.Burns

open scoped BigOperators
open IOA
open PointToPoint (Component)

variable {State Message Private : Type}
variable {P : Protocol State Message Private}
variable {h k : Nat} [NeZero (2*h)] [NeZero (2*h*2)]

structure BoundedSeam (P : Protocol State Message Private)
    (lines : Fin 2 → LineHistory P (2*h)) where
  tail : List (Act (Fin (2*h*2)) Message Private)
  finish : Config (Fin (2*h*2)) State Message
  left : Nat
  right : Nat
  leftLo : h-1 ≤ left
  leftHi : left < 2*h-1
  rightLo : 2*h ≤ right
  rightHi : right < 3*h
  run : Execution (network P ringTarget (cyclicIDs lines))
    (blockConfig (fun j => (lines j).endState)) tail finish
  quiet : ∀ a ∈ tail, boundaryQuiet insideLine a
  confined : ∀ a ∈ tail, staysWithin (betweenCuts left right) ringTarget a
  drained : ∀ e, insideLine e → queue finish e = []
  blocked : ∀ i, ¬ CanSendLocally P (node finish i)

/-- A low-cost ordered join yields a reusable seam on the canonical
paired baseline of the given original line executions. -/
theorem bounded_seam_for_pair (lines : Fin 2 → LineHistory P (2*h)) {baseline : Nat}
    (many : baseline ≤ ∑ j : Fin 2, sends (lines j).actions)
    (drained : ∀ j e, insideLine e → queue (lines j).endState e = [])
    (bounded : ¬ LineCost P (cyclicIDs lines) (baseline+h)) :
    Nonempty (BoundedSeam P lines) := by
  obtain ⟨prefixTrace,initial,run,count,events⟩ := cyclic_baseline lines
  have legal := baseline_keeps_outer_cut lines (fun a member => (events a).1 member)
  have empty := fun e inside outside => two_line_baseline_drained_except_seam lines drained
    (edge := e) inside outside
  obtain ⟨t,a,l,r,execution,allowed,_,leftLo,leftHi,rightLo,rightHi,confined,_,finishEmpty,noMore⟩ :=
    bounded_join_isolates_seam initial run legal (count ▸ many) empty bounded
  exact ⟨⟨a,t,l,r,leftLo,leftHi,rightLo,rightHi,execution,allowed,confined,finishEmpty,
    fun i => local_blocked_by_open_saturation (i := i) noMore⟩⟩

section WholeRing

variable [NeZero k] [NeZero (2*h*k)]

noncomputable def pieceFor (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h)) (j : Fin k)
    (witness : BoundedSeam P (consecutiveLines lines j)) :
    SeamPiece P ringTarget (cyclicIDs lines) (blockConfig (fun j => (lines j).endState)) := by
  let F := cyclicEmbedding (m := 2*h*2) (blockStart (2*h) (Nat.pos_of_ne_zero (NeZero.ne _)) j)
  have inj : Function.Injective F :=
    cyclic_embedding_injective (Nat.mul_le_mul_left _ enoughBlocks) _
  exact embeddedPiece (f := F) inj witness.run witness.confined
    (fun e msg hit _ => cyclic_embedding_preserves_target _ e (witness.quiet (.receive e msg) hit))
    (fun i hit => witness.quiet (.stop i) hit)
    (fun c _ => consecutive_pair_state_agrees (Nat.pos_of_ne_zero (NeZero.ne _)) lines j c)

private theorem piece_owns_iff (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h)) {j : Fin k}
    (witness : BoundedSeam P (consecutiveLines lines j)) {i : Fin (2*h*k)} :
    (pieceFor enoughBlocks lines j witness).owned i = true ↔
      ∃ p : Fin (2*h*2), cyclicEmbedding (blockStart (2*h)
        (Nat.pos_of_ne_zero (NeZero.ne (2*h))) j) p = i ∧
        betweenCuts witness.left witness.right p = true := by
  exact image_region_iff

private theorem piece_window_disjoint (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h))
    (witnesses : ∀ j, BoundedSeam P (consecutiveLines lines j))
    (i j : Fin k) (different : i ≠ j) (v : Fin (2*h*k))
    (first : (pieceFor enoughBlocks lines i (witnesses i)).owned v = true) :
    (pieceFor enoughBlocks lines j (witnesses j)).owned v = false := by
  cases active : (pieceFor enoughBlocks lines j (witnesses j)).owned v
  · rfl
  · exfalso
    obtain ⟨x,xMap,xIn⟩ := (piece_owns_iff enoughBlocks lines (witnesses i)).mp first
    obtain ⟨y,yMap,yIn⟩ := (piece_owns_iff enoughBlocks lines (witnesses j)).mp active
    obtain ⟨xLo,xHi⟩ := clipped_node_in_window (witnesses i).leftLo (witnesses i).rightHi xIn
    obtain ⟨yLo,yHi⟩ := clipped_node_in_window (witnesses j).leftLo (witnesses j).rightHi yIn
    have widthPos := Nat.pos_of_ne_zero (NeZero.ne (2*h))
    have wide := Nat.mul_le_mul_left (2*h) enoughBlocks
    exact different (cyclic_seam_windows_disjoint widthPos (by omega)
      xLo (by omega) yLo (by omega) (xMap.trans yMap.symm))

private theorem piece_queues_empty (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h)) (j : Fin k)
    (seam : BoundedSeam P (consecutiveLines lines j)) (e : Edge (Fin (2*h*k)))
    (chosen : (pieceFor enoughBlocks lines j seam).owned e.1 = true) :
    queue (pieceFor enoughBlocks lines j seam).finish e = [] := by
  obtain ⟨p,mapped,on⟩ := (piece_owns_iff enoughBlocks lines seam).mp chosen
  obtain ⟨v,d⟩ := e
  change cyclicEmbedding (blockStart (2*h) (Nat.pos_of_ne_zero (NeZero.ne (2*h))) j) p = v at mapped
  subst v
  let f := cyclicEmbedding (m := 2*h*2) (blockStart (2*h) (Nat.pos_of_ne_zero (NeZero.ne (2*h))) j)
  have inj : Function.Injective f := cyclic_embedding_injective (Nat.mul_le_mul_left _ enoughBlocks) _
  change queue (overlayRegion f (betweenCuts seam.left seam.right) seam.finish _) (mapEdge f (p,d)) = []
  exact (overlay_region_inside_queue inj (e := (p,d)) on seam.finish _).trans
    (seam.drained (p,d) (clipped_queue_is_interior seam.leftLo seam.rightHi on))

private theorem piece_nodes_blocked (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h)) (j : Fin k)
    (seam : BoundedSeam P (consecutiveLines lines j)) (i : Fin (2*h*k))
    (chosen : (pieceFor enoughBlocks lines j seam).owned i = true) :
    ¬ CanSendLocally P (node (pieceFor enoughBlocks lines j seam).finish i) := by
  obtain ⟨p,mapped,on⟩ := (piece_owns_iff enoughBlocks lines seam).mp chosen
  subst i
  let f := cyclicEmbedding (m := 2*h*2) (blockStart (2*h) (Nat.pos_of_ne_zero (NeZero.ne (2*h))) j)
  have inj : Function.Injective f := cyclic_embedding_injective (Nat.mul_le_mul_left _ enoughBlocks) _
  change ¬ CanSendLocally P (node (overlayRegion f (betweenCuts seam.left seam.right) seam.finish _) (f p))
  rw [overlay_region_inside_node inj on]
  exact seam.blocked p

structure RecombinedRing (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h))
    (witnesses : ∀ j, BoundedSeam P (consecutiveLines lines j)) where
  finish : Config (Fin (2*h*k)) State Message
  prefixTrace : List (Act (Fin (2*h*k)) Message Private)
  tail : List (Act (Fin (2*h*k)) Message Private)
  initial : (network P ringTarget (cyclicIDs lines)).initial (blockConfig (fun j => (lines j).initialState))
  run : Execution (network P ringTarget (cyclicIDs lines)) (blockConfig (fun j => (lines j).initialState))
    (prefixTrace ++ tail) finish
  noStops : NoStopsIn (prefixTrace ++ tail)
  empty : ∀ e, queue finish e = []
  blocked : ∀ i, ¬ CanSendLocally P (node finish i)
  originalAnnouncements : ∀ j i,
    .respond (place j i) () ∈ prefixTrace ↔ .respond i () ∈ (lines j).actions
  seamEvents : ∀ a, a ∈ tail ↔ ∃ j, a ∈ (pieceFor enoughBlocks lines j (witnesses j)).trace
  updated : ∀ j c, (pieceFor enoughBlocks lines j (witnesses j)).owned (componentNode c) = true →
    finish c = (pieceFor enoughBlocks lines j (witnesses j)).finish c
  untouched : ∀ c, (∀ j, (pieceFor enoughBlocks lines j (witnesses j)).owned (componentNode c) = false) →
    finish c = blockConfig (fun j => (lines j).endState) c

/-- Replaying one supplied bounded seam per adjacent pair on a common
cyclic baseline produces an actual initialized ring prefix. All queues
end empty and every endpoint's local state excludes further sends. -/
theorem close_bounded_seams (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h))
    (drained : ∀ j e, insideLine e → queue (lines j).endState e = [])
    (blocked : ∀ j i, ¬ CanSendLocally P (node (lines j).endState i))
    (witnesses : ∀ j, BoundedSeam P (consecutiveLines lines j)) :
    Nonempty (RecombinedRing enoughBlocks lines witnesses) := by
  obtain ⟨prefixTrace,initial,baseRun,_,events⟩ := cyclic_baseline lines
  let pieces := fun j => pieceFor enoughBlocks lines j (witnesses j)
  have covered (e : Edge (Fin (2*h*k)))
      (occupied : queue (blockConfig (fun j => (lines j).endState)) e ≠ []) :
      ∃ j, (pieces j).owned e.1 = true := by
    obtain ⟨j,p,middle,matchesNode⟩ := nonempty_baseline_queue_owned_by_seam
      (Nat.pos_of_ne_zero (NeZero.ne (2*h))) lines drained occupied
    exact ⟨j,(piece_owns_iff enoughBlocks lines (witnesses j)).mpr
      ⟨p,matchesNode,middle_seam_in_clip (witnesses j).leftHi (witnesses j).rightLo middle⟩⟩
  obtain ⟨t,tail,extension,tailStops,tailEvents,updated,untouched,empty,done⟩ :=
    assemble_silent_destination pieces (piece_window_disjoint enoughBlocks lines witnesses) covered
      (fun j => piece_queues_empty enoughBlocks lines j (witnesses j))
      (baseline_nodes_blocked lines blocked)
      (fun j => piece_nodes_blocked enoughBlocks lines j (witnesses j))
  have prefixStops : NoStopsIn prefixTrace := fun i hit =>
    baseline_keeps_outer_cut lines (fun a member => (events a).mp member) (.stop i) hit
  have combinedStops : NoStopsIn (prefixTrace ++ tail) := by
    intro i occurs
    exact (List.mem_append.mp occurs).elim (prefixStops i) (tailStops i)
  exact ⟨⟨t,prefixTrace,tail,initial,append_run baseRun extension,combinedStops,empty,done,
    baseline_announcements lines events,tailEvents,updated,untouched⟩⟩

def windowCandidate (lines : Fin 2 → LineHistory P (2*h))
    (seam : BoundedSeam P lines) (p : Fin (2*h*2)) : Prop :=
  (∃ j i, place j i = p ∧ .respond i () ∈ (lines j).actions) ∨
  (betweenCuts seam.left seam.right p = true ∧ .respond p () ∈ seam.tail) ∨
  CanAnnounceLocally P
    (node (selectRegion (betweenCuts seam.left seam.right) seam.finish
      (blockConfig (fun j => (lines j).endState))) p)

/-- The history and final local state of a process in a fixed seam window
are determined entirely by its two original line histories and the
reused seam. This also covers vertices outside the selected clip. -/
theorem candidate_from_ordered_pair (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h))
    (witnesses : ∀ j, BoundedSeam P (consecutiveLines lines j))
    (closed : RecombinedRing enoughBlocks lines witnesses) (j : Fin k) (p : Fin (2*h*2))
    (lo : h ≤ p.val) (hi : p.val < 3*h) :
    Candidate P closed.finish (closed.prefixTrace ++ closed.tail)
      (cyclicEmbedding (blockStart (2*h) (Nat.pos_of_ne_zero (NeZero.ne (2*h))) j) p) ↔
      windowCandidate (consecutiveLines lines j) (witnesses j) p := by
  let positive := Nat.pos_of_ne_zero (NeZero.ne (2*h))
  let f := cyclicEmbedding (m := 2*h*2) (blockStart (2*h) positive j)
  let seam := witnesses j
  have inj : Function.Injective f := cyclic_embedding_injective (Nat.mul_le_mul_left _ enoughBlocks) _
  have leftTrace : .respond (f p) () ∈ closed.prefixTrace ↔
      ∃ b u, place b u = p ∧ .respond u () ∈ (consecutiveLines lines j b).actions := by
    obtain ⟨⟨b,u⟩,rfl⟩ := (blockCoordinates (2*h) 2).surjective p
    change .respond (f (place b u)) () ∈ closed.prefixTrace ↔
      ∃ d v, place d v = place b u ∧ .respond v () ∈ (consecutiveLines lines j d).actions
    have same : f (place b u) = place (DistributedAlgorithms.Ring.advance j b.val) u :=
      place_cyclic_block positive j b u
    rw [same,closed.originalAnnouncements]
    constructor
    · intro member
      exact ⟨b,u,rfl,member⟩
    · rintro ⟨d,v,eq,member⟩
      have coordinates := (blockCoordinates (2*h) 2).injective eq
      obtain rfl := congrArg Prod.fst coordinates
      obtain rfl := congrArg Prod.snd coordinates
      exact member
  have partition (other : Fin k) (different : other ≠ j) :
      (pieceFor enoughBlocks lines other (witnesses other)).owned (f p) = false := by
    cases active : (pieceFor enoughBlocks lines other (witnesses other)).owned (f p)
    · rfl
    · exfalso
      obtain ⟨x,position,picked⟩ := (piece_owns_iff enoughBlocks lines (witnesses other)).mp active
      obtain ⟨loX,hiX⟩ := clipped_node_in_window (witnesses other).leftLo (witnesses other).rightHi picked
      have wide := Nat.mul_le_mul_left (2*h) enoughBlocks
      exact different (cyclic_seam_windows_disjoint positive (by omega)
        loX (by omega) lo (by omega) position)
  have seamTrace : .respond (f p) () ∈ closed.tail ↔
      betweenCuts seam.left seam.right p = true ∧ .respond p () ∈ seam.tail := by
    rw [closed.seamEvents]
    constructor
    · rintro ⟨other,event⟩
      let g := cyclicEmbedding (m := 2*h*2) (blockStart (2*h) positive other)
      change .respond (f p) () ∈ ((witnesses other).tail.filter (fun a =>
        betweenCuts (witnesses other).left (witnesses other).right (actionNode a))).map (mapAction g) at event
      obtain ⟨q,mapped,selected,hit⟩ := announcement_mem_region_embedding.mp event
      have same : other = j := by
        by_contra diff
        have yours : (pieceFor enoughBlocks lines other (witnesses other)).owned (f p) = true :=
          (piece_owns_iff enoughBlocks lines (witnesses other)).mpr ⟨q,mapped,selected⟩
        rw [partition other diff] at yours
        cases yours
      subst other
      have eq : q = p := inj mapped
      subst q
      exact ⟨selected,hit⟩
    · rintro ⟨selected,member⟩
      refine ⟨j,?_⟩
      exact announcement_mem_region_embedding.mpr ⟨p,rfl,selected,member⟩
  have endpoint : node closed.finish (f p) =
      node (selectRegion (betweenCuts seam.left seam.right) seam.finish
        (blockConfig (fun b => (consecutiveLines lines j b).endState))) p := by
    cases chosen : betweenCuts seam.left seam.right p
    · have absent (other : Fin k) :
          (pieceFor enoughBlocks lines other (witnesses other)).owned (f p) = false := by
        by_cases same : other = j
        · subst other
          cases openChoice : (pieceFor enoughBlocks lines j (witnesses j)).owned (f p)
          · rfl
          · exfalso
            obtain ⟨q,mapped,selected⟩ := (piece_owns_iff enoughBlocks lines seam).mp openChoice
            have equal : q = p := inj mapped
            subst q
            change betweenCuts seam.left seam.right p = true at selected
            rw [chosen] at selected
            cases selected
        · exact partition other same
      have unmodified : node closed.finish (f p) =
          node (blockConfig (fun j => (lines j).endState)) (f p) :=
        closed.untouched (.inl (f p)) absent
      rw [unmodified]
      exact consecutive_pair_state_agrees positive lines j (.inl p) |>.trans (by
        simp only [selectRegion,componentNode,chosen,Bool.false_eq_true,↓reduceIte]
        rfl)
    · have selected : (pieceFor enoughBlocks lines j seam).owned (f p) = true :=
        (piece_owns_iff enoughBlocks lines seam).mpr ⟨p,rfl,chosen⟩
      have updated : node closed.finish (f p) = node (pieceFor enoughBlocks lines j seam).finish (f p) :=
        closed.updated j (.inl (f p)) selected
      rw [updated]
      have endState : node (pieceFor enoughBlocks lines j seam).finish (f p) = node seam.finish p :=
        overlay_region_inside_node inj chosen _ _
      simp only [selectRegion,node,componentNode,chosen,↓reduceIte]
      exact endState
  change (.respond (f p) () ∈ closed.prefixTrace ++ closed.tail ∨
    CanAnnounceLocally P (node closed.finish (f p))) ↔
    windowCandidate (consecutiveLines lines j) seam p
  rw [List.mem_append,leftTrace,seamTrace,endpoint]
  exact or_assoc

/-- Fair election chooses exactly one seam window of a recombined ring.
The winning window is described entirely by its ordered pair witness. -/
theorem unique_elected_window (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h))
    (witnesses : ∀ j, BoundedSeam P (consecutiveLines lines j))
    (closed : RecombinedRing enoughBlocks lines witnesses)
    (partition : TaskPartition (network P ringTarget (cyclicIDs lines)))
    (live : ∀ r, r.IsFairExecution partition → StopFree r →
      ∃ i m u, r.events.get? m = some (.respond i (),u))
    (safe : ∀ r, r.IsFairExecution partition → StopFree r →
      ∀ i j m n u v, r.events.get? m = some (.respond i (),u) →
        r.events.get? n = some (.respond j (),v) → i = j) :
    ∃! j, ∃ p : Fin (2*h*2), h ≤ p.val ∧ p.val < 3*h ∧
      windowCandidate (consecutiveLines lines j) (witnesses j) p := by
  obtain ⟨i,current,unique⟩ := unique_candidate_after_recombination partition live safe
    closed.initial closed.run closed.noStops closed.empty closed.blocked
  let positive := Nat.pos_of_ne_zero (NeZero.ne (2*h))
  obtain ⟨j,p,lower,upper,placed⟩ := cyclic_windows_cover (offset := h) positive (by omega) i
  have boundP : p.val < 3*h := by omega
  have observed := (candidate_from_ordered_pair enoughBlocks lines witnesses closed j p lower boundP).mp
    (placed.symm ▸ current)
  refine ⟨j,⟨p,lower,boundP,observed⟩,?_⟩
  rintro other ⟨q,qLo,qHi,otherObserved⟩
  have otherCandidate := (candidate_from_ordered_pair enoughBlocks lines witnesses
    closed other q qLo qHi).mpr otherObserved
  have mapped := (unique _ otherCandidate).trans placed.symm
  have expansion := Nat.mul_le_mul_left (2*h) enoughBlocks
  exact cyclic_seam_windows_disjoint positive (by omega) qLo (by omega) lower (by omega) mapped

end WholeRing

end DistributedAlgorithms.Burns

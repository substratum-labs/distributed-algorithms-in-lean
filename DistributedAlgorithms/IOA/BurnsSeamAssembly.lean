import DistributedAlgorithms.IOA.BurnsRegionTransport
import DistributedAlgorithms.IOA.BurnsSilentOutput

namespace DistributedAlgorithms.Burns

open IOA
open PointToPoint (Component)

variable {State Message Private Small Large : Type} [DecidableEq Small] [DecidableEq Large]
variable {P : Protocol State Message Private}
variable {target : Edge Small → Small} {uid : Small → Nat}
variable {target' : Edge Large → Large} {uid' : Large → Nat}

/-- A replayable finite fragment states the exact components it changes.
It can run on any configuration agreeing with the common source on its
footprint, and leaves all other components intact. -/
structure SeamPiece (P : Protocol State Message Private) {Node : Type} [DecidableEq Node]
    (target : Edge Node → Node) (uid : Node → Nat) (base : Config Node State Message) where
  owned : Node → Bool
  finish : Config Node State Message
  trace : List (Act Node Message Private)
  noStops : NoStopsIn trace
  replay : ∀ start, (∀ c, owned (componentNode c) = true → start c = base c) →
    Execution (network P target uid) start trace (selectRegion owned finish start)

omit [DecidableEq Small] [DecidableEq Large] in
noncomputable def imageRegion (f : Small → Large) (region : Small → Bool) (j : Large) : Bool := by
  classical
  exact decide (∃ i, f i = j ∧ region i = true)

omit [DecidableEq Small] [DecidableEq Large] in
theorem image_region_iff {f : Small → Large} {region : Small → Bool} {j : Large} :
    imageRegion f region j = true ↔ ∃ i, f i = j ∧ region i = true := by
  classical
  simp [imageRegion]

omit [DecidableEq Small] [DecidableEq Large] in
private theorem overlay_eq_selected {f : Small → Large} (inj : Function.Injective f)
    {region : Small → Bool} (result : Config Small State Message) (base start : Config Large State Message) :
    overlayRegion f region result start =
      selectRegion (imageRegion f region) (overlayRegion f region result base) start := by
  funext c
  cases c with
  | inl j =>
    cases active : imageRegion f region j with
    | true =>
      obtain ⟨i,rfl,picked⟩ := image_region_iff.mp active
      simp only [selectRegion,componentNode,active,↓reduceIte]
      exact (overlay_region_inside_node inj picked result start).trans
        (overlay_region_inside_node inj picked result base).symm
    | false =>
      simp only [selectRegion,componentNode,active,Bool.false_eq_true,↓reduceIte]
      exact overlay_region_outside_node inj (fun inside => by
        have := image_region_iff.mpr inside
        rw [active] at this
        cases this) result start
  | inr e =>
    obtain ⟨j,d⟩ := e
    cases active : imageRegion f region j with
    | true =>
      obtain ⟨i,rfl,picked⟩ := image_region_iff.mp active
      simp only [selectRegion,componentNode,active,↓reduceIte]
      exact (overlay_region_inside_queue inj (e := (i,d)) picked result start).trans
        (overlay_region_inside_queue inj (e := (i,d)) picked result base).symm
    | false =>
      simp only [selectRegion,componentNode,active,Bool.false_eq_true,↓reduceIte]
      exact overlay_region_outside_queue inj (fun inside => by
        have := image_region_iff.mpr inside
        rw [active] at this
        cases this) result start

/-- A projected source region gives a piece on its destination's common
baseline. Its footprint is independent of the full source block image. -/
noncomputable def embeddedPiece {f : Small → Large} (inj : Function.Injective f)
    {region : Small → Bool} {s t : Config Small State Message} {base : Config Large State Message}
    {a : List (Act Small Message Private)} (run : Execution (network P target uid) s a t)
    (locality : ∀ action ∈ a, staysWithin region target action)
    (receivers : ∀ e msg, .receive e msg ∈ a → region e.1 = true →
      target' (mapEdge f e) = f (target e))
    (noStops : NoStopsIn a)
    (matchBase : ∀ c, region (componentNode c) = true →
      base (mapComponent f c) = imageState f c (s c)) :
    SeamPiece P target' uid' base where
  owned := imageRegion f region
  finish := overlayRegion f region t base
  trace := (a.filter fun act => region (actionNode act)).map (mapAction f)
  noStops := region_embedding_stop_free noStops
  replay start agrees := by
    have componentMatch (c : Component Small (Edge Small)) (active : region (componentNode c) = true) :
        start (mapComponent f c) = imageState f c (s c) := by
      have chosen : imageRegion f region (componentNode (mapComponent f c)) = true := by
        apply image_region_iff.mpr
        exact ⟨componentNode c,by cases c <;> rfl,active⟩
      exact (agrees (mapComponent f c) chosen).trans (matchBase c active)
    rw [← overlay_eq_selected inj]
    exact replay_region_under_embedding inj run locality receivers noStops componentMatch

theorem append_run {S A : Type} {sys : Automaton S A} {s t u : S}
    {a b : List A} (first : Execution sys s a t) (second : Execution sys t b u) :
    Execution sys s (a++b) u := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

omit [DecidableEq Small] in
private theorem assemble_family_of_pieces {Index : Type} [DecidableEq Index]
    {base : Config Large State Message} (pieces : Index → SeamPiece P target' uid' base)
    (disjoint : ∀ i j, i ≠ j → ∀ v, (pieces i).owned v = true → (pieces j).owned v = false)
    (used : Finset Index) :
    ∃ t trace, Execution (network P target' uid') base trace t ∧ NoStopsIn trace ∧
      (∀ a, a ∈ trace ↔ ∃ j ∈ used, a ∈ (pieces j).trace) ∧
      (∀ j ∈ used, ∀ c, (pieces j).owned (componentNode c) = true → t c = (pieces j).finish c) ∧
      (∀ c, (∀ j ∈ used, (pieces j).owned (componentNode c) = false) → t c = base c) := by
  classical
  induction used using Finset.induction_on with
  | empty => exact ⟨base,[],.nil _,by simp [NoStopsIn],by simp,by simp,fun _ _ => rfl⟩
  | @insert j done fresh ih =>
    obtain ⟨mid,a,earlier,earlierStops,events,owned,untouched⟩ := ih
    let t := selectRegion (pieces j).owned (pieces j).finish mid
    have agrees (c : Component Large (Edge Large)) (chosen : (pieces j).owned (componentNode c) = true) :
        mid c = base c := by
      apply untouched
      intro i member
      exact disjoint j i (fun eq => fresh (eq ▸ member)) _ chosen
    have later := (pieces j).replay mid agrees
    refine ⟨t,a++(pieces j).trace,append_run earlier later,?_,?_,?_,?_⟩
    · intro i found
      exact (List.mem_append.mp found).elim (earlierStops i) ((pieces j).noStops i)
    · intro act
      rw [List.mem_append,events]
      constructor
      · rintro (⟨i,member,hit⟩ | newest)
        · exact ⟨i,Finset.mem_insert_of_mem member,hit⟩
        · exact ⟨j,Finset.mem_insert_self _ _,newest⟩
      · rintro ⟨i,member,hit⟩
        rcases Finset.mem_insert.mp member with rfl | prior
        · exact Or.inr hit
        · exact Or.inl ⟨i,prior,hit⟩
    · intro i member c chosen
      rcases Finset.mem_insert.mp member with rfl | prior
      · simp [t,selectRegion,chosen]
      · have other := disjoint i j (fun eq => fresh (eq ▸ prior)) _ chosen
        simpa [t,selectRegion,other] using owned i prior c chosen
    · intro c ignored
      have current := ignored j (Finset.mem_insert_self _ _)
      have earlier : mid c = base c := untouched c (fun i h => ignored i (Finset.mem_insert_of_mem h))
      simpa [t,selectRegion,current] using earlier

omit [DecidableEq Small] in
/-- Compose the actual finite traces of a finite disjoint family. Every
owned node or queue ends at its piece's result. Every untouched component
stays at the common baseline. -/
theorem assemble_seam_pieces {Index : Type} [Fintype Index] [DecidableEq Index]
    {base : Config Large State Message} (pieces : Index → SeamPiece P target' uid' base)
    (disjoint : ∀ i j, i ≠ j → ∀ v, (pieces i).owned v = true → (pieces j).owned v = false) :
    ∃ t trace, Execution (network P target' uid') base trace t ∧ NoStopsIn trace ∧
      (∀ a, a ∈ trace ↔ ∃ j, a ∈ (pieces j).trace) ∧
      (∀ j c, (pieces j).owned (componentNode c) = true → t c = (pieces j).finish c) ∧
      (∀ c, (∀ j, (pieces j).owned (componentNode c) = false) → t c = base c) := by
  simpa only [Finset.mem_univ,true_and,true_implies] using assemble_family_of_pieces pieces disjoint Finset.univ

omit [DecidableEq Small] in
/-- After replay, every queue is empty if all updated queues are empty
and every initially occupied queue was updated. Local send-blocking
likewise holds if it holds for both updated and unchanged nodes. -/
theorem assemble_silent_destination {Index : Type} [Fintype Index] [DecidableEq Index]
    {base : Config Large State Message} (pieces : Index → SeamPiece P target' uid' base)
    (disjoint : ∀ i j, i ≠ j → ∀ v, (pieces i).owned v = true → (pieces j).owned v = false)
    (covered : ∀ e, queue base e ≠ [] → ∃ j, (pieces j).owned e.1 = true)
    (drained : ∀ j e, (pieces j).owned e.1 = true → queue (pieces j).finish e = [])
    (initialBlocked : ∀ i, ¬ CanSendLocally P (node base i))
    (blocked : ∀ j i, (pieces j).owned i = true → ¬ CanSendLocally P (node (pieces j).finish i)) :
    ∃ t trace, Execution (network P target' uid') base trace t ∧ NoStopsIn trace ∧
      (∀ a, a ∈ trace ↔ ∃ j, a ∈ (pieces j).trace) ∧
      (∀ j c, (pieces j).owned (componentNode c) = true → t c = (pieces j).finish c) ∧
      (∀ c, (∀ j, (pieces j).owned (componentNode c) = false) → t c = base c) ∧
      (∀ e, queue t e = []) ∧ (∀ i, ¬ CanSendLocally P (node t i)) := by
  classical
  obtain ⟨t,trace,run,stops,events,updated,untouched⟩ := assemble_seam_pieces pieces disjoint
  have notOwned (v : Large) (outside : ¬ ∃ j, (pieces j).owned v = true) :
      ∀ j, (pieces j).owned v = false := by
    intro j
    cases h : (pieces j).owned v
    · rfl
    · exact (outside ⟨j,h⟩).elim
  refine ⟨t,trace,run,stops,events,updated,untouched,?_,?_⟩
  · intro e
    by_cases active : ∃ j, (pieces j).owned e.1 = true
    · obtain ⟨j,picked⟩ := active
      have eq : queue t e = queue (pieces j).finish e := updated j (.inr e) picked
      exact eq.trans (drained j e picked)
    · have eq : queue t e = queue base e := untouched (.inr e) (notOwned e.1 active)
      rw [eq]
      by_contra old
      exact active (covered e old)
  · intro i
    by_cases active : ∃ j, (pieces j).owned i = true
    · obtain ⟨j,picked⟩ := active
      have eq : node t i = node (pieces j).finish i := updated j (.inl i) picked
      rw [eq]
      exact blocked j i picked
    · have eq : node t i = node base i := untouched (.inl i) (notOwned i active)
      rw [eq]
      exact initialBlocked i

end DistributedAlgorithms.Burns

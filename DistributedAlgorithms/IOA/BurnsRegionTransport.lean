import DistributedAlgorithms.IOA.BurnsSeamReplay

namespace DistributedAlgorithms.Burns

open IOA
open PointToPoint (Component)

variable {Small Large State Message Private : Type}

def view (f : Small → Large) (s : Config Large State Message) : Config Small State Message
  | .inl i => node s (f i)
  | .inr e => queue s (mapEdge f e)

noncomputable def overlayRegion (f : Small → Large) (region : Small → Bool)
    (s : Config Small State Message) (base : Config Large State Message) :
    Config Large State Message :=
  overlay f (selectRegion region s (view f base)) base

theorem overlay_region_image {f : Small → Large} (inj : Function.Injective f)
    {region : Small → Bool} (s : Config Small State Message) (base : Config Large State Message)
    (c : Component Small (Edge Small)) :
    overlayRegion f region s base (mapComponent f c) =
      if region (componentNode c) then imageState f c (s c) else base (mapComponent f c) := by
  rw [overlayRegion,overlay_image inj]
  cases c with
  | inl i => rfl
  | inr e => rfl

theorem overlay_region_inside_node {f : Small → Large} (inj : Function.Injective f)
    {region : Small → Bool} {i : Small} (inside : region i = true)
    (s : Config Small State Message) (base : Config Large State Message) :
    node (overlayRegion f region s base) (f i) = node s i := by
  have := overlay_region_image inj (region := region) s base (.inl i)
  simp only [componentNode,inside,↓reduceIte] at this
  exact this

theorem overlay_region_inside_queue {f : Small → Large} (inj : Function.Injective f)
    {region : Small → Bool} {e : Edge Small} (inside : region e.1 = true)
    (s : Config Small State Message) (base : Config Large State Message) :
    queue (overlayRegion f region s base) (mapEdge f e) = queue s e := by
  have := overlay_region_image inj (region := region) s base (.inr e)
  simp only [componentNode,inside,↓reduceIte] at this
  exact this

theorem overlay_region_outside_node {f : Small → Large} (inj : Function.Injective f)
    {region : Small → Bool} {j : Large}
    (outside : ¬ ∃ i, f i = j ∧ region i = true)
    (s : Config Small State Message) (base : Config Large State Message) :
    node (overlayRegion f region s base) j = node base j := by
  by_cases inImage : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := inImage
    have ignored : region i = false := by
      cases h : region i
      · rfl
      · exact (outside ⟨i,rfl,h⟩).elim
    have := overlay_region_image inj (region := region) s base (.inl i)
    simp only [componentNode,ignored,Bool.false_eq_true,↓reduceIte] at this
    exact this
  · exact overlay_other_node _ base inImage

theorem overlay_region_outside_queue {f : Small → Large} (inj : Function.Injective f)
    {region : Small → Bool} {e : Edge Large}
    (outside : ¬ ∃ i, f i = e.1 ∧ region i = true)
    (s : Config Small State Message) (base : Config Large State Message) :
    queue (overlayRegion f region s base) e = queue base e := by
  obtain ⟨j,d⟩ := e
  by_cases inImage : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := inImage
    have ignored : region i = false := by
      cases h : region i
      · rfl
      · exact (outside ⟨i,rfl,h⟩).elim
    have := overlay_region_image inj (region := region) s base (.inr (i,d))
    simp only [componentNode,ignored,Bool.false_eq_true,↓reduceIte] at this
    exact this
  · exact overlay_other_queue _ base inImage

/-- The starting components of a second, disjoint replay are still present
after the first replay, even when the two full block images overlap. -/
theorem overlay_preserves_disjoint_region {Other : Type} {f : Small → Large}
    (inj : Function.Injective f) (g : Other → Large)
    (first : Small → Bool) (second : Other → Bool)
    (disjoint : ∀ i j, first i = true → second j = true → f i ≠ g j)
    (s : Config Small State Message) (base : Config Large State Message)
    (c : Component Other (Edge Other)) (picked : second (componentNode c) = true) :
    overlayRegion f first s base (mapComponent g c) = base (mapComponent g c) := by
  cases c with
  | inl j =>
    exact overlay_region_outside_node inj (fun ⟨i,eq,active⟩ => disjoint i j active picked eq) s base
  | inr e =>
    exact overlay_region_outside_queue inj (fun ⟨i,eq,active⟩ => disjoint i e.1 active picked eq) s base

variable [DecidableEq Small] [DecidableEq Large]
variable {P : Protocol State Message Private}
variable {f : Small → Large} {target : Edge Small → Small} {target' : Edge Large → Large}
variable {uid : Small → Nat} {uid' : Large → Nat}

/-- Project a source execution to an isolated region and replay it in a
different network with the same start states and outgoing queues there.
Other states and queues are preserved, even at mapped but unselected nodes. -/
theorem replay_region_under_embedding (inj : Function.Injective f)
    {region : Small → Bool} {s t : Config Small State Message} {base : Config Large State Message}
    {a : List (Act Small Message Private)}
    (run : Execution (network P target uid) s a t)
    (locality : ∀ action ∈ a, staysWithin region target action)
    (receivers : ∀ e msg, .receive e msg ∈ a → region e.1 = true →
      target' (mapEdge f e) = f (target e))
    (noStop : ∀ i, .stop i ∉ a)
    (starts : ∀ c, region (componentNode c) = true →
      base (mapComponent f c) = imageState f c (s c)) :
    Execution (network P target' uid') base
      ((a.filter (fun act => region (actionNode act))).map (mapAction f))
      (overlayRegion f region t base) := by
  have projected := replay_region run locality (view f base)
  have agrees : ∀ act ∈ a.filter (fun act => region (actionNode act)),
      boundaryQuiet (fun e => target' (mapEdge f e) = f (target e)) act := by
    intro act inTrace
    obtain ⟨member,owns⟩ := List.mem_filter.mp inTrace
    cases act with
    | receive e msg => exact receivers e msg member owns
    | stop i => exact noStop i member
    | invoke _ x => exact x.elim
    | internal | respond | send => trivial
  have replay := replay_execution (P := P) (ids' := uid') inj (fun _ eq => eq) projected agrees base
  have start : overlayRegion f region s base = base := by
    apply overlay_of_image inj
    intro c
    cases picked : region (componentNode c) with
    | true =>
      have fit := starts c picked
      simpa only [selectRegion,picked,↓reduceIte] using fit
    | false =>
      have fit : base (mapComponent f c) = imageState f c (view f base c) := by
        cases c <;> rfl
      simpa only [selectRegion,picked,Bool.false_eq_true,↓reduceIte] using fit
  change Execution (network P target' uid') (overlayRegion f region s base) _
    (overlayRegion f region t base) at replay
  rwa [start] at replay

omit [DecidableEq Small] [DecidableEq Large] in
/-- A copied region retains exactly its own leader announcements. -/
theorem announcement_mem_region_embedding {a : List (Act Small Message Private)}
    {region : Small → Bool} {j : Large} :
    .respond j () ∈ (a.filter (fun act => region (actionNode act))).map (mapAction f) ↔
      ∃ i, f i = j ∧ region i = true ∧ .respond i () ∈ a := by
  constructor
  · intro present
    obtain ⟨act,selected,eq⟩ := List.mem_map.mp present
    obtain ⟨member,active⟩ := List.mem_filter.mp selected
    cases act with
    | respond i y =>
      cases y
      change (.respond (f i) () : Act Large Message Private) = .respond j () at eq
      exact ⟨i,(PointToPoint.Action.respond.inj eq).1,active,member⟩
    | invoke | stop | internal | send | receive => cases eq
  · rintro ⟨i,rfl,active,member⟩
    exact List.mem_map.mpr ⟨.respond i (),List.mem_filter.mpr ⟨member,active⟩,rfl⟩

omit [DecidableEq Small] [DecidableEq Large] in
theorem region_embedding_stop_free {a : List (Act Small Message Private)}
    {region : Small → Bool} (healthy : ∀ i, .stop i ∉ a) (j : Large) :
    .stop j ∉ (a.filter (fun act => region (actionNode act))).map (mapAction f) := by
  intro hit
  obtain ⟨act,selected,eq⟩ := List.mem_map.mp hit
  have member := (List.mem_filter.mp selected).1
  cases act <;> cases eq
  exact healthy _ member

section RingEmbedding

open DistributedAlgorithms.Ring

/-- Embed a contiguous block by its cyclic starting position. This includes
blocks that wrap across position zero in the destination ring. -/
def cyclicEmbedding {m n : Nat} [NeZero n] (start : Fin n) (i : Fin m) : Fin n :=
  advance start i.val

theorem cyclic_embedding_injective {m n : Nat} [NeZero n] (fits : m ≤ n) (start : Fin n) :
    Function.Injective (cyclicEmbedding (m := m) start) := by
  intro i j eq
  apply Fin.ext
  have atI : i.val < n := i.isLt.trans_le fits
  have atJ : j.val < n := j.isLt.trans_le fits
  change advance start i.val = advance start j.val at eq
  have noLt {a b : Nat} (order : a < b) (bound : b < n)
      (same : advance start a = advance start b) : False := by
    apply before_lap_ne (advance start a) (k := b-a) (by omega) (by omega)
    rw [advance_add,show a+(b-a) = b by omega,← same]
  rcases Nat.lt_trichotomy i.val j.val with lt | equal | gt
  · exact (noLt lt atJ eq).elim
  · exact equal
  · exact (noLt gt atI eq.symm).elim

private theorem left_position {m : Nat} [NeZero m] (i : Fin m) (inside : 0 < i.val) :
    (ringTarget (i,.left)).val = i.val-1 := by
  change (i.val+(m-1)) % m = i.val-1
  have bound := i.isLt
  rw [show i.val+(m-1) = (i.val-1)+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- The block embedding preserves every interior receiver and its side,
including when an interior link crosses the larger ring's wraparound. -/
theorem cyclic_embedding_preserves_target {m n : Nat} [NeZero m] [NeZero n]
    (start : Fin n) (e : Edge (Fin m)) (inside : insideLine e) :
    ringTarget (mapEdge (cyclicEmbedding start) e) = cyclicEmbedding start (ringTarget e) := by
  obtain ⟨i,d⟩ := e
  cases d with
  | left =>
    change 0 < i.val at inside
    change prev (advance start i.val) = advance start (ringTarget (i,.left)).val
    rw [left_position i inside]
    calc
      prev (advance start i.val) = prev (advance start (i.val-1+1)) := by
        rw [show i.val-1+1 = i.val by omega]
      _ = advance start (i.val-1) := prev_forward start _
  | right =>
    change i.val+1 < m at inside
    change advance (advance start i.val) 1 = advance start ((i.val+1) % m)
    rw [advance_add,Nat.mod_eq_of_lt inside]

def blockStart {blocks : Nat} (width : Nat) (positive : 0 < width) (j : Fin blocks) :
    Fin (width*blocks) :=
  ⟨width*j.val,Nat.mul_lt_mul_of_pos_left j.isLt positive⟩

private theorem advance_nodes_injective {n offset : Nat} [NeZero n] (proper : offset ≤ n) :
    Function.Injective (fun i : Fin n => advance i offset) := by
  intro i j same
  have shift := congrArg (fun p => advance p (n-offset)) same
  rw [advance_add,advance_add,show offset+(n-offset) = n by omega] at shift
  simpa using shift

/-- Each seam's support lies in a width-sized cyclic window. The windows
starting at successive block starts plus a common offset are disjoint,
including the window that straddles position zero. -/
theorem cyclic_seam_windows_disjoint {width blocks offset pairSize : Nat}
    [NeZero (width*blocks)] (positive : 0 < width)
    (proper : offset ≤ width*blocks) {first second : Fin blocks}
    {i j : Fin pairSize} (lowerI : offset ≤ i.val) (upperI : i.val < offset+width)
    (lowerJ : offset ≤ j.val) (upperJ : j.val < offset+width)
    (same : cyclicEmbedding (blockStart width positive first) i =
      cyclicEmbedding (blockStart width positive second) j) :
    first = second := by
  have upperBlock (b : Fin blocks) (v : Nat) (inside : v < width) :
      width*b.val+v < width*blocks := by
    have bigger := Nat.mul_le_mul_left width (Nat.succ_le_of_lt b.isLt)
    rw [Nat.mul_succ] at bigger
    omega
  let iBase : Fin (width*blocks) := ⟨width*first.val+(i.val-offset),upperBlock first _ (by omega)⟩
  let jBase : Fin (width*blocks) := ⟨width*second.val+(j.val-offset),upperBlock second _ (by omega)⟩
  have shift {b : Fin blocks} {p : Fin pairSize} (within : offset ≤ p.val)
      {v : Fin (width*blocks)} (eq : v.val = width*b.val+(p.val-offset)) :
      cyclicEmbedding (blockStart width positive b) p = advance v offset := by
    apply Fin.ext
    change (width*b.val+p.val) % (width*blocks) = (v.val+offset) % (width*blocks)
    rw [eq]
    congr 1
    omega
  rw [shift lowerI (v := iBase) rfl,shift lowerJ (v := jBase) rfl] at same
  have equal := advance_nodes_injective proper same
  have equalVal : width*first.val+(i.val-offset) = width*second.val+(j.val-offset) := congrArg
    (fun p : Fin (width*blocks) => p.val) equal
  have order (a b x y : Nat) (lt : a < b) (bounded : x < width) :
      width*a+x ≠ width*b+y := by
    have ge := Nat.mul_le_mul_left width (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at ge
    omega
  apply Fin.ext
  rcases Nat.lt_trichotomy first.val second.val with lt | eq | gt
  · exact (order _ _ _ _ lt (by omega) equalVal).elim
  · exact eq
  · exact (order _ _ _ _ gt (by omega) equalVal.symm).elim

theorem clipped_node_in_window {h left right : Nat} {i : Fin (2*h*2)}
    (lo : h-1 ≤ left) (hi : right < 3*h)
    (picked : betweenCuts left right i = true) : h ≤ i.val ∧ i.val < 3*h := by
  have bounds : left < i.val ∧ i.val ≤ right := of_decide_eq_true picked
  omega

/-- Both seam endpoints are selected in every admissible clip. -/
theorem middle_seam_in_clip {h left right : Nat} {i : Fin (2*h*2)}
    (leftOfSeam : left < 2*h-1) (rightOfSeam : 2*h ≤ right)
    (atSeam : i.val = 2*h-1 ∨ i.val = 2*h) :
    betweenCuts left right i = true := by
  apply decide_eq_true
  omega

/-- Every queue owned by a clipped node is interior to the two-line
model. Hence its queue is empty after saturating and draining that model. -/
theorem clipped_queue_is_interior {h left right : Nat} {e : Edge (Fin (2*h*2))}
    (lo : h-1 ≤ left) (hi : right < 3*h) (picked : betweenCuts left right e.1 = true) :
    insideLine e := by
  obtain ⟨low,high⟩ := clipped_node_in_window lo hi picked
  obtain ⟨i,d⟩ := e
  change h ≤ i.val at low
  change i.val < 3*h at high
  cases d with
  | left =>
    change 0 < i.val
    omega
  | right =>
    change i.val+1 < 2*h*2
    omega

end RingEmbedding

end DistributedAlgorithms.Burns

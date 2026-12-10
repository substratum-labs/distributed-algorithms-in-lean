import DistributedAlgorithms.IOA.BurnsRingModel
import Mathlib.Logic.Function.Basic

/-! Replay of open line executions inside a larger asynchronous network. -/
namespace DistributedAlgorithms.Burns

open IOA
open HS (Side)
open PointToPoint (Component)

variable {Small Large State Message Private : Type}

def mapEdge (f : Small → Large) (e : Edge Small) : Edge Large := (f e.1,e.2)

theorem mapEdge_injective {f : Small → Large} (inj : Function.Injective f) :
    Function.Injective (mapEdge f) := by
  rintro ⟨i,d⟩ ⟨j,c⟩ same
  change (f i,d) = (f j,c) at same
  have side : d = c := congrArg (fun e : Edge Large => e.2) same
  exact Prod.ext (inj (congrArg Prod.fst same)) side

def mapComponent (f : Small → Large) : Component Small (Edge Small) → Component Large (Edge Large)
  | .inl i => .inl (f i)
  | .inr e => .inr (mapEdge f e)

def mapAction (f : Small → Large) : Act Small Message Private → Act Large Message Private
  | .send e m => .send (mapEdge f e) m
  | .receive e m => .receive (mapEdge f e) m
  | .invoke i u => .invoke (f i) u
  | .respond i u => .respond (f i) u
  | .internal i c => .internal (f i) c
  | .stop i => .stop (f i)

@[simp]
theorem sends_map (f : Small → Large) (trace : List (Act Small Message Private)) :
    sends (trace.map (mapAction f)) = sends trace := by
  induction trace with
  | nil => rfl
  | cons a rest prior =>
    cases a <;> simp [sends,mapAction] at prior ⊢ <;> simp [prior]

/-- Overlay only the copied nodes and their outgoing link queues. This
includes boundary sends even when the copy changes their destination. -/
noncomputable def overlay (f : Small → Large) (source : Config Small State Message)
    (base : Config Large State Message) : Config Large State Message
  | .inl i => Function.extend f (node source) (node base) i
  | .inr e => Function.extend (mapEdge f) (queue source) (queue base) e

def imageState (f : Small → Large) (c : Component Small (Edge Small))
    (s : PointToPoint.LocalState (fun _ : Small => State) Message c) :
    PointToPoint.LocalState (fun _ : Large => State) Message (mapComponent f c) := by
  cases c <;> exact s

@[simp] theorem imageState_eq_iff {f : Small → Large} {c : Component Small (Edge Small)}
    {s t : PointToPoint.LocalState (fun _ : Small => State) Message c} :
    imageState f c s = imageState f c t ↔ s = t := by
  cases c <;> rfl

theorem overlay_image {f : Small → Large} (inj : Function.Injective f)
    (s : Config Small State Message) (base : Config Large State Message) (c : Component Small (Edge Small)) :
    overlay f s base (mapComponent f c) = imageState f c (s c) := by
  cases c with
  | inl i => exact inj.extend_apply (node s) (node base) i
  | inr e => exact (mapEdge_injective inj).extend_apply (queue s) (queue base) e

theorem overlay_other_node {f : Small → Large} (s : Config Small State Message)
    (base : Config Large State Message) {i : Large} (outside : ¬∃ j, f j = i) :
    node (overlay f s base) i = node base i :=
  Function.extend_apply' (node s) (node base) i outside

theorem overlay_other_queue {f : Small → Large} (s : Config Small State Message)
    (base : Config Large State Message) {e : Edge Large} (outside : ¬∃ j, f j = e.1) :
    queue (overlay f s base) e = queue base e := by
  apply Function.extend_apply'
  rintro ⟨old,eq⟩
  exact outside ⟨old.1,congrArg Prod.fst eq⟩

variable [DecidableEq Small] [DecidableEq Large]
variable {P : Protocol State Message Private} {f : Small → Large}
variable {target : Edge Small → Small} {target' : Edge Large → Large}
variable {ids : Small → Nat} {ids' : Large → Nat}
variable {inside : Edge Small → Prop}

private theorem role_on_image (inj : Function.Injective f)
    (fits : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    {a : Act Small Message Private} (allowed : boundaryQuiet inside a)
    (c : Component Small (Edge Small)) :
    (PointToPoint.family (endpoints P target' ids') (mapComponent f c)).role (mapAction f a) =
      (PointToPoint.family (endpoints P target ids) c).role a := by
  rw [PointToPoint.family_role,PointToPoint.family_role]
  cases a
  case' receive e m =>
    have linked : target' (f e.1,e.2) = f (target e) := fits e allowed
    cases c <;>
      simp [mapComponent,mapAction,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
        topology,mapEdge,inj.eq_iff,linked,Prod.ext_iff]
  all_goals cases c <;>
    simp [mapComponent,mapAction,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
      topology,mapEdge,inj.eq_iff,Prod.ext_iff]

private theorem step_on_image (inj : Function.Injective f)
    (fits : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    {a : Act Small Message Private} (allowed : boundaryQuiet inside a)
    (c : Component Small (Edge Small))
    (s t : PointToPoint.LocalState (fun _ : Small => State) Message c) :
    (PointToPoint.family (endpoints P target' ids') (mapComponent f c)).step (imageState f c s) (mapAction f a) (imageState f c t) ↔
      (PointToPoint.family (endpoints P target ids) c).step s a t := by
  cases c with
  | inl i =>
    change localStep P target' (f i) s (mapAction f a) t ↔ localStep P target i s a t
    cases a
    case' receive e m =>
      have linked : target' (f e.1,e.2) = f (target e) := fits e allowed
      simp [localStep,mapAction,mapEdge,linked,inj.eq_iff]
    all_goals simp [localStep,mapAction,mapEdge,inj.eq_iff]
  | inr e =>
    have portEq : PointToPoint.port (mapEdge f e) (mapAction f a) = PointToPoint.port e a := by
      cases a <;> simp [mapAction,PointToPoint.port,(mapEdge_injective inj).eq_iff]
    change (LabeledFIFO.channel (PointToPoint.port (mapEdge f e))).step s (mapAction f a) t ↔
      (LabeledFIFO.channel (PointToPoint.port e)).step s a t
    simp only [LabeledFIFO.channel,portEq]

omit [DecidableEq Small] in
private theorem role_outside_node
    (fits : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    {a : Act Small Message Private} (allowed : boundaryQuiet inside a)
    {i : Large} (outside : ¬∃ j, f j = i) :
    (PointToPoint.family (endpoints P target' ids') (.inl i)).role (mapAction f a) = .absent := by
  rw [PointToPoint.family_role]
  have no (j : Small) : f j ≠ i := fun eq => outside ⟨j,eq⟩
  cases a
  case' receive e m =>
    have linked : target' (f e.1,e.2) = f (target e) := fits e allowed
    simp [mapAction,PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology,
      mapEdge,linked,no]
  all_goals simp [mapAction,PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology,
    mapEdge,no]

omit [DecidableEq Small] in
private theorem role_outside_edge {a : Act Small Message Private} {e : Edge Large}
    (outside : ¬∃ j, f j = e.1) :
    (PointToPoint.family (endpoints P target' ids') (.inr e)).role (mapAction f a) = .absent := by
  rw [PointToPoint.family_role]
  have no (d : Edge Small) : mapEdge f d ≠ e :=
    fun same => outside ⟨d.1,congrArg Prod.fst same⟩
  cases a <;>
    simp [mapAction,PointToPoint.role,PointToPoint.control,PointToPoint.listener,no]

/-- An open-line step can be replayed verbatim inside a larger network.
Only enabled deliveries need their receiver preserved. -/
theorem replay_step (inj : Function.Injective f)
    (fits : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    {s t : Config Small State Message} {a : Act Small Message Private}
    (move : (network P target ids).step s a t) (allowed : boundaryQuiet inside a)
    (base : Config Large State Message) :
    (network P target' ids').step (overlay f s base) (mapAction f a) (overlay f t base) := by
  refine ⟨?_,?_⟩
  · intro absent
    apply move.1
    apply (familyRole_absent_iff _ _).2
    intro c
    rw [← role_on_image (P := P) (ids' := ids') (ids := ids) inj fits allowed c]
    exact (familyRole_absent_iff _ _).1 absent (mapComponent f c)
  · have participates (c : Component Small (Edge Small)) :
        Participates (PointToPoint.family (endpoints P target' ids') (mapComponent f c))
          (overlay f s base (mapComponent f c)) (mapAction f a) (overlay f t base (mapComponent f c)) := by
      have original := move.2 c
      rw [overlay_image inj,overlay_image inj]
      unfold Participates at original ⊢
      rw [role_on_image (P := P) (ids := ids) inj fits allowed c]
      simp_all [step_on_image (P := P) (ids := ids) (ids' := ids') inj fits allowed c]
    intro c
    cases c with
    | inl i =>
      by_cases image : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := image
        exact participates (.inl j)
      · unfold Participates
        rw [role_outside_node (P := P) (ids' := ids') fits allowed image]
        simp only [ite_true]
        change node (overlay f t base) i = node (overlay f s base) i
        rw [overlay_other_node s base image,overlay_other_node t base image]
    | inr e =>
      obtain ⟨i,d⟩ := e
      by_cases image : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := image
        exact participates (.inr (j,d))
      · unfold Participates
        rw [role_outside_edge (P := P) (target' := target') (ids' := ids') (a := a) image]
        simp only [ite_true]
        change queue (overlay f t base) (i,d) = queue (overlay f s base) (i,d)
        rw [overlay_other_queue s base image,overlay_other_queue t base image]

/-- Replaying the finite prefix preserves all sends, including delayed
sends at the boundary, and leaves the unoccupied part of the ring fixed. -/
theorem replay_execution (inj : Function.Injective f)
    (fits : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    {s t : Config Small State Message} {trace : List (Act Small Message Private)}
    (run : Execution (network P target ids) s trace t)
    (allowed : ∀ a ∈ trace, boundaryQuiet inside a) (base : Config Large State Message) :
    Execution (network P target' ids') (overlay f s base) (trace.map (mapAction f))
      (overlay f t base) := by
  induction run with
  | nil => exact .nil _
  | cons move _ prior =>
    exact .cons (replay_step inj fits move (allowed _ List.mem_cons_self) base)
      (prior (fun a mem => allowed a (List.mem_cons_of_mem _ mem)))

/-- A copied initialized block remains initialized when the assigned IDs
agree at its image. -/
theorem overlay_initial (inj : Function.Injective f) (sameID : ∀ i, ids' (f i) = ids i)
    {s : Config Small State Message} {base : Config Large State Message}
    (old : (network P target ids).initial s) (large : (network P target' ids').initial base) :
    (network P target' ids').initial (overlay f s base) := by
  intro c
  cases c with
  | inl i =>
    by_cases within : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := within
      change P.initial (ids' (f j)) (overlay f s base (mapComponent f (.inl j)))
      rw [sameID j,overlay_image inj]
      exact old (.inl j)
    · change P.initial (ids' i) (node (overlay f s base) i)
      rw [overlay_other_node s base within]
      exact large (.inl i)
  | inr e =>
    obtain ⟨i,d⟩ := e
    by_cases within : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := within
      change overlay f s base (mapComponent f (.inr (j,d))) = []
      rw [overlay_image inj]
      exact old (.inr (j,d))
    · change queue (overlay f s base) (i,d) = []
      rw [overlay_other_queue s base within]
      exact large (.inr (i,d))

omit [DecidableEq Small] [DecidableEq Large] in
theorem overlay_of_image (inj : Function.Injective f)
    {s : Config Small State Message} {base : Config Large State Message}
    (points : ∀ c, base (mapComponent f c) = imageState f c (s c)) :
    overlay f s base = base := by
  funext c
  cases c with
  | inl i =>
    by_cases within : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := within
      change overlay f s base (mapComponent f (.inl j)) = base (mapComponent f (.inl j))
      rw [overlay_image inj,points]
    · exact overlay_other_node s base within
  | inr e =>
    by_cases within : ∃ j, f j = e.1
    · obtain ⟨j,eq⟩ := within
      obtain ⟨i,d⟩ := e
      change f j = i at eq
      subst i
      change overlay f s base (mapComponent f (.inr (j,d))) = base (mapComponent f (.inr (j,d)))
      rw [overlay_image inj,points]
    · exact overlay_other_queue s base within

omit [DecidableEq Small] [DecidableEq Large] in
theorem disjoint_overlay {Other : Type} {g : Other → Large} (inj : Function.Injective g)
    (disjoint : ∀ i j, f i ≠ g j) (s : Config Small State Message) (t : Config Other State Message)
    (base : Config Large State Message) (c : Component Other (Edge Other)) :
    overlay f s (overlay g t base) (mapComponent g c) = imageState g c (t c) := by
  cases c with
  | inl j =>
    change node (overlay f s (overlay g t base)) (g j) = _
    rw [overlay_other_node s _ (not_exists.mpr (fun i => disjoint i j))]
    exact overlay_image inj t base (.inl j)
  | inr e =>
    change queue (overlay f s (overlay g t base)) (mapEdge g e) = _
    rw [overlay_other_queue s _ (not_exists.mpr (fun i => disjoint i e.1))]
    exact overlay_image inj t base (.inr e)

omit [DecidableEq Small] [DecidableEq Large] in
theorem sends_append (a b : List (Act Small Message Private)) : sends (a++b) = sends a + sends b := by
  simp [sends,List.countP_append]

private theorem append_execution {S Act : Type} {A : Automaton S Act}
    {s t u : S} {a b : List Act} (first : Execution A s a t)
    (second : Execution A t b u) : Execution A s (a ++ b) u := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

/-- Replay two disjoint initialized open lines consecutively. Deliveries on
their boundary links remain delayed while both send counts are retained. -/
theorem replay_disjoint_lines {Other : Type} [DecidableEq Other] {g : Other → Large}
    {otherTarget : Edge Other → Other} {otherIDs : Other → Nat} {otherInside : Edge Other → Prop}
    (injF : Function.Injective f) (injG : Function.Injective g) (disjoint : ∀ i j, f i ≠ g j)
    (fitsF : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    (fitsG : ∀ e, otherInside e → target' (mapEdge g e) = g (otherTarget e))
    (idsF : ∀ i, ids' (f i) = ids i) (idsG : ∀ i, ids' (g i) = otherIDs i)
    {s t : Config Small State Message} {u v : Config Other State Message}
    {a : List (Act Small Message Private)} {b : List (Act Other Message Private)}
    (startsF : (network P target ids).initial s) (startsG : (network P otherTarget otherIDs).initial u)
    (first : Execution (network P target ids) s a t)
    (second : Execution (network P otherTarget otherIDs) u b v)
    (allowedF : ∀ e ∈ a, boundaryQuiet inside e)
    (allowedG : ∀ e ∈ b, boundaryQuiet otherInside e) :
    ∃ before after, (network P target' ids').initial before ∧
      Execution (network P target' ids') before (a.map (mapAction f) ++ b.map (mapAction g)) after ∧
        sends (a.map (mapAction f) ++ b.map (mapAction g)) = sends a + sends b := by
  obtain ⟨base,baseInit⟩ := (network P target' ids').initialized
  let mid := overlay f t (overlay g u base)
  have ready : overlay g u mid = mid := overlay_of_image injG (disjoint_overlay injG disjoint t u base)
  have prefixMove : Execution (network P target' ids') (overlay f s (overlay g u base))
      (a.map (mapAction f)) mid := replay_execution injF fitsF first allowedF _
  have suffixMove := replay_execution (ids' := ids') injG fitsG second allowedG mid
  rw [ready] at suffixMove
  exact ⟨_,_,overlay_initial injF idsF startsF (overlay_initial injG idsG startsG baseInit),
    append_execution prefixMove suffixMove,by simp [sends_append]⟩

section ConcreteRing

open DistributedAlgorithms.Ring

variable {m n : Nat} [NeZero m] [NeZero n] [NeZero (m+n)]

private theorem left_inside_value {k : Nat} [NeZero k] (i : Fin k) (valid : 0 < i.val) :
    (ringTarget (i,.left)).val = i.val-1 := by
  change (i.val+(k-1)) % k = i.val-1
  have atMost := i.isLt
  rw [show i.val+(k-1) = (i.val-1)+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem right_inside_value {k : Nat} [NeZero k] (i : Fin k) (valid : i.val+1 < k) :
    (ringTarget (i,.right)).val = i.val+1 :=
  Nat.mod_eq_of_lt valid

omit [NeZero n] in
private theorem fits_left (e : Edge (Fin m)) (valid : insideLine e) :
    ringTarget (mapEdge (Fin.castAdd n) e) = Fin.castAdd n (ringTarget e) := by
  obtain ⟨i,d⟩ := e
  have im := i.isLt
  apply Fin.ext
  cases d with
  | left =>
    have h : 0 < i.val := valid
    change (ringTarget (Fin.castAdd n i,.left)).val = (ringTarget (i,.left)).val
    have inLarge : 0 < (Fin.castAdd n i).val := h
    rw [left_inside_value (Fin.castAdd n i) inLarge,left_inside_value i h]
    rfl
  | right =>
    have h : i.val+1 < m := valid
    change (ringTarget (Fin.castAdd n i,.right)).val = (ringTarget (i,.right)).val
    rw [right_inside_value _ (by change i.val+1 < m+n; omega),right_inside_value _ h]
    rfl

omit [NeZero m] in
private theorem fits_right (e : Edge (Fin n)) (valid : insideLine e) :
    ringTarget (mapEdge (Fin.natAdd m) e) = Fin.natAdd m (ringTarget e) := by
  obtain ⟨i,d⟩ := e
  have im := i.isLt
  apply Fin.ext
  cases d with
  | left =>
    have h : 0 < i.val := valid
    change (ringTarget (Fin.natAdd m i,.left)).val = m+(ringTarget (i,.left)).val
    rw [left_inside_value _ (by change 0 < m+i.val; omega),left_inside_value _ h]
    change m+i.val-1 = m+(i.val-1)
    omega
  | right =>
    have h : i.val+1 < n := valid
    change (ringTarget (Fin.natAdd m i,.right)).val = m+(ringTarget (i,.right)).val
    rw [right_inside_value _ (by change m+i.val+1 < m+n; omega),right_inside_value _ h]
    change m+i.val+1 = m+(i.val+1)
    omega

omit [NeZero m] [NeZero n] [NeZero (m+n)] in
private theorem blocks_disjoint (left : Fin m) (right : Fin n) :
    Fin.castAdd n left ≠ Fin.natAdd m right := by
  intro same
  have values : left.val = m+right.val := congrArg Fin.val same
  have bound := left.isLt
  omega

def joinedIDs (left : Fin m → Nat) (right : Fin n → Nat) : Fin (m+n) → Nat :=
  Fin.addCases left right

/-- Close two open lines into a ring and retain both finite executions.
The two connections can carry sends immediately while their deliveries
are postponed past this prefix. -/
theorem close_two_lines {left : Fin m → Nat} {right : Fin n → Nat}
    {s t : Config (Fin m) State Message} {u v : Config (Fin n) State Message}
    {a : List (Act (Fin m) Message Private)} {b : List (Act (Fin n) Message Private)}
    (initialL : (network P ringTarget left).initial s)
    (initialR : (network P ringTarget right).initial u)
    (runL : Execution (network P ringTarget left) s a t)
    (runR : Execution (network P ringTarget right) u b v)
    (allowedL : ∀ action ∈ a, boundaryQuiet insideLine action)
    (allowedR : ∀ action ∈ b, boundaryQuiet insideLine action) :
    ∃ before after, (network P ringTarget (joinedIDs left right)).initial before ∧
      Execution (network P ringTarget (joinedIDs left right)) before
        (a.map (mapAction (Fin.castAdd n)) ++ b.map (mapAction (Fin.natAdd m))) after ∧
      sends (a.map (mapAction (Fin.castAdd n)) ++ b.map (mapAction (Fin.natAdd m))) =
        sends a + sends b := by
  apply replay_disjoint_lines (f := Fin.castAdd n) (g := Fin.natAdd m)
    _ _ blocks_disjoint fits_left fits_right _ _ initialL initialR runL runR allowedL allowedR
  · intro i j eq
    have values : i.val = j.val := congrArg (fun x : Fin (m+n) => x.val) eq
    exact Fin.ext values
  · intro i j eq
    have shifted : m+i.val = m+j.val := congrArg (fun x : Fin (m+n) => x.val) eq
    exact Fin.ext (by omega)
  · intro i
    simp [joinedIDs]
  · intro i
    simp [joinedIDs]

omit [NeZero m] [NeZero n] [NeZero (m+n)] in
private theorem joined_boundary_quiet
    {a : List (Act (Fin m) Message Private)} {b : List (Act (Fin n) Message Private)}
    (allowedL : ∀ action ∈ a, boundaryQuiet insideLine action)
    (allowedR : ∀ action ∈ b, boundaryQuiet insideLine action) :
    ∀ action ∈ a.map (mapAction (Fin.castAdd n)) ++ b.map (mapAction (Fin.natAdd m)),
      boundaryQuiet insideLine action := by
  intro action member
  rw [List.mem_append] at member
  rcases member with member | member
  · obtain ⟨original,present,rfl⟩ := List.mem_map.mp member
    have allowed := allowedL original present
    cases original with
    | receive e msg =>
      obtain ⟨i,d⟩ := e
      cases d with
      | left => exact allowed
      | right =>
        change i.val+1 < m at allowed
        change i.val+1 < m+n
        omega
    | stop i => exact allowed
    | invoke i event => exact event.elim
    | send | internal | respond => trivial
  · obtain ⟨original,present,rfl⟩ := List.mem_map.mp member
    have allowed := allowedR original present
    cases original with
    | receive e msg =>
      obtain ⟨i,d⟩ := e
      cases d with
      | left =>
        change 0 < i.val at allowed
        change 0 < m+i.val
        omega
      | right =>
        change i.val+1 < n at allowed
        change m+i.val+1 < m+n
        omega
    | stop i => exact allowed
    | invoke i event => exact event.elim
    | send | internal | respond => trivial

/-- An open-line prefix has real initialized FIFO steps and no deliveries
across its outer cut. Its cost counts every send, including at the cut. -/
def LineCost {k : Nat} [NeZero k] (P : Protocol State Message Private)
    (uid : Fin k → Nat) (cost : Nat) : Prop :=
  ∃ s t actions, (network P ringTarget uid).initial s ∧
    Execution (network P ringTarget uid) s actions t ∧
    (∀ action ∈ actions, boundaryQuiet insideLine action) ∧ cost ≤ sends actions

/-- Combining lines preserves open prefixes and adds their guaranteed costs. -/
theorem join_line_costs {left : Fin m → Nat} {right : Fin n → Nat} {x y : Nat}
    (first : LineCost P left x) (second : LineCost P right y) :
    LineCost P (joinedIDs left right) (x+y) := by
  obtain ⟨_,_,a,initialL,runL,allowedL,costL⟩ := first
  obtain ⟨_,_,b,initialR,runR,allowedR,costR⟩ := second
  obtain ⟨s,t,initial,run,count⟩ := close_two_lines initialL initialR runL runR allowedL allowedR
  exact ⟨s,t,_,initial,run,joined_boundary_quiet allowedL allowedR,
    count ▸ Nat.add_le_add costL costR⟩

end ConcreteRing

end DistributedAlgorithms.Burns

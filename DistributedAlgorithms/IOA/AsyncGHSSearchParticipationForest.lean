import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerSafety

namespace DistributedAlgorithms.GHS.Protocol

/-- Participation is relative to a particular fragment search. A
vertex can await a search, perform it, report, or be excluded from it.
Inactive vertices have no edges in the directed participation forest. -/
inductive Participation where
  | inactive | waiting | searching | reported | excluded
  deriving DecidableEq

namespace Participation

/-- Allowed colors for one edge directed away from the fragment core. -/
def admits : Participation → Participation → Prop
  | .waiting, .waiting => True
  | .searching, .waiting | .searching, .searching | .searching, .reported => True
  | .reported, .reported | .reported, .excluded | .excluded, .excluded => True
  | _, _ => False

/-- A join into an unfinished part of the recipient creates future
participants. A join farther down a completed part creates excluded
nodes. No edge of the forest may be attached to an inactive vertex. -/
def donorColor : Participation → Participation
  | .reported | .excluded => .excluded
  | .inactive | .waiting | .searching => .waiting

private theorem donorColor_admitted (c : Participation) (live : c ≠ .inactive) :
    c.admits c.donorColor := by
  cases c <;> simp_all [admits,donorColor]

private theorem donorColor_self_admitted (c : Participation) :
    c.donorColor.admits c.donorColor := by
  cases c <;> simp [admits,donorColor]

end Participation

/-- The structural part of a painted search forest. The orientation
is supplied by the fragment history, and is independent of the
protocol's locally installed parent field. -/
structure ParticipationForest (V : Type) where
  child : V → V → Prop
  color : V → Participation

namespace ParticipationForest

variable {V : Type} [DecidableEq V]

def Ordered (s : ParticipationForest V) : Prop :=
  ∀ p v, s.child p v → (s.color p).admits (s.color v)

def recolor (s : ParticipationForest V) (v : V) (c : Participation) : ParticipationForest V :=
  {s with color := Function.update s.color v c}

/-- Initial state before any fragment edges have been installed. -/
def empty : ParticipationForest V :=
  ⟨fun _ _ => False, fun _ => .inactive⟩

/-- Awaiting root-side nodes start their search when their parent,
if present, has started. A node reports only after its current
children have reported. The graph does not change in either case. -/
inductive LocalMove : ParticipationForest V → ParticipationForest V → Prop
  | begin {s v} (waiting : s.color v = .waiting)
      (ready : ∀ p, s.child p v → s.color p = .searching) :
      LocalMove s (s.recolor v .searching)
  | finish {s v} (searching : s.color v = .searching)
      (done : ∀ c, s.child v c → s.color c = .reported) :
      LocalMove s (s.recolor v .reported)

/-- A new search resets a whole merged region to waiting. A donor
attachment can reorient internal edges in the donor and has one
outbound bridge from the host. Any retained edge outside the chosen region keeps its prior orientation. -/
inductive RegionMove : ParticipationForest V → ParticipationForest V → Prop
  | merge {s} (inside : V → Bool) (newChild : V → V → Prop)
      (outside : ∀ p v, inside p = false → inside v = false → newChild p v → s.child p v)
      (noCross : ∀ p v, newChild p v → inside p = inside v) :
      RegionMove s ⟨newChild, fun v => if inside v then .waiting else s.color v⟩
  | absorb {s} (inside : V → Bool) (newChild : V → V → Prop) (host donor : V)
      (hostOutside : inside host = false) (donorInside : inside donor = true)
      (live : s.color host ≠ .inactive)
      (outside : ∀ p v, inside p = false → inside v = false → newChild p v → s.child p v)
      (cross : ∀ p v, newChild p v → inside p ≠ inside v → p = host ∧ v = donor) :
      RegionMove s ⟨newChild, fun v => if inside v then (s.color host).donorColor else s.color v⟩

/-- The local order is preserved by starting and finishing a search. -/
theorem LocalMove.preserves_order {s t : ParticipationForest V}
    (move : LocalMove s t) (ordered : s.Ordered) : t.Ordered := by
  cases move with
  | @begin v waiting ready =>
    intro p c arc
    change s.child p c at arc
    have prior := ordered p c arc
    change (Function.update s.color v .searching p).admits
      (Function.update s.color v .searching c)
    by_cases root : p = v
    · subst p
      have childWaiting : s.color c = .waiting := by
        rw [waiting] at prior
        cases hc : s.color c <;> simp_all [Participation.admits]
      by_cases self : c = v
      · simp [self,Participation.admits]
      · simp [self,childWaiting,Participation.admits]
    · by_cases found : c = v
      · subst c
        simp [root,ready p arc,Participation.admits]
      · simpa [root,found] using prior
  | @finish v searching done =>
    intro p c arc
    change s.child p c at arc
    have prior := ordered p c arc
    change (Function.update s.color v .reported p).admits
      (Function.update s.color v .reported c)
    by_cases root : p = v
    · subst p
      by_cases self : c = v
      · simp [self,Participation.admits]
      · simp [self,done c arc,Participation.admits]
    · by_cases found : c = v
      · subst c
        have parentSearching : s.color p = .searching := by
          rw [searching] at prior
          cases hp : s.color p <;> simp_all [Participation.admits]
        simp [root,parentSearching,Participation.admits]
      · simpa [root,found] using prior

omit [DecidableEq V] in
/-- Resetting the merged region or adding a donor preserves the
order, including across the recipient's new donor bridge. -/
theorem RegionMove.preserves_order {s t : ParticipationForest V}
    (move : RegionMove s t) (ordered : s.Ordered) : t.Ordered := by
  cases move with
  | @merge inside child outside noCross =>
    intro p v edge
    have same := noCross p v edge
    change (if inside p then .waiting else s.color p).admits
      (if inside v then .waiting else s.color v)
    cases pv : inside p
    · have vv : inside v = false := same.symm.trans pv
      simpa [pv,vv] using ordered p v (outside p v pv vv edge)
    · have vv : inside v = true := same.symm.trans pv
      simp [vv,Participation.admits]
  | @absorb inside child host donor hostOutside donorInside live outside cross =>
    intro p v edge
    change (if inside p then (s.color host).donorColor else s.color p).admits
      (if inside v then (s.color host).donorColor else s.color v)
    by_cases same : inside p = inside v
    · cases pv : inside p
      · have vv : inside v = false := same.symm.trans pv
        simpa [pv,vv] using ordered p v (outside p v pv vv edge)
      · have vv : inside v = true := same.symm.trans pv
        simpa [pv,vv] using (s.color host).donorColor_self_admitted
    · obtain ⟨rfl,rfl⟩ := cross p v edge same
      simpa [hostOutside,donorInside] using (s.color _).donorColor_admitted live

inductive Move (s t : ParticipationForest V) : Prop
  | handler (step : LocalMove s t)
  | region (step : RegionMove s t)

/-- Any finite structural history from the empty forest respects the
participation order on every directed edge. -/
theorem order_of_moves (s : ParticipationForest V)
    (history : Relation.ReflTransGen Move empty s) : s.Ordered := by
  induction history with
  | refl => exact fun _ _ impossible => impossible.elim
  | tail _ step prior =>
    cases step with
    | handler move => exact move.preserves_order prior
    | region move => exact move.preserves_order prior

omit [DecidableEq V] in
/-- The entire subtree of a reported or excluded node contains only
reported or excluded nodes. In particular, an active search cannot
be hidden below that frontier. -/
theorem Ordered.returned_subtree {s : ParticipationForest V} (ordered : s.Ordered)
    {p v : V} (path : Relation.ReflTransGen s.child p v)
    (returned : s.color p = .reported ∨ s.color p = .excluded) :
    s.color v = .reported ∨ s.color v = .excluded := by
  induction path with
  | refl => exact returned
  | @tail q v _ edge prior =>
    have step := ordered q v edge
    rcases prior with h | h <;> rw [h] at step <;>
      cases cv : s.color v <;> simp_all [Participation.admits]

omit [DecidableEq V] in
/-- Waiting and excluded parts each extend homogeneously to every
descendant. This separates future participants from nodes outside
the current search. -/
theorem Ordered.waiting_or_excluded_subtree {s : ParticipationForest V} (ordered : s.Ordered)
    {p v : V} (path : Relation.ReflTransGen s.child p v) {color : Participation}
    (uniform : color = .waiting ∨ color = .excluded) (root : s.color p = color) :
    s.color v = color := by
  induction path with
  | refl => exact root
  | @tail q v _ edge prior =>
    have step := ordered q v edge
    rw [prior] at step
    rcases uniform with rfl | rfl <;>
      cases cv : s.color v <;> simp_all [Participation.admits]


end ParticipationForest

end DistributedAlgorithms.GHS.Protocol


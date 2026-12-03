import DistributedAlgorithms.SharedMemory.AtomicHistorySafety
import DistributedAlgorithms.IOA.FairProjection

/-!
Chapter 13.1.3. Compose sequential specifications coordinatewise, merge
local linearizations using cuts in the same observed history, and transfer
completion guarantees along fair execution projections.
-/

namespace DistributedAlgorithms.SharedMemory.AtomicComposition

universe u v w s t

/-- A local sequential operation for a single object. -/
structure LocalOp (In : Type v) (Out : Type w) where
  input : In
  output : Out

/-- An object-tagged operation in a composition of heterogeneous objects. -/
structure TaggedOp {Obj : Type u} (Input : Obj → Type v) (Output : Obj → Type w) where
  obj : Obj
  input : Input obj
  output : Output obj

/-- Product state assigning a local state to each object coordinate. -/
abbrev ProductState {Obj : Type u} (State : Obj → Type s) : Type (max u s) :=
  (o : Obj) → State o

section
variable {Obj : Type u} [DecidableEq Obj]
variable {Input : Obj → Type v} {Output : Obj → Type w} {State : Obj → Type s}

/-- View a tagged operation as a local operation at object `o` when its tag equals `o`. -/
def TaggedOp.toLocal (a : TaggedOp Input Output) {o : Obj} (h : a.obj = o) :
    LocalOp (Input o) (Output o) :=
  match o, h with
  | _, rfl => ⟨a.input, a.output⟩

omit [DecidableEq Obj] in
@[simp] theorem TaggedOp.toLocal_self (a : TaggedOp Input Output) (h : a.obj = a.obj) :
    a.toLocal h = ⟨a.input, a.output⟩ := rfl

/-- Update a single coordinate of a product state, leaving all other objects unchanged. -/
def update (st : ProductState State) (o : Obj) (s : State o) : ProductState State :=
  fun o' => if h : o = o' then cast (congrArg State h) s else st o'

@[simp] theorem update_self (st : ProductState State) (o : Obj) (s : State o) :
    update st o s o = s := by
  simp [update]

@[simp] theorem update_ne (st : ProductState State) {o o' : Obj} (h : o ≠ o') (s : State o) :
    update st o s o' = st o' := by
  simp [update, h]

/-- Project a global list of tagged operations onto the local operations of object `o`. -/
def project (o : Obj) : List (TaggedOp Input Output) → List (LocalOp (Input o) (Output o))
  | [] => []
  | a :: tail =>
      if h : a.obj = o then
        a.toLocal h :: project o tail
      else
        project o tail

@[simp] theorem project_nil (o : Obj) :
    project (Input := Input) (Output := Output) o [] = [] := rfl

@[simp] theorem project_cons_self (a : TaggedOp Input Output)
    (tail : List (TaggedOp Input Output)) :
    project a.obj (a :: tail) = ⟨a.input, a.output⟩ :: project a.obj tail := by
  simp [project]

@[simp] theorem project_cons_ne {o : Obj} {a : TaggedOp Input Output}
    (h : a.obj ≠ o) (tail : List (TaggedOp Input Output)) :
    project o (a :: tail) = project o tail := by
  simp [project, h]

theorem project_append (o : Obj) (xs ys : List (TaggedOp Input Output)) :
    project o (xs ++ ys) = project o xs ++ project o ys := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
      by_cases h : a.obj = o
      · cases h
        simp [project_cons_self, ih]
      · simp [project_cons_ne h, ih]

/-- Local sequential replay of an operation list from initial state `init` to final state `fin`. -/
def LocalReplayTo {S : Type s} {In : Type v} {Out : Type w}
    (step : S → In → Out → S → Prop) :
    S → List (LocalOp In Out) → S → Prop
  | init, [], fin => init = fin
  | init, op :: tail, fin =>
      ∃ next, step init op.input op.output next ∧ LocalReplayTo step next tail fin

/-- Existential local sequential replay, without fixing the final state. -/
def LocalReplay {S : Type s} {In : Type v} {Out : Type w}
    (step : S → In → Out → S → Prop) (init : S) (ops : List (LocalOp In Out)) : Prop :=
  ∃ fin, LocalReplayTo step init ops fin

/-- Product transition: an operation on `a.obj` advances only coordinate `a.obj`
via `localStep a.obj` and leaves all other object coordinates unchanged. -/
def ProductStep
    (localStep : (o : Obj) → State o → Input o → Output o → State o → Prop)
    (st : ProductState State) (a : TaggedOp Input Output) (st' : ProductState State) : Prop :=
  localStep a.obj (st a.obj) a.input a.output (st' a.obj) ∧
  ∀ o, o ≠ a.obj → st' o = st o

theorem productStep_update
    {localStep : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {st : ProductState State} {a : TaggedOp Input Output} {next : State a.obj}
    (h : localStep a.obj (st a.obj) a.input a.output next) :
    ProductStep localStep st a (update st a.obj next) := by
  refine ⟨?_, ?_⟩
  · rw [update_self]
    exact h
  · intro o ho
    exact update_ne st (Ne.symm ho) next

/-- Global sequential replay under `ProductStep` from `init` to `fin`. -/
def GlobalReplayTo
    (localStep : (o : Obj) → State o → Input o → Output o → State o → Prop) :
    ProductState State → List (TaggedOp Input Output) → ProductState State → Prop
  | init, [], fin => init = fin
  | init, a :: tail, fin =>
      ∃ next, ProductStep localStep init a next ∧ GlobalReplayTo localStep next tail fin

/-- Existential global sequential replay under `ProductStep`. -/
def GlobalReplay
    (localStep : (o : Obj) → State o → Input o → Output o → State o → Prop)
    (init : ProductState State) (ops : List (TaggedOp Input Output)) : Prop :=
  ∃ fin, GlobalReplayTo localStep init ops fin

/-- Replay of a global interleaving implies local replay of every object projection
between the corresponding initial and final coordinates. -/
theorem globalReplayTo_implies_local
    {localStep : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init fin : ProductState State} {ops : List (TaggedOp Input Output)}
    (h : GlobalReplayTo localStep init ops fin) :
    ∀ o, LocalReplayTo (localStep o) (init o) (project o ops) (fin o) := by
  induction ops generalizing init with
  | nil =>
      dsimp [GlobalReplayTo] at h
      cases h
      intro o
      rfl
  | cons a tail ih =>
      rcases h with ⟨next, ⟨hstep, hframe⟩, htail⟩
      intro o
      by_cases ho : a.obj = o
      · cases ho
        rw [project_cons_self]
        exact ⟨next a.obj, hstep, ih htail a.obj⟩
      · rw [project_cons_ne ho]
        rw [← hframe o (Ne.symm ho)]
        exact ih htail o

/-- Local replay of every object projection suffices for global replay of a given
interleaving between the same initial and final product states. -/
theorem local_implies_globalReplayTo
    {localStep : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init fin : ProductState State} {ops : List (TaggedOp Input Output)}
    (h : ∀ o, LocalReplayTo (localStep o) (init o) (project o ops) (fin o)) :
    GlobalReplayTo localStep init ops fin := by
  induction ops generalizing init with
  | nil =>
      dsimp [GlobalReplayTo]
      funext o
      exact h o
  | cons a tail ih =>
      have ha := h a.obj
      rw [project_cons_self] at ha
      rcases ha with ⟨next_a, hstep, htail_a⟩
      refine ⟨update init a.obj next_a, productStep_update hstep, ih ?_⟩
      intro o
      by_cases ho : a.obj = o
      · cases ho
        rw [update_self]
        exact htail_a
      · rw [update_ne init ho next_a]
        have ho' := h o
        rw [project_cons_ne ho] at ho'
        exact ho'

theorem globalReplayTo_iff_local
    {localStep : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init fin : ProductState State} {ops : List (TaggedOp Input Output)} :
    GlobalReplayTo localStep init ops fin ↔
      ∀ o, LocalReplayTo (localStep o) (init o) (project o ops) (fin o) :=
  ⟨globalReplayTo_implies_local, local_implies_globalReplayTo⟩

theorem globalReplay_implies_local
    {localStep : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init : ProductState State} {ops : List (TaggedOp Input Output)}
    (h : GlobalReplay localStep init ops) :
    ∀ o, LocalReplay (localStep o) (init o) (project o ops) := by
  rcases h with ⟨fin, hfin⟩
  intro o
  exact ⟨fin o, globalReplayTo_implies_local hfin o⟩

theorem local_implies_globalReplay
    {localStep : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init : ProductState State} {ops : List (TaggedOp Input Output)}
    (h : ∀ o, LocalReplay (localStep o) (init o) (project o ops)) :
    GlobalReplay localStep init ops := by
  induction ops generalizing init with
  | nil =>
      exact ⟨init, rfl⟩
  | cons a tail ih =>
      have ha := h a.obj
      rw [project_cons_self] at ha
      rcases ha with ⟨fin_a, next_a, hstep, htail_a⟩
      have htail :
          ∀ o, LocalReplay (localStep o) (update init a.obj next_a o) (project o tail) := by
        intro o
        by_cases ho : a.obj = o
        · cases ho
          rw [update_self]
          exact ⟨fin_a, htail_a⟩
        · rw [update_ne init ho next_a]
          have ho' := h o
          rw [project_cons_ne ho] at ho'
          exact ho'
      rcases ih htail with ⟨fin, hfin⟩
      exact ⟨fin, update init a.obj next_a, productStep_update hstep, hfin⟩

theorem globalReplay_iff_local
    {localStep : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init : ProductState State} {ops : List (TaggedOp Input Output)} :
    GlobalReplay localStep init ops ↔
      ∀ o, LocalReplay (localStep o) (init o) (project o ops) :=
  ⟨globalReplay_implies_local, local_implies_globalReplay⟩

/-- Existential replay over any operation carrier (such as `Chosen h`),
matching `Replay` in the finite `AtomicHistory` interface. -/
def SeqReplay {S : Type s} {In : Type v} {Out : Type w} {α : Type t}
    (step : S → In → Out → S → Prop) (getIn : α → In) (getOut : α → Out) :
    S → List α → Prop
  | _, [] => True
  | state, a :: tail =>
      ∃ next, step state (getIn a) (getOut a) next ∧ SeqReplay step getIn getOut next tail

theorem seqReplay_iff_localReplay {S : Type s} {In : Type v} {Out : Type w} {α : Type t}
    {step : S → In → Out → S → Prop} {getIn : α → In} {getOut : α → Out}
    {init : S} {ops : List α} :
    SeqReplay step getIn getOut init ops ↔
      LocalReplay step init (ops.map fun a => ⟨getIn a, getOut a⟩) := by
  induction ops generalizing init with
  | nil =>
      exact ⟨fun _ => ⟨init, rfl⟩, fun _ => trivial⟩
  | cons a tail ih =>
      constructor
      · rintro ⟨next, hstep, htail⟩
        rcases ih.mp htail with ⟨fin, hfin⟩
        exact ⟨fin, next, hstep, hfin⟩
      · rintro ⟨fin, next, hstep, hfin⟩
        exact ⟨next, hstep, ih.mpr ⟨fin, hfin⟩⟩

end
section FiniteHistory

open AtomicHistory

variable {Obj : Type} [DecidableEq Obj] {Input Output State : Obj → Type}

abbrev TaggedHistory (Input Output : Obj → Type) :=
  History (Sigma Input) (Sigma Output)

def atObject (o : Obj) {h : TaggedHistory Input Output} (a : Chosen h) : Bool :=
  decide (a.input.1 = o)

def asTagged {h : TaggedHistory Input Output} (a : Chosen h) :
    Option (TaggedOp Input Output) :=
  if eq : a.output.1 = a.input.1 then
    some ⟨a.input.1, a.input.2, cast (congrArg Output eq) a.output.2⟩
  else none

private theorem asTagged_matches {h : TaggedHistory Input Output} {a : Chosen h}
    {b : TaggedOp Input Output} (tag : asTagged a = some b) :
    a.input = ⟨b.obj, b.input⟩ ∧ a.output = ⟨b.obj, b.output⟩ := by
  unfold asTagged at tag
  split at tag
  next eq =>
    cases Option.some.inj tag
    exact ⟨rfl, Sigma.ext eq (cast_heq _ _).symm⟩
  next => contradiction

/-- In the sequential product, the tags of the invocation and response agree
and only the addressed object's coordinate can change. -/
def TaggedStep (step : (o : Obj) → State o → Input o → Output o → State o → Prop)
    (s : ProductState State) (i : Sigma Input) (r : Sigma Output)
    (t : ProductState State) : Prop :=
  ∃ op : TaggedOp Input Output, i = ⟨op.obj, op.input⟩ ∧
    r = ⟨op.obj, op.output⟩ ∧ ProductStep step s op t

private theorem replay_of_tagged {h : TaggedHistory Input Output}
    {step : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init fin : ProductState State} {ops : List (Chosen h)}
    (tags : ∀ a ∈ ops, a.output.1 = a.input.1)
    (run : GlobalReplayTo step init (ops.filterMap asTagged) fin) :
    Replay (TaggedStep step) init ops := by
  induction ops generalizing init with
  | nil => trivial
  | cons a tail ih =>
    have eq := tags a (by simp)
    let b : TaggedOp Input Output :=
      ⟨a.input.1, a.input.2, cast (congrArg Output eq) a.output.2⟩
    have hit : asTagged a = some b := by simp [asTagged, eq, b]
    have matchTags := asTagged_matches hit
    simp only [List.filterMap_cons, hit, GlobalReplayTo] at run
    obtain ⟨next, trans, rest⟩ := run
    exact ⟨next, ⟨b, matchTags.1, matchTags.2, trans⟩,
      ih (fun c hc => tags c (List.mem_cons_of_mem _ hc)) rest⟩

private theorem project_filterMap {h : TaggedHistory Input Output}
    (o : Obj) (ops : List (Chosen h)) :
    project o (ops.filterMap asTagged) =
      project o ((ops.filter (atObject o)).filterMap asTagged) := by
  induction ops with
  | nil => rfl
  | cons a tail ih =>
    cases hit : asTagged a with
    | none =>
      by_cases own : a.input.1 = o <;>
        simp [atObject, own, hit, ih]
    | some b =>
      have owner := congrArg Sigma.fst (asTagged_matches hit).1
      by_cases own : a.input.1 = o
      · have same : b.obj = o := owner.symm.trans own
        simp [atObject, own, hit, project, same, ih]
      · have other : b.obj ≠ o := fun eq => own (owner.trans eq)
        simp [atObject, own, hit, other, ih]

/-- A local witness records global event positions but orders only calls to its
own object. Coverage refers to the object's observed responses; pending calls
can be included with a legal reply or omitted. -/
structure LocalLinearization {h : TaggedHistory Input Output}
    (step : (o : Obj) → State o → Input o → Output o → State o → Prop)
    (init : ProductState State) (o : Obj) where
  ops : List (Chosen h)
  valid : ∀ a ∈ ops, a.Valid
  owned : ∀ a ∈ ops, a.input.1 = o ∧ a.output.1 = o
  unique : (ops.map Chosen.invocation).Nodup
  covers : ∀ (r : Fin h.length) k (b : Output o),
    h.get r = .respond k ⟨o, b⟩ → some r ∈ ops.map Chosen.response
  order : ops.Pairwise (fun a b => ¬ RealTime h b a)
  replay : LocalReplay (step o) (init o) (project o (ops.filterMap asTagged))

private theorem filter_groups {α : Type} (owner : α → Obj) (group : Obj → List α)
    (owned : ∀ o a, a ∈ group o → owner a = o)
    (objects : List Obj) (unique : objects.Nodup) (o : Obj) :
    (objects.flatMap group).filter (fun a => decide (owner a = o)) =
      if o ∈ objects then group o else [] := by
  induction objects with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    have this : (group b).filter (fun a => decide (owner a = o)) =
        if b = o then group b else [] := by
      split
      next eq =>
        apply List.filter_eq_self.mpr
        intro a ha
        simp [owned b a ha, eq]
      next ne =>
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp [owned b a ha, ne]
    rw [List.flatMap_cons, List.filter_append, this, ih rest]
    by_cases same : b = o
    · subst b
      simp [fresh]
    · simp [same, Ne.symm same]

private theorem filter_stable_sort {α : Type} (cut : α → Nat) (keep : α → Bool)
    (xs : List α) (order : (xs.filter keep).Pairwise (fun a b => cut a ≤ cut b)) :
    (xs.mergeSort (fun a b => decide (cut a ≤ cut b))).filter keep = xs.filter keep := by
  let le := fun a b : α => decide (cut a ≤ cut b)
  have trans : ∀ a b c, le a b → le b c → le a c := by
    intro a b c ab bc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  have total : ∀ a b, le a b || le b a := by
    intro a b
    simpa [le] using Nat.le_total (cut a) (cut b)
  have sub := List.sublist_mergeSort trans total
    (order.imp (fun h => decide_eq_true h))
    (List.filter_sublist (p := keep) (l := xs))
  have filtered := sub.filter keep
  have idem : (xs.filter keep).filter keep = xs.filter keep := by
    simp [List.filter_filter]
  rw [idem] at filtered
  exact (filtered.eq_of_length ((List.mergeSort_perm xs le).filter keep).length_eq.symm).symm

omit [DecidableEq Obj] in
private theorem unique_groups {α β : Type} (owner : α → Obj) (key : α → β)
    (group : Obj → List α) (owned : ∀ o a, a ∈ group o → owner a = o)
    (keyOwner : ∀ o q a b, a ∈ group o → b ∈ group q → key a = key b → owner a = owner b)
    (keys : ∀ o, ((group o).map key).Nodup)
    (objects : List Obj) (unique : objects.Nodup) :
    ((objects.flatMap group).map key).Nodup := by
  induction objects with
  | nil => simp
  | cons o os ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨keys o, ih rest, ?_⟩
    intro k hk k' hk' eq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨other, others, member⟩ := List.mem_flatMap.mp hb
    exact fresh (((owned o a ha).symm.trans ((keyOwner o other a b ha member eq).trans
      (owned other b member))) ▸ others)

/-- Locality of finite linearization for a finite family of heterogeneous
objects. Local witness orders and the observed history determine feasible cuts.
A stable merge preserves each local witness, even when cuts coincide. -/
theorem linearization_of_local {h : TaggedHistory Input Output}
    {step : (o : Obj) → State o → Input o → Output o → State o → Prop}
    {init : ProductState State}
    (wf : WellFormed h) (objects : List Obj) (unique : objects.Nodup)
    (all : ∀ o, o ∈ objects) (localOrder : (o : Obj) → LocalLinearization (h := h) step init o) :
    ∃ ops : List (Chosen h), Linearization (TaggedStep step) init h ops ∧
      ∀ o, ops.filter (atObject o) = (localOrder o).ops := by
  let group := fun o => placeFrom 0 (localOrder o).ops
  let xs := objects.flatMap group
  let sorted := xs.mergeSort (fun a b => decide (a.2 ≤ b.2))
  have placement : ∀ o, Placement (group o) := fun o =>
    placement_of_valid_order wf (localOrder o).valid (localOrder o).order
  have member : ∀ {o p}, p ∈ group o → p.1 ∈ (localOrder o).ops := by
    intro o p hp
    exact placeFrom_ops 0 (localOrder o).ops ▸ List.mem_map_of_mem hp
  have owner : ∀ o p, p ∈ group o → p.1.input.1 = o :=
    fun o p hp => ((localOrder o).owned _ (member hp)).1
  have ownFilter : ∀ o, xs.filter (atObject o ∘ Prod.fst) = group o := by
    intro o
    simpa [xs, atObject, all o, Function.comp_def] using filter_groups (fun p : Placed h => p.1.input.1)
      group owner objects unique o
  have sortedFilter : ∀ o, (sorted.map Prod.fst).filter (atObject o) = (localOrder o).ops := by
    intro o
    rw [List.filter_map, filter_stable_sort Prod.snd _ xs (by rw [ownFilter]; exact (placement o).2),
      ownFilter]
    exact placeFrom_ops 0 (localOrder o).ops
  have perm : sorted.Perm xs := List.mergeSort_perm ..
  have belong : ∀ a ∈ sorted.map Prod.fst, ∃ o, a ∈ (localOrder o).ops := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨o, _, hg⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hp)
    exact ⟨o, member hg⟩
  have unmergedUnique : (xs.map (Chosen.invocation ∘ Prod.fst)).Nodup := by
    apply unique_groups (fun p => p.1.input.1) _ group owner _ _ objects unique
    · intro o q p r hp hr eq
      have first := ((localOrder o).valid p.1 (member hp)).1
      have second := ((localOrder q).valid r.1 (member hr)).1
      change p.1.invocation = r.1.invocation at eq
      rw [eq] at first
      exact congrArg Sigma.fst (Event.invoke.inj (first.symm.trans second)).2
    · intro o
      rw [← List.map_map, placeFrom_ops]
      exact (localOrder o).unique
  refine ⟨sorted.map Prod.fst, interval_sound (points := sorted) ⟨?_, ?_, ?_⟩, sortedFilter⟩
  · refine ⟨wf, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨o, ho⟩ := belong a ha
      exact (localOrder o).valid a ho
    · simpa only [List.map_map] using (perm.map (Chosen.invocation ∘ Prod.fst)).nodup_iff.mpr unmergedUnique
    · intro r reply
      cases eq : h.get r with
      | invoke => rw [eq] at reply; contradiction
      | respond k b =>
        obtain ⟨o, value⟩ := b
        obtain ⟨a, ha, eqr⟩ := List.mem_map.mp ((localOrder o).covers r k value eq)
        have ha' : a ∈ (sorted.map Prod.fst).filter (atObject o) := sortedFilter o ▸ ha
        exact List.mem_map.mpr ⟨a, (List.mem_filter.mp ha').1, eqr⟩

  · have run : GlobalReplay step init ((sorted.map Prod.fst).filterMap asTagged) := by
      apply globalReplay_iff_local.mpr
      intro o
      rw [project_filterMap, sortedFilter]
      exact (localOrder o).replay
    obtain ⟨_, replay⟩ := run
    apply replay_of_tagged (run := replay)
    intro a ha
    obtain ⟨o, ho⟩ := belong a ha
    exact ((localOrder o).owned a ho).2.trans ((localOrder o).owned a ho).1.symm
  · refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨o, _, hg⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hp)
      exact (placement o).1 p hg
    · exact (List.pairwise_mergeSort
        (le := fun a b : Placed h => decide (a.2 ≤ b.2))
        (fun a b c ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
        (fun a b => by simpa using Nat.le_total a.2 b.2) xs).imp (fun h => of_decide_eq_true h)

/-- A deterministic heterogeneous product runs the addressed local transition
and sets precisely that coordinate to the returned state. -/
def deterministicProduct
    (step : (o : Obj) → State o → Input o → Output o × State o)
    (s : ProductState State) (a : Sigma Input) : Sigma Output × ProductState State :=
  let result := step a.1 (s a.1) a.2
  (⟨a.1, result.1⟩, update s a.1 result.2)

private theorem taggedStep_deterministic
    (step : (o : Obj) → State o → Input o → Output o × State o)
    {s t : ProductState State} {a : Sigma Input} {b : Sigma Output}
    (h : TaggedStep (fun o => DeterministicStep (step o)) s a b t) :
    DeterministicStep (deterministicProduct step) s a b t := by
  obtain ⟨op, rfl, rfl, localStep, frame⟩ := h
  unfold DeterministicStep at localStep ⊢
  have output := congrArg Prod.fst localStep
  have state := congrArg Prod.snd localStep
  refine Prod.ext (congrArg (Sigma.mk op.obj) output) ?_
  funext o
  by_cases eq : o = op.obj
  · subst o
    simpa [deterministicProduct] using state
  · simpa [deterministicProduct, update_ne s (Ne.symm eq)] using (frame o eq).symm

private theorem replay_imp {S I O : Type} {h : History I O}
    {single combined : S → I → O → S → Prop}
    (imp : ∀ s i o t, single s i o t → combined s i o t)
    {s : S} {ops : List (Chosen h)} (run : Replay single s ops) :
    Replay combined s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons a tail ih =>
    obtain ⟨next, head, rest⟩ := run
    exact ⟨next, imp s a.input a.output next head, ih rest⟩

/-- Per-prefix local linearizations for deterministic objects yield a single
ordered witness for the full product stream. Each prefix may choose its own
local orders and pending calls. -/
theorem infinite_linearization_of_local
    (step : (o : Obj) → State o → Input o → Output o × State o)
    (init : ProductState State) (stream : Nat → Event (Sigma Input) (Sigma Output))
    (objects : List Obj) (unique : objects.Nodup) (all : ∀ o, o ∈ objects)
    (wf : ∀ n, WellFormed (streamPrefix stream n))
    (localOrder : ∀ n o, LocalLinearization (h := streamPrefix stream n)
      (fun o => DeterministicStep (step o)) init o) :
    Nonempty (InfiniteIntervalWitness (deterministicProduct step) init stream) := by
  apply infiniteIntervalWitness_of_linearizable_prefixes
  intro n
  obtain ⟨ops, ⟨selection, replay, order⟩, _⟩ :=
    linearization_of_local (wf n) objects unique all (localOrder n)
  exact ⟨ops, selection, replay_imp (fun _ _ _ _ => taggedStep_deterministic step) replay, order⟩

end FiniteHistory

section FairCompletion

open IOA

/-- Every eligible invocation in the word has a later matching response.
For a failure-aware contract eligibility can restrict the client ports. -/
def Completes {Act : Type} (invocation : Act → Prop)
    (matchingResponse : Act → Act → Prop) (w : Word Act) : Prop :=
  ∀ n a, w.get? n = some a → invocation a →
    ∃ m b, n < m ∧ w.get? m = some b ∧ matchingResponse a b

/-- An eligible invocation cannot lose its completion when other components
are interleaved. The compatible product projects to a *fair* local trace;
packing that trace preserves the order and identity of its retained actions. -/
theorem fair_product_completes
    {ι Act : Type} [Countable ι] {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act}
    (compatible : FamilyCompatible A) (tasks : ∀ i, TaskPartition (A i))
    (i : ι) {invocation : Act → Prop} {matchingResponse : Act → Act → Prop}
    (visible : ∀ a, invocation a → signature (A i) a = true)
    (localCompletion : ∀ w, IsFairTrace (tasks i) w → Completes invocation matchingResponse w)
    {w : Word Act} (hw : IsFairTrace (familyTaskPartition compatible tasks) w) :
    Completes invocation matchingResponse w := by
  have localFair := family_fair_trace_projection compatible tasks hw i
  have progress := localCompletion _ localFair
  let keep := Option.guard (signature (A i))
  intro n a occurrence eligible
  have kept : (w.get? n).bind keep = some a := by
    simp [keep, occurrence, Option.guard, visible a eligible]
  have projected := Word.filterMap_at_count w keep kept
  obtain ⟨k, b, later, response, matching⟩ := progress _ a projected eligible
  obtain ⟨m, rank, lifted⟩ := (Word.filterMap_get?_iff w keep k b).mp response
  have laterGlobal : n < m := by
    apply Nat.lt_of_not_ge
    intro le
    exact Nat.not_lt_of_ge (show w.count keep m ≤ w.count keep n from
      Word.rank_mono _ le) (rank ▸ later)
  have responseGlobal : w.get? m = some b := by
    cases he : w.get? m with
    | none => simp [he] at lifted
    | some a =>
      by_cases ha : signature (A i) a = true
      · simpa [he, keep, Option.guard, ha] using lifted
      · simp [he, keep, Option.guard, ha] at lifted
  exact ⟨m, b, laterGlobal, responseGlobal, matching⟩

end FairCompletion

end DistributedAlgorithms.SharedMemory.AtomicComposition

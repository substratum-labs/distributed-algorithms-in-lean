import DistributedAlgorithms.MutualExclusion.Model
import DistributedAlgorithms.IOA.Simulation

/-! The replacement user can retire from requesting at initialization or on any
port or private step. Thus even a user with no events in the prefix can retire. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay

variable {n : Nat} {M : Signature n}

@[reducible] def returning (M : Signature n) : Collection M where
  User _ := Region × Bool
  region := Prod.fst
  start u := u.1 = .remainder
  init _ := ⟨(.remainder, false), rfl⟩
  remainder h := h
  send b u v := u.1 = b.source ∧ v.1 = b.target ∧
    (b = .tryEntry → u.2 = true) ∧ (u.2 = false → v.2 = false)
  receive b u v := v.1 = b.target ∧ (u.2 = false → v.2 = false)
  internal _ u v := u.2 = true ∧ v.1 = u.1
  receptive b _ := ⟨(b.target,false),rfl,fun _ => rfl⟩
  sends h := ⟨h.1,h.2.1⟩
  receives h := h.1
  silent h := h.2

abbrev Retired (s : Config (returning M)) := ∀ i, (s.2 i).2 = false

def copyState (U : Collection M) (s : Config U) (flags : Fin n → Bool) :
    Config (returning M) := (s.1, fun i => (regionAt U s i, flags i))

private theorem replay_one {A : Machine M} {U : Collection M} {s t : Config U}
    {a : Label M} (st : (closed A U).step s a t) (flags : Fin n → Bool) :
    ∃ prior, (closed A (returning M)).step (copyState U s prior) a (copyState U t flags) := by
  obtain ⟨i,op⟩ := a
  obtain ⟨sys,usr,away⟩ := st
  have frame {f : Fin n → Bool} (hf : ∀ j, j ≠ i → flags j = f j) :
      ∀ j, j ≠ i → (copyState U t flags).2 j = (copyState U s f).2 j := by
    intro j ne
    exact Prod.ext (congrArg U.region (away j ne)) (hf j ne)
  let prior := Function.update flags i true
  have atOwner : prior i = true := Function.update_self ..
  have elsewhere : ∀ j, j ≠ i → flags j = prior j := fun _ ne => (Function.update_of_ne ne ..).symm
  cases op with
  | port d b =>
    refine ⟨prior,sys,?_,frame elsewhere⟩
    cases d with
    | input =>
      have h := U.sends usr
      exact ⟨h.1,h.2,fun _ => atOwner,fun h => False.elim (Bool.noConfusion (atOwner.symm.trans h))⟩
    | output =>
      exact ⟨U.receives usr,fun h => False.elim (Bool.noConfusion (atOwner.symm.trans h))⟩
  | user a => exact ⟨prior,sys,⟨atOwner,U.silent usr⟩,frame elsewhere⟩
  | _ =>
    exact ⟨flags,sys,Prod.ext (congrArg U.region usr) rfl,frame (fun _ _ => rfl)⟩

/-- Backward induction chooses flags only. The same labels and the same Chapter 9
machine states, including the heap, realize each step of the given prefix. -/
theorem replay_prefix {A : Machine M} {U : Collection M} {z s as}
    (run : Execution (closed A U) z as s) (flags : Fin n → Bool) :
    ∃ prior, Execution (closed A (returning M)) (copyState U z prior) as (copyState U s flags) := by
  induction run with
  | nil => exact ⟨flags,.nil _⟩
  | cons st _ ih =>
    obtain ⟨middle,tail⟩ := ih
    obtain ⟨prior,head⟩ := replay_one st middle
    exact ⟨prior,.cons head tail⟩

def tasks (A : Machine M) (U : Collection M) : TaskPartition (closed A U) where
  Task := Fin n × Bool
  member c a := (a.1,processOp a.2) = c
  nonempty := by
    rintro ⟨i,b⟩
    cases b with
    | false => exact ⟨⟨i,.port .input .release⟩,rfl⟩
    | true => exact ⟨⟨i,.port .output .grant⟩,rfl⟩
  covers := by
    rintro ⟨i,op⟩
    refine ⟨fun _ => ⟨_,rfl⟩, fun _ => ?_⟩
    cases op with
    | port d b => cases d <;> exact Or.inl rfl
    | _ => exact Or.inr rfl
  disjoint h k := h.symm.trans k

theorem tasks_process (A : Machine M) (U : Collection M) : ProcessTasks (tasks A U) where
  process i := ⟨(i,true),fun _ => Prod.mk.injEq .. |>.to_iff⟩
  sameOwner h k := congrArg Prod.fst (h.trans k.symm)

theorem reachable_at {A : Machine M} {U : Collection M} {r : Path (Config U) (Label M)}
    (run : r.IsExecution (closed A U)) (k) : Reachable A U (r.stateAt k) := by
  induction k with
  | zero => exact ⟨_,[],run.1,.nil _⟩
  | succ k ih =>
    cases h : r.events.get? k with
    | none => simpa [Path.stateAt,h] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      obtain ⟨z,as,hz,seg⟩ := ih
      exact ⟨z,_,hz,by simpa [Path.stateAt,h] using seg.snoc (run.2 k a t h)⟩

/-- The joined fair execution includes the replay of these exact labels.
Each user's flag is already down at the join boundary. -/
theorem returning_extension {A : Machine M} {U : Collection M} {z s as}
    (run : InitialExecution (closed A U) z as s) :
    ∃ (r : Path (Config (returning M)) (Label M)) (k : Nat),
      r.IsFairExecution (tasks A (returning M)) ∧ r.stateAt k = copyState U s (fun _ => false) ∧
      ∃ xs : List (Label M × Config (returning M)), xs.length = k ∧ xs.map Prod.fst = as ∧
        ∀ j < k, r.events.get? j = xs[j]? := by
  obtain ⟨flags, seg⟩ := replay_prefix run.2 (fun _ => false)
  obtain ⟨xs,labels,legal,last⟩ := seg.exists_path
  let p := Path.ofList (copyState U z flags) xs
  have good : p.IsExecution (closed A (returning M)) :=
    ⟨⟨run.1.1,fun i => U.remainder (run.1.2 i)⟩,legal⟩
  obtain ⟨suffix,r,join,_⟩ := fair_execution_extension (tasks A (returning M)) good
    (xs := xs) rfl
  refine ⟨r,xs.length,join.execution,join.boundary.trans (join.suffix_start.trans last),
    xs,rfl,labels,?_⟩
  intro j hj
  rw [join.path_eq]
  exact Path.join_event_lt p suffix rfl hj

theorem retired_step {A : Machine M} {s t : Config (returning M)} {a}
    (quiet : Retired s) (st : (closed A (returning M)).step s a t) : Retired t := by
  obtain ⟨i,op⟩ := a
  intro j
  by_cases eq : j = i
  · subst j
    have h := st.2.1
    cases op with
    | port d b => cases d with
      | input => exact h.2.2.2 (quiet i)
      | output => exact h.2 (quiet i)
    | user b => exact False.elim (Bool.noConfusion ((quiet i).symm.trans h.1))
    | _ => exact (congrArg Prod.snd h).trans (quiet i)
  · exact (congrArg Prod.snd (st.2.2 j eq)).trans (quiet j)

theorem retired_suffix {A : Machine M} {r : Path (Config (returning M)) (Label M)}
    (legal : r.Legal (closed A (returning M))) {k} (quiet : Retired (r.stateAt k))
    {l} (le : k ≤ l) : Retired (r.stateAt l) := by
  induction le with
  | refl => exact quiet
  | step le ih =>
    rename_i m
    cases h : r.events.get? m with
    | none => simpa only [Path.stateAt,h] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      simpa only [Path.stateAt,h] using retired_step ih (legal m a t h)

theorem no_fresh_try {A : Machine M} {r : Path (Config (returning M)) (Label M)}
    (legal : r.Legal (closed A (returning M))) {k} (quiet : Retired (r.stateAt k))
    {l} (le : k ≤ l) (i) (t) :
    r.events.get? l ≠ some (⟨i,.port .input .tryEntry⟩,t) := by
  intro he
  have openFlag := (legal l _ t he).2.1.2.2.1 rfl
  exact Bool.noConfusion ((retired_suffix legal quiet le i).symm.trans openFlag)

end DistributedAlgorithms.MutualExclusion

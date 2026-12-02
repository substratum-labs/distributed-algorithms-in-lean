import DistributedAlgorithms.MutualExclusion.Enabledness

/-! Read the user region from a Chapter 9 execution even when the original
user does not store a program counter identifying that region. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay

variable {n : Nat} {M : Signature n}

/-- Reachability of one user along a well-formed interface history. Private
steps may occur between any two ports. -/
inductive UserHistory (A : Machine M) (i : Fin n) : M.User i → Region → Prop where
  | start {u} : A.userStart i u → UserHistory A i u .remainder
  | send {u v} (b : Request) : UserHistory A i u b.source →
      A.userPort (d := .input) b u v → UserHistory A i v b.target
  | receive {u v} (b : Reply) : UserHistory A i u b.source →
      A.userPort (d := .output) b u v → UserHistory A i v b.target
  | privateStep {u v r} (b : M.Private i) : UserHistory A i u r →
      A.privateStep b u v → UserHistory A i v r

/-- The raw user cannot be the first endpoint to break the cycle. There is
no condition on its behavior after an ill-formed interaction. -/
def UsersPreserve (A : Machine M) := ∀ i u r, UserHistory A i u r → ∀ (b : Request) v,
  A.userPort (d := .input) b u v → r = b.source

@[reducible] def observed (A : Machine M) : Collection M where
  User i := M.User i × Region
  region := Prod.snd
  start := fun {i} u => A.userStart i u.1 ∧ u.2 = .remainder
  init i := by obtain ⟨u,h⟩ := A.userInit i; exact ⟨(u,.remainder),h,rfl⟩
  remainder h := h.2
  send b u v := A.userPort (d := .input) b u.1 v.1 ∧ u.2 = b.source ∧ v.2 = b.target
  receive b u v := A.userPort (d := .output) b u.1 v.1 ∧ v.2 = b.target
  internal b u v := A.privateStep b u.1 v.1 ∧ v.2 = u.2
  receptive b u := by
    obtain ⟨v,h⟩ := A.userInput b u.1
    exact ⟨(v,b.target),h,rfl⟩
  sends h := h.2
  receives h := h.2
  silent h := h.2

def mark {i} (r : Region) : Op (ports M) i → Region
  | .port .input b => Request.target b
  | .port .output b => Reply.target b
  | _ => r

def record (rs : Fin n → Region) (a : Label M) :=
  Function.update rs a.1 (mark (rs a.1) a.2)

def annotate (A : Machine M) (s : State (ports M)) (rs : Fin n → Region) :
    Config (observed A) := (s.1,fun i => (s.2 i,rs i))

private theorem observe_one {A : Machine M} (sol : Solves A) (users : UsersPreserve A)
    {s t : State (ports M)} {rs} (reach : Reachable A _ (annotate A s rs))
    (hist : ∀ i, UserHistory A i (s.2 i) (rs i)) {a}
    (st : (SharedMemory.LocalReplay.closed A).step s a t) :
    (closed A (observed A)).step (annotate A s rs) a (annotate A t (record rs a)) ∧
    ∀ j, UserHistory A j (t.2 j) (record rs a j) := by
  obtain ⟨i,op⟩ := a
  obtain ⟨sys,usr,away⟩ := (closed_step_iff A).mp st
  have here : record rs ⟨i,op⟩ i = mark (rs i) op := Function.update_self ..
  have frame {j} (ne : j ≠ i) : record rs ⟨i,op⟩ j = rs j := Function.update_of_ne ne ..
  have step : (closed A (observed A)).step (annotate A s rs) ⟨i,op⟩
      (annotate A t (record rs ⟨i,op⟩)) := by
    refine ⟨sys,?_,fun j ne => Prod.ext (away j ne) (frame ne)⟩
    cases op with
    | port d b => cases d with
      | input => exact ⟨usr,users i _ _ (hist i) b _ usr,here⟩
      | output => exact ⟨usr,here⟩
    | user b => exact ⟨usr,here⟩
    | _ => exact Prod.ext usr here
  refine ⟨step,fun j => ?_⟩
  by_cases eq : j = i
  · subst j
    rw [here]
    cases op with
    | port d b => cases d with
      | input => exact .send b (users i _ _ (hist i) b _ usr ▸ hist i) usr
      | output =>
        have src : rs i = Reply.source b := sol.wellFormed _ _ reach i b _ step
        exact .receive b (src ▸ hist i) usr
    | user b => exact .privateStep b (hist i) usr
    | _ => exact usr ▸ hist i
  · rw [frame eq,away j eq]
    exact hist j

private theorem observe_run {A : Machine M} (sol : Solves A) (users : UsersPreserve A)
    {s t : State (ports M)} {as} (run : Execution (SharedMemory.LocalReplay.closed A) s as t)
    (rs : Fin n → Region) (reach : Reachable A _ (annotate A s rs))
    (hist : ∀ i, UserHistory A i (s.2 i) (rs i)) :
    Execution (closed A (observed A)) (annotate A s rs) as (annotate A t (as.foldl record rs)) := by
  induction run generalizing rs with
  | nil => exact .nil _
  | cons st _ ih =>
    obtain ⟨step,next⟩ := observe_one sol users reach hist st
    obtain ⟨z,as,init,past⟩ := reach
    exact .cons step (ih _ ⟨z,_,init,past.snoc step⟩ next)

/-- Lift the very same initialized prefix, carrying one last-event observer
per user. The original machine and private user states remain its coordinates. -/
theorem observe_prefix {A : Machine M} (sol : Solves A) (users : UsersPreserve A)
    {z s : State (ports M)} {as} (run : InitialExecution (SharedMemory.LocalReplay.closed A) z as s) :
    InitialExecution (closed A (observed A)) (annotate A z (fun _ => .remainder)) as
      (annotate A s (as.foldl record (fun _ => .remainder))) := by
  let rs : Fin n → Region := fun _ => .remainder
  obtain ⟨init,us⟩ := (initial_iff A z).mp run.1
  have start : (closed A (observed A)).initial (annotate A z rs) :=
    ⟨init,fun j => ⟨us j,rfl⟩⟩
  exact ⟨start,observe_run sol users run.2 rs ⟨annotate A z rs,[],start,.nil _⟩
    (fun j => .start (us j))⟩

/-- Lemma 10.1 on the unmodified Chapter 9 product. The active region is
computed solely from the given prefix. The resulting step uses the original
user's private state and the original shared heap. -/
theorem enabled_at_raw_prefix {A : Machine M} (sol : Solves A) (users : UsersPreserve A)
    {z s : State (ports M)} {as} (run : InitialExecution (SharedMemory.LocalReplay.closed A) z as s)
    {i} (active : Active (as.foldl record (fun _ => .remainder) i)) :
    ∃ a t, Owned i a ∧ (SharedMemory.LocalReplay.closed A).step s a t := by
  have endState : Reachable A _ (annotate A s (as.foldl record (fun _ => .remainder))) :=
    ⟨_,as,observe_prefix sol users run⟩
  obtain ⟨⟨j,op⟩,t,own,sys,usr,away⟩ := enabled_of_active sol endState (i := i) active
  refine ⟨⟨j,op⟩,(t.1,fun k => (t.2 k).1),own,(closed_step_iff A).2
    ⟨sys,?_,fun k ne => congrArg Prod.fst (away k ne)⟩⟩
  cases op with
  | port d b => cases d <;> exact usr.1
  | user _ => exact usr.1
  | _ => exact congrArg Prod.fst usr

end DistributedAlgorithms.MutualExclusion

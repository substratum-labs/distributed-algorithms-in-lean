import DistributedAlgorithms.MutualExclusion.ReturningUsers

/-! Lynch §10.5.1. Each ready access takes exactly one typed register argument. -/
namespace DistributedAlgorithms.MutualExclusion.Peterson

open IOA
open SharedMemory.LocalReplay (Signature Direction Op)

abbrev Id := Fin 2

def peer (i : Id) : Id := 1 - i

@[simp] theorem peer_peer (i : Id) : peer (peer i) = i := by decide +revert
@[simp] theorem peer_ne (i : Id) : peer i ≠ i := by decide +revert
theorem eq_peer {i j : Id} : j ≠ i → j = peer i := by decide +revert

inductive PC where
  | rem | setFlag | setTurn | checkFlag | checkTurn | leaveTry | critical | reset | leaveExit
  deriving DecidableEq

def PC.region : PC → Region
  | .rem => .remainder
  | .critical => .critical
  | .reset | .leaveExit => .exit
  | _ => .trying

def PC.flag : PC → Bool
  | .rem | .leaveExit | .setFlag => false
  | _ => true

inductive Register where
  | turn | flag (i : Id)
  deriving DecidableEq

abbrev Register.Value : Register → Type
  | .turn => Id
  | .flag _ => Bool

inductive Access (i : Id) : Register → Type
  | setFlag : Access i (.flag i)
  | setTurn : Access i .turn
  | checkFlag : Access i (.flag (peer i))
  | checkTurn : Access i .turn
  | reset : Access i (.flag i)

def Access.source {i x} : Access i x → PC
  | .setFlag => .setFlag
  | .setTurn => .setTurn
  | .checkFlag => .checkFlag
  | .checkTurn => .checkTurn
  | .reset => .reset

def Access.result {i x} (a : Access i x) : x.Value → PC × x.Value :=
  match a with
  | .setFlag => fun _ => (.setTurn, true)
  | .setTurn => fun _ => (.checkFlag, i)
  | .checkFlag => fun f => (if f then .checkTurn else .leaveTry, f)
  | .checkTurn => fun o => (if o = i then .checkFlag else .leaveTry, o)
  | .reset => fun _ => (.leaveExit, false)

def signature : Signature 2 where
  Var := Register
  Value := Register.Value
  Proc _ := PC
  User _ := Region
  Port _ d := match d with | .input => Request | .output => Reply
  Local _ := Empty
  Access := Access
  Private _ := Unit

def portRule {d : Direction} : (ports signature).Port i d → PC → PC → Prop :=
  match d with
  | .input => fun b _ q => q = match b with | .tryEntry => .setFlag | .release => .reset
  | .output => fun b p q => match b with
    | .grant => p = .leaveTry ∧ q = .critical
    | .done => p = .leaveExit ∧ q = .rem

def machine : Machine signature where
  procStart _ p := p = .rem
  varStart x := match x with | .turn => fun _ => True | .flag _ => fun f => f = false
  userStart _ u := u = .remainder
  procInit _ := ⟨_,rfl⟩
  varInit x := by cases x with
    | turn => exact ⟨(0 : Id),trivial⟩
    | flag _ => exact ⟨_,rfl⟩
  userInit _ := ⟨_,rfl⟩
  port := portRule
  localStep a := nomatch a
  ready a p := p = Access.source a
  outcome a _ v q w := (q,w) = Access.result a v
  accessTotal _ _ _ _ := ⟨_,_,rfl⟩
  userPort := fun {i d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_,rfl⟩
  userInput _ _ := ⟨_,rfl⟩

def cyclicUsers : Collection signature where
  User _ := Region
  region u := u
  start u := u = .remainder
  init _ := ⟨_,rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal _ u v := v = u
  receptive _ _ := ⟨_,rfl⟩
  sends h := h
  receives h := h
  silent h := h

/-- The unique nonprivate action at each location in a well-formed composition. -/
def PC.op (i : Id) : PC → Op (ports signature) i
  | .rem => .port .input .tryEntry
  | .critical => .port .input .release
  | .setFlag => .access _ Access.setFlag
  | .setTurn => .access _ Access.setTurn
  | .checkFlag => .access _ Access.checkFlag
  | .checkTurn => .access _ Access.checkTurn
  | .leaveTry => .port .output .grant
  | .reset => .access _ Access.reset
  | .leaveExit => .port .output .done

/-- Orient the two locations and the turn register towards one process. -/
@[ext] structure View where
  own : PC
  other : PC
  mine : Bool
  deriving DecidableEq

def View.swap (v : View) : View := ⟨v.other,v.own,!v.mine⟩

@[simp] theorem View.swap_swap (v : View) : v.swap.swap = v := by cases v; simp [View.swap]

def View.advance (v : View) : View :=
  let p := match v.own with
    | .rem => PC.setFlag
    | .setFlag => .setTurn
    | .setTurn => .checkFlag
    | .checkFlag => if v.other.flag then .checkTurn else .leaveTry
    | .checkTurn => if v.mine then .checkFlag else .leaveTry
    | .leaveTry => .critical
    | .critical => .reset
    | .reset => .leaveExit
    | .leaveExit => .rem
  ⟨p, v.other, if v.own = .setTurn then true else v.mine⟩

variable {U : Collection signature}

def isMine (o i : Id) := decide (o = i)

def view (s : Config U) (i : Id) : View :=
  ⟨s.1.proc i, s.1.proc (peer i), isMine (s.1.heap .turn) i⟩

theorem view_peer (s : Config U) (i : Id) : view s (peer i) = (view s i).swap := by
  have opp (o : Id) : decide (o = peer i) = !decide (o = i) := by decide +revert
  unfold view View.swap
  rw [peer_peer,show isMine (s.1.heap .turn) (peer i) = !isMine (s.1.heap .turn) i from opp _]

def Aligned (s : Config U) := ∀ i, s.1.heap (.flag i) = (s.1.proc i).flag ∧
  regionAt U s i = (s.1.proc i).region

def Describes (v : View) (i : Id) (op : Op (ports signature) i) (w : View) : Prop :=
  (op = .user () ∧ w = v) ∨ (op = v.own.op i ∧ w = v.advance)

private theorem access_view {s t : Config U} {i x} (a : Access i x)
    (inv : Aligned s) (hp : s.1.proc i = a.source)
    (out : (t.1.proc i,t.1.heap x) = a.result (s.1.heap x))
    (away : ∀ y, y ≠ x → t.1.heap y = s.1.heap y)
    (frame : t.1.proc (peer i) = s.1.proc (peer i)) :
    Describes (view s i) i (.access x a) (view t i) ∧
    t.1.heap (.flag i) = (t.1.proc i).flag ∧
    (t.1.proc i).region = (s.1.proc i).region ∧
    t.1.heap (.flag (peer i)) = s.1.heap (.flag (peer i)) := by
  have pc := congrArg Prod.fst out
  have val := congrArg Prod.snd out
  cases a with
  | setFlag | setTurn | reset =>
    simp only [Access.result,Access.source] at hp pc val
    refine ⟨Or.inr ⟨by simp [view,hp,PC.op], ?_⟩, ?_, ?_, away _ (by simp)⟩ <;>
      simp [view,View.advance,hp,pc,val,frame,away,PC.flag,PC.region] <;> first | rfl | simp [isMine] | simpa [hp,PC.flag] using (inv i).1
  | checkFlag =>
    simp only [Access.result,Access.source] at hp pc val
    rw [(inv (peer i)).1] at pc
    cases hf : (s.1.proc (peer i)).flag <;>
      refine ⟨Or.inr ⟨by simp [view,hp,PC.op], ?_⟩, ?_, ?_, val⟩ <;>
      simp [view,View.advance,hp,pc,hf,frame,away,Ne.symm (peer_ne i),PC.region] <;>
      simpa [hp,PC.flag] using (inv i).1
  | checkTurn =>
    simp only [Access.result,Access.source] at hp pc val
    by_cases hm : @Eq Id (s.1.heap Register.turn) i <;>
      refine ⟨Or.inr ⟨by simp [view,hp,PC.op], ?_⟩, ?_, ?_, away _ (by simp)⟩ <;>
      simp [view,View.advance,hp,pc,hm,frame,val,away,PC.region,isMine] <;>
      simpa [hp,PC.flag] using (inv i).1

theorem simulate_step {s t : Config U} {i op} (inv : Aligned s)
    (st : (closed machine U).step s ⟨i,op⟩ t) :
    Describes (view s i) i op (view t i) ∧ Aligned t := by
  obtain ⟨⟨effect,frame⟩,user,users⟩ := st
  have lift (desc : Describes (view s i) i op (view t i))
      (flag : t.1.heap (.flag i) = (t.1.proc i).flag)
      (reg : regionAt U t i = (t.1.proc i).region)
      (other : t.1.heap (.flag (peer i)) = s.1.heap (.flag (peer i))) :
      Describes (view s i) i op (view t i) ∧ Aligned t := by
    refine ⟨desc,fun j => ?_⟩
    by_cases eq : j = i
    · subst j; exact ⟨flag,reg⟩
    · rw [frame j eq]
      exact ⟨(eq_peer eq ▸ other).trans (inv j).1,
        (congrArg U.region (users j eq)).trans (inv j).2⟩
  have fr := frame _ (peer_ne i)
  cases op with
  | internal a => exact nomatch a
  | access x a =>
    obtain ⟨d,f,r,other⟩ := access_view a inv effect.1 effect.2.1 effect.2.2 fr
    exact lift d f ((congrArg U.region user).trans ((inv i).2.trans r.symm)) other
  | user a =>
    obtain ⟨pc,heap⟩ := effect
    exact lift (.inl ⟨rfl,by simp [view,pc,heap,fr]⟩)
      (by rw [pc,heap]; exact (inv i).1)
      (by rw [pc]; exact (U.silent user).trans (inv i).2) (by rw [heap])
  | port d b =>
    obtain ⟨pc,heap⟩ := effect
    have flag := (inv i).1
    cases d with
    | input =>
      obtain ⟨src,dst⟩ := U.sends user
      change regionAt U s i = _ at src
      rw [(inv i).2] at src
      change Request at b
      cases b with
      | tryEntry =>
        have hp := (show ∀ p : PC, p.region = .remainder → p = .rem by intro p; cases p <;> decide) _ src
        change t.1.proc i = PC.setFlag at pc
        apply lift (.inr ⟨by simp [view,hp,PC.op], by simp [view,View.advance,hp,pc,heap,fr]⟩)
          (by rw [heap,flag,hp,pc]; rfl) (by rw [pc]; exact dst) (by rw [heap])
      | release =>
        have hp := (show ∀ p : PC, p.region = .critical → p = .critical by intro p; cases p <;> decide) _ src
        change t.1.proc i = PC.reset at pc
        apply lift (.inr ⟨by simp [view,hp,PC.op], by simp [view,View.advance,hp,pc,heap,fr]⟩)
          (by rw [heap,flag,hp,pc]; rfl) (by rw [pc]; exact dst) (by rw [heap])
    | output =>
      have dst := U.receives user
      change Reply at b
      cases b <;> obtain ⟨hp,hq⟩ := pc <;>
        apply lift (.inr ⟨by simp [view,hp,PC.op], by simp [view,View.advance,hp,hq,heap,fr]⟩)
          (by rw [heap,flag,hp,hq]; rfl) (by rw [hq]; exact dst) (by rw [heap])

end DistributedAlgorithms.MutualExclusion.Peterson

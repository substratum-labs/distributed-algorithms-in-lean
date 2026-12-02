import DistributedAlgorithms.MutualExclusion.Model
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-! PetersonNP, Lynch §10.5.2, pp. 283–287, with the published correction
to the set-flag guard on p. 286. Parameter `m` gives a population of `m+2`.
The register for printed level `k+1` has index `k`. -/
namespace DistributedAlgorithms.MutualExclusion.PetersonNP

open SharedMemory.LocalReplay (Signature Direction Op)

abbrev Id (m : Nat) := Fin (m+2)
abbrev Level (m : Nat) := Fin (m+1)
variable {m : Nat}

/-- Reachable process locations. The saved set is empty at every location except check-flag.
Remainder and leave-exit have level one. Leave-try through reset have
the final level. Encoding these facts in the locations also fixes reset. -/
inductive PC (m : Nat) where
  | rem | setFlag (k : Level m) | setTurn (k : Level m)
  | checkFlag (k : Level m) (seen : Finset (Id m)) | checkTurn (k : Level m)
  | leaveTry | critical | reset | leaveExit
  deriving DecidableEq

def PC.level : PC m → Level m
  | .rem | .leaveExit => 0
  | .setFlag k | .setTurn k | .checkFlag k _ | .checkTurn k => k
  | .leaveTry | .critical | .reset => Fin.last m

def PC.seen : PC m → Finset (Id m)
  | .checkFlag _ S => S
  | _ => ∅

def PC.region : PC m → Region
  | .rem => .remainder
  | .critical => .critical
  | .reset | .leaveExit => .exit
  | _ => .trying

/-- Expected content of the actor's single-writer register. Before its
set-flag write at the next level it still displays the preceding level. -/
def PC.flag : PC m → Fin (m+2)
  | .rem | .leaveExit => 0
  | .setFlag k => k.castSucc
  | .setTurn k | .checkFlag k _ | .checkTurn k => k.succ
  | .leaveTry | .critical | .reset => Fin.last (m+1)

inductive Instruction where
  | rem | setFlag | setTurn | checkFlag | checkTurn | leaveTry | critical | reset | leaveExit
  deriving DecidableEq

/-- The open process keeps these three fields separately. An unsolicited
input, too, changes only the instruction pointer. -/
structure Local (m : Nat) where
  instruction : Instruction
  level : Level m
  seen : Finset (Id m)
  deriving DecidableEq

def PC.instruction : PC m → Instruction
  | .rem => .rem
  | .setFlag _ => .setFlag
  | .setTurn _ => .setTurn
  | .checkFlag .. => .checkFlag
  | .checkTurn _ => .checkTurn
  | .leaveTry => .leaveTry
  | .critical => .critical
  | .reset => .reset
  | .leaveExit => .leaveExit

def PC.encode (p : PC m) : Local m := ⟨p.instruction, p.level, p.seen⟩

def Local.pc (p : Local m) : PC m :=
  match p.instruction with
  | .rem => .rem
  | .setFlag => .setFlag p.level
  | .setTurn => .setTurn p.level
  | .checkFlag => .checkFlag p.level p.seen
  | .checkTurn => .checkTurn p.level
  | .leaveTry => .leaveTry
  | .critical => .critical
  | .reset => .reset
  | .leaveExit => .leaveExit

@[simp] theorem PC.decode_encode (p : PC m) : p.encode.pc = p := by cases p <;> rfl

def advance (k : Level m) : PC m :=
  if h : k.val + 1 < m+1 then .setFlag ⟨k.val+1,h⟩ else .leaveTry

@[simp] theorem advance_region (k : Level m) : (advance k).region = .trying := by
  unfold advance; split <;> rfl

@[simp] theorem advance_flag (k : Level m) : (advance k).flag = k.succ := by
  unfold advance; split
  · rfl
  · apply Fin.ext; change m + 1 = k.val + 1
    have := k.isLt
    omega

inductive Register (m : Nat)
  | flag (i : Id m)
  | turn (k : Level m)
  deriving DecidableEq

abbrev Register.Value : Register m → Type
  | .flag _ => Fin (m+2)
  | .turn _ => Id m

inductive Access (i : Id m) : Register m → Type
  | setFlag : Access i (.flag i)
  | setTurn (k : Level m) : Access i (.turn k)
  | checkFlag (j : Id m) : Access i (.flag j)
  | checkTurn (k : Level m) : Access i (.turn k)
  | reset : Access i (.flag i)

def Access.ready {i : Id m} {x} : Access i x → PC m → Prop
  | .setFlag, p => ∃ k, p = .setFlag k
  | .setTurn k, p => p = .setTurn k
  | .checkFlag j, p => ∃ k S, p = .checkFlag k S ∧ j ≠ i ∧ j ∉ S
  | .checkTurn k, p => p = .checkTurn k
  | .reset, p => p = .reset

def Access.result {i : Id m} {x} (a : Access i x) (p : PC m) :
    x.Value → PC m × x.Value :=
  match a with
  | .setFlag => fun _ => (.setTurn p.level, p.level.succ)
  | .setTurn k => fun _ => (.checkFlag k {i}, i)
  | .checkFlag j => fun f =>
    (if f.val ≤ p.level.val then
       if insert j p.seen = Finset.univ then advance p.level
       else .checkFlag p.level (insert j p.seen)
     else .checkTurn p.level, f)
  | .checkTurn k => fun o => (if o = i then .checkFlag k {i} else advance k, o)
  | .reset => fun _ => (.leaveExit, 0)

/-- On a scan or turn read, the resulting location completely specifies the
updated local fields. Set-flag and reset preserve the saved set, including
on inputs outside the cyclic protocol. -/
def Access.perform {i : Id m} {x} (a : Access i x) (p : Local m) (v : x.Value) :
    Local m × x.Value :=
  let (q,w) := a.result p.pc v
  let next := match a with
    | .setFlag | .reset => {q.encode with seen := p.seen}
    | _ => q.encode
  (next,w)

theorem Access.perform_encode {i : Id m} {x} (a : Access i x) (p : PC m)
    (ready : a.ready p) (v : x.Value) :
    a.perform p.encode v = ((a.result p v).1.encode, (a.result p v).2) := by
  cases a with
  | setFlag => obtain ⟨k,rfl⟩ := ready; rfl
  | reset => change p = .reset at ready; subst p; rfl
  | setTurn | checkFlag | checkTurn => simp [Access.perform]

def signature (m : Nat) : Signature (m+2) where
  Var := Register m
  Value := Register.Value
  Proc _ := Local m
  User _ := Region
  Port _ d := match d with | .input => Request | .output => Reply
  Local _ := Empty
  Access := Access
  Private _ := Unit

def portRule {d : Direction} : (ports (signature m)).Port i d → Local m → Local m → Prop :=
  match d with
  | .input => fun b p q => q = {p with instruction := match b with
    | .tryEntry => .setFlag
    | .release => .reset}
  | .output => fun b p q => match b with
    | .grant => p.instruction = .leaveTry ∧ q = {p with instruction := .critical}
    | .done => p.instruction = .leaveExit ∧ q = {p with instruction := .rem}

def machine (m : Nat) : Machine (signature m) where
  procStart _ p := p = (PC.rem : PC m).encode
  varStart x := match x with | .turn _ => fun _ => True | .flag _ => fun f => f = (0 : Fin (m+2))
  userStart _ u := u = .remainder
  procInit _ := ⟨_, rfl⟩
  varInit x := by cases x with
    | turn => exact ⟨(0 : Id m), trivial⟩
    | flag => exact ⟨_, rfl⟩
  userInit _ := ⟨_, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready a p := Access.ready a p.pc
  outcome a p v q w := (q,w) = Access.perform a p v
  accessTotal _ _ _ _ := ⟨_,_,rfl⟩
  userPort := fun {i d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩

end DistributedAlgorithms.MutualExclusion.PetersonNP

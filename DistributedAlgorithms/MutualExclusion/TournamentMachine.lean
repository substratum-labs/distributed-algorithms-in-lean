import DistributedAlgorithms.MutualExclusion.Model
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-! Lynch §10.5.3. Identities are leaf numbers. Index `k : Level h` denotes
printed level `k.val + 1`. A node address carries the length of its prefix. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open SharedMemory.LocalReplay (Signature Direction)

abbrev Leaf (h : Nat) := Fin (2^h)
abbrev Level (h : Nat) := Fin h
variable {h : Nat}

structure Node (h : Nat) where
  level : Level h
  bits : Fin (2^(h-(level.val+1)))
  deriving DecidableEq

def childPrefix (i : Leaf h) (k : Level h) := i.val / 2^k.val

def comp (i : Leaf h) (k : Level h) : Node h :=
  ⟨k, ⟨childPrefix i k / 2, by
    rw [childPrefix, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel (by have := k.isLt; omega)]
    exact i.isLt⟩⟩

def role (i : Leaf h) (k : Level h) : Fin 2 := ⟨childPrefix i k % 2, by omega⟩

def opponents (i : Leaf h) (k : Level h) : Finset (Leaf h) :=
  Finset.univ.filter fun j => comp j k = comp i k ∧ role j k ≠ role i k

@[simp] theorem mem_opponents {i j : Leaf h} {k} :
    j ∈ opponents i k ↔ comp j k = comp i k ∧ role j k ≠ role i k := by simp [opponents]

theorem same_child {i j : Leaf h} {k} (node : comp i k = comp j k)
    (side : role i k = role j k) : childPrefix i k = childPrefix j k := by
  have prefixEq := congrArg (fun x : Node h => x.bits.val) node
  change childPrefix i k / 2 = childPrefix j k / 2 at prefixEq
  have bitEq := congrArg Fin.val side
  change childPrefix i k % 2 = childPrefix j k % 2 at bitEq
  omega

/-- The first leaf in the other child witnesses a nonempty flag pass. -/
theorem opponents_nonempty (i : Leaf h) (k : Level h) : (opponents i k).Nonempty := by
  let x := (comp i k).bits.val
  let b := (role i k).val
  let other := 2*x + (1-b)
  have bit : b < 2 := (role i k).isLt
  have xbound : x < 2^(h-(k.val+1)) := (comp i k).bits.isLt
  have childBound : other < 2^(h-(k.val+1))*2 := by dsimp [other]; omega
  have width : 0 < 2^k.val := Nat.pow_pos (by decide)
  let j : Leaf h := ⟨other * 2^k.val, by
    have bound := Nat.mul_lt_mul_of_pos_right childBound width
    rwa [Nat.mul_assoc,Nat.mul_comm 2 (2^k.val),← Nat.pow_succ,← Nat.pow_add,
      Nat.sub_add_cancel (by have := k.isLt; omega)] at bound⟩
  have child : childPrefix j k = other := Nat.mul_div_cancel _ width
  refine ⟨j,mem_opponents.mpr ⟨?_,?_⟩⟩
  · unfold comp
    congr 2
    change childPrefix j k / 2 = x
    rw [child]
    dsimp [other]; omega
  · intro eq
    have bits := congrArg Fin.val eq
    change childPrefix j k % 2 = b at bits
    rw [child] at bits
    dsimp [other] at bits
    omega

inductive Phase (h : Nat) where
  | setFlag | setTurn
  | scan (unread low : Finset (Leaf h))
  | testTurn
  deriving DecidableEq

inductive PC (h : Nat) where
  | rem | round (k : Level h) (phase : Phase h)
  | grant | critical | reset | done
  deriving DecidableEq

def PC.region : PC h → Region
  | .rem => .remainder
  | .critical => .critical
  | .reset | .done => .exit
  | _ => .trying

def PC.flag : PC h → Fin (h+1)
  | .rem | .done => 0
  | .round k .setFlag => k.castSucc
  | .round k _ => k.succ
  | .grant | .critical | .reset => Fin.last h

/-- Enter the next round, or proceed directly to grant if all rounds are over. -/
def next (h l : Nat) : PC h :=
  if hk : l < h then .round ⟨l,hk⟩ .setFlag else .grant

@[simp] theorem next_region (l) : (next h l).region = .trying := by unfold next; split <;> rfl

theorem next_flag {l} (bound : l ≤ h) : (next h l).flag.val = l := by
  unfold next; split
  · rfl
  · change h = l; omega

inductive Register (h : Nat) where
  | flag (i : Leaf h)
  | turn (node : Node h)
  deriving DecidableEq

abbrev Register.Value : Register h → Type
  | .flag _ => Fin (h+1)
  | .turn _ => Fin 2

/-- The address in each primitive label enforces register ownership, including
for open processes. Readiness further restricts flag scans to unread opponents. -/
inductive Access (i : Leaf h) : Register h → Type where
  | setFlag (k : Level h) : Access i (.flag i)
  | setTurn (k : Level h) : Access i (.turn (comp i k))
  | readFlag (k : Level h) (j : Leaf h) (peer : j ≠ i) : Access i (.flag j)
  | readTurn (k : Level h) : Access i (.turn (comp i k))
  | reset : Access i (.flag i)

def Access.ready {i : Leaf h} {x} : Access i x → PC h → Prop
  | .setFlag k, p => p = .round k .setFlag
  | .setTurn k, p => p = .round k .setTurn
  | .readFlag k j _, p => ∃ R L, p = .round k (.scan R L) ∧ j ∈ R ∧ j ∈ opponents i k
  | .readTurn k, p => p = .round k .testTurn
  | .reset, p => p = .reset

/-- Finish the flag pass even if a previous flag was high. Only after its
last read can the pass advance or transfer control to the turn test. -/
def afterRead (i : Leaf h) (k : Level h) (unread low : Finset (Leaf h)) : PC h :=
  if unread = ∅ then
    if opponents i k ⊆ low then next h (k.val+1) else .round k .testTurn
  else .round k (.scan unread low)

def sample (j : Leaf h) (k : Level h) (v : Fin (h+1)) (low : Finset (Leaf h)) :=
  if v.val ≤ k.val then insert j low else low

def Access.result {i : Leaf h} {x} : Access i x → PC h → x.Value → PC h × x.Value
  | .setFlag k, _, _ => (.round k .setTurn, k.succ)
  | .setTurn k, _, _ => (.round k (.scan (opponents i k) ∅), role i k)
  | .readFlag k j _, .round _ (.scan R L), v => (afterRead i k (R.erase j) (sample j k v L), v)
  | .readFlag .., p, v => (p,v)
  | .readTurn k, _, v =>
    (if v = role i k then .round k (.scan (opponents i k) ∅) else next h (k.val+1), v)
  | .reset, _, _ => (.done,0)

def signature (h : Nat) : Signature (2^h) where
  Var := Register h
  Value := Register.Value
  Proc _ := PC h
  User _ := Region
  Port _ d := match d with | .input => Request | .output => Reply
  Local _ := Empty
  Access := Access
  Private _ := Unit

def portRule {d : Direction} : (ports (signature h)).Port i d → PC h → PC h → Prop :=
  match d with
  | .input => fun b _ q => q = match b with | .tryEntry => next h 0 | .release => .reset
  | .output => fun b p q => match b with
    | .grant => p = .grant ∧ q = .critical
    | .done => p = .done ∧ q = .rem

def machine (h : Nat) : Machine (signature h) where
  procStart _ p := p = .rem
  varStart x := match x with | .turn _ => fun _ => True | .flag _ => fun f => f = (0 : Fin (h+1))
  userStart _ u := u = .remainder
  procInit _ := ⟨_, rfl⟩
  varInit x := by cases x with
    | turn => exact ⟨(0 : Fin 2), trivial⟩
    | flag => exact ⟨_, rfl⟩
  userInit _ := ⟨_, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready := Access.ready
  outcome a p v q w := (q,w) = a.result p v
  accessTotal _ _ _ _ := ⟨_,_,rfl⟩
  userPort := fun {i d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩

variable {U : Collection (signature h)}

abbrev localPC (s : Config U) (i : Leaf h) : PC h := s.1.proc i
abbrev flags (s : Config U) (i : Leaf h) : Fin (h+1) := s.1.heap (.flag i)
abbrev turns (s : Config U) (x : Node h) : Fin 2 := s.1.heap (.turn x)

/-- Exact precondition, value, local outcome and frames of every closed
register action. This equivalence also constructs steps for concrete traces. -/
theorem access_step_iff {s t : Config U} {i x} (a : Access i x) :
    (closed (machine h) U).step s ⟨i,.access x a⟩ t ↔
    (a.ready (localPC s i) ∧ (localPC t i,t.1.heap x) = a.result (localPC s i) (s.1.heap x) ∧
      ∀ y, y ≠ x → t.1.heap y = s.1.heap y) ∧
    (∀ j, j ≠ i → localPC t j = localPC s j) ∧
    t.2 i = s.2 i ∧ ∀ j, j ≠ i → t.2 j = s.2 j := by
  exact ⟨fun st => ⟨st.1.1,st.1.2,st.2⟩, fun st => ⟨⟨st.1,st.2.1⟩,st.2.2⟩⟩

def Access.writes {i : Leaf h} {x} : Access i x → Bool
  | .setFlag _ | .setTurn _ | .reset => true
  | .readFlag .. | .readTurn _ => false

/-- The register alphabet grants both turn operations exactly to leaves
under the addressed prefix. Readiness selects the current instruction. -/
theorem turn_access_iff (i : Leaf h) (x : Node h) (write : Bool) :
    (∃ a : Access i (.turn x), a.writes = write) ↔ comp i x.level = x := by
  constructor
  · rintro ⟨a,_⟩; cases a <;> rfl
  · intro addr
    generalize hk : x.level = k at addr
    subst x
    cases write
    · exact ⟨.readTurn k,rfl⟩
    · exact ⟨.setTurn k,rfl⟩

theorem flag_write_iff (i j : Leaf h) :
    (∃ a : Access i (.flag j), a.writes = true) ↔ i = j := by
  constructor
  · rintro ⟨a,hw⟩; cases a <;> first | rfl | contradiction
  · rintro rfl; exact ⟨.reset,rfl⟩

theorem flag_read_iff (i j : Leaf h) :
    (∃ a : Access i (.flag j), a.writes = false) ↔ j ≠ i := by
  constructor
  · rintro ⟨a,hw⟩; cases a <;> first | assumption | contradiction
  · intro peer
    have pos : 0 < h := by
      cases h with
      | zero =>
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact (peer (Fin.ext (by omega))).elim
      | succ => omega
    exact ⟨.readFlag ⟨0,pos⟩ j peer,rfl⟩

theorem read_preserves_heap {s t : Config U} {i x} (a : Access i x) (read : a.writes = false)
    (step : (closed (machine h) U).step s ⟨i,.access x a⟩ t) : t.1.heap = s.1.heap := by
  obtain ⟨⟨_,out,frame⟩,_⟩ := (access_step_iff a).mp step
  funext y
  by_cases eq : y = x
  · subst y
    have val := congrArg Prod.snd out
    cases a with
    | readFlag k j peer =>
      cases hp : localPC s i with
      | round l ph => cases ph <;> simpa [hp,Access.result] using val
      | _ => simpa [hp,Access.result] using val
    | readTurn => exact val
    | _ => contradiction
  · exact frame y eq

end DistributedAlgorithms.MutualExclusion.Tournament

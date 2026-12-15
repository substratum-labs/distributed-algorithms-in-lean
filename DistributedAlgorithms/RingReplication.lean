import DistributedAlgorithms.ComparisonRingLowerBound

namespace DistributedAlgorithms.RingReplication

open DistributedAlgorithms.Ring
open DistributedAlgorithms.ComparisonRingLowerBound

/-! ### Elementary Base-9 Arithmetic and Prefix-Sum Block Decomposition -/

theorem nine_pow_pos (m : Nat) : 0 < 9 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

theorem nine_pow_le_nine_pow {a b : Nat} (h : a ≤ b) : 9 ^ a ≤ 9 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl 1
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih hab
      rw [Nat.pow_succ]
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

theorem nine_pow_add (a b : Nat) : 9 ^ (a + b) = 9 ^ a * 9 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, Nat.mul_assoc]

theorem nine_pow_odd (m : Nat) : 9 ^ m = 2 * (9 ^ m / 2) + 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 9 ^ (m + 1) = 2 * (9 * (9 ^ m / 2) + 4) + 1 := by
      rw [Nat.pow_succ, ih]
      omega
    omega

/-- Half of `9 ^ h - 1`, i.e., `(9 ^ h - 1) / 2`. -/
def halfPred (h : Nat) : Nat :=
  9 ^ h / 2

theorem halfPred_zero : halfPred 0 = 0 := rfl

theorem two_mul_halfPred_add_one (h : Nat) : 2 * halfPred h + 1 = 9 ^ h :=
  (nine_pow_odd h).symm

theorem halfPred_succ (h : Nat) : halfPred (h + 1) = 4 * 9 ^ h + halfPred h := by
  have h1 := two_mul_halfPred_add_one h
  have h2 := two_mul_halfPred_add_one (h + 1)
  rw [Nat.pow_succ] at h2
  omega

theorem div_mod_nine_add_mul (a u : Nat) :
    (a * 9 + u) / 9 = a + u / 9 ∧ (a * 9 + u) % 9 = u % 9 := by
  have h1 : 9 * ((a * 9 + u) / 9) + (a * 9 + u) % 9 = a * 9 + u := Nat.div_add_mod _ 9
  have h2 : 9 * (u / 9) + u % 9 = u := Nat.div_add_mod u 9
  have hr1 : (a * 9 + u) % 9 < 9 := Nat.mod_lt _ (by decide)
  have hr2 : u % 9 < 9 := Nat.mod_lt _ (by decide)
  have heq : 9 * ((a * 9 + u) / 9) + (a * 9 + u) % 9 = 9 * (a + u / 9) + u % 9 := by
    calc
      9 * ((a * 9 + u) / 9) + (a * 9 + u) % 9 = a * 9 + u := h1
      _ = 9 * a + (9 * (u / 9) + u % 9) := by rw [Nat.mul_comm a 9, h2]
      _ = 9 * (a + u / 9) + u % 9 := by rw [Nat.mul_add, Nat.add_assoc]
  exact euclid_unique hr1 hr2 heq

theorem mul_add_lt_iff_of_ne {M a₁ r₁ a₂ r₂ : Nat}
    (hr₁ : r₁ < M) (hr₂ : r₂ < M) (hne : a₁ ≠ a₂) :
    a₁ * M + r₁ < a₂ * M + r₂ ↔ a₁ < a₂ := by
  constructor
  · intro hlt
    by_cases h : a₁ < a₂
    · exact h
    · have hge : a₂ + 1 ≤ a₁ := by omega
      have hm : (a₂ + 1) * M ≤ a₁ * M := Nat.mul_le_mul_right M hge
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  · intro hlt
    have hle : a₁ + 1 ≤ a₂ := hlt
    have hm : (a₁ + 1) * M ≤ a₂ * M := Nat.mul_le_mul_right M hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

theorem sumNat_mul_right (m k : Nat) (f : Nat → Nat) :
    sumNat (m * k) f = sumNat m (fun v => sumNat k (fun r => f (v * k + r))) := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [Nat.succ_mul, sumNat_add, ih]
    rfl

theorem sumNat_add_fn (m : Nat) (f g : Nat → Nat) :
    sumNat m (fun i => f i + g i) = sumNat m f + sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih]
    omega

theorem sumNat_mul_const (m c : Nat) (f : Nat → Nat) :
    sumNat m (fun i => f i * c) = sumNat m f * c := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    rw [ih, Nat.add_mul]

/-- Unique block index `w < M` such that `sumNat w f ≤ pos < sumNat (w + 1) f`. -/
def findBlock (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, pos => if pos < sumNat k f then findBlock f k pos else k

theorem findBlock_spec (f : Nat → Nat) (M pos : Nat) (hpos : pos < sumNat M f) :
    findBlock f M pos < M ∧
    sumNat (findBlock f M pos) f ≤ pos ∧
    pos < sumNat (findBlock f M pos + 1) f := by
  induction M with
  | zero => simp [sumNat] at hpos
  | succ k ih =>
    unfold findBlock
    by_cases hlt : pos < sumNat k f
    · rw [ite_eq_left hlt]
      obtain ⟨h1, h2, h3⟩ := ih hlt
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    · rw [ite_eq_right hlt]
      exact ⟨Nat.lt_succ_self k, by omega, hpos⟩

theorem sumNat_block_unique (f : Nat → Nat) {w₁ off₁ w₂ off₂ : Nat}
    (ho₁ : off₁ < f w₁) (ho₂ : off₂ < f w₂)
    (heq : sumNat w₁ f + off₁ = sumNat w₂ f + off₂) :
    w₁ = w₂ ∧ off₁ = off₂ := by
  have hnotlt : ∀ a oa b ob, oa < f a → a < b →
      sumNat a f + oa = sumNat b f + ob → False := by
    intro a oa b ob hoa hab h
    have hle : sumNat (a + 1) f ≤ sumNat b f := sumNat_mono_bound hab f
    simp only [sumNat] at hle
    omega
  have hw : w₁ = w₂ := by
    by_cases h1 : w₁ < w₂
    · exact False.elim (hnotlt w₁ off₁ w₂ off₂ ho₁ h1 heq)
    · by_cases h2 : w₂ < w₁
      · exact False.elim (hnotlt w₂ off₂ w₁ off₁ ho₂ h2 heq.symm)
      · omega
  subst hw
  exact ⟨rfl, by omega⟩

theorem findBlock_of_sumNat_add (f : Nat → Nat) {M w off : Nat}
    (hw : w < M) (hoff : off < f w) :
    findBlock f M (sumNat w f + off) = w := by
  have hpos : sumNat w f + off < sumNat M f := by
    have hle : sumNat (w + 1) f ≤ sumNat M f := sumNat_mono_bound hw f
    simp only [sumNat] at hle
    omega
  obtain ⟨_, hlo, hhi⟩ := findBlock_spec f M (sumNat w f + off) hpos
  simp only [sumNat] at hhi
  let w' := findBlock f M (sumNat w f + off)
  have hoff' : (sumNat w f + off) - sumNat w' f < f w' := by
    change (sumNat w f + off) - sumNat (findBlock f M (sumNat w f + off)) f <
      f (findBlock f M (sumNat w f + off))
    omega
  have heq' : sumNat w' f + ((sumNat w f + off) - sumNat w' f) = sumNat w f + off := by
    change sumNat (findBlock f M (sumNat w f + off)) f +
      ((sumNat w f + off) - sumNat (findBlock f M (sumNat w f + off)) f) =
      sumNat w f + off
    omega
  exact (sumNat_block_unique f hoff' hoff heq').1

/-! ### Ring Indexing Helpers -/

theorem retreat_advance_self {n : Nat} [NeZero n] (z : Fin n) (a : Nat) :
    retreat (advance z a) a = z := by
  rw [retreat_advance_comm]
  exact windowPos_self z a

theorem advance_injective {n : Nat} [NeZero n] (k : Nat) :
    Function.Injective (fun z : Fin n => advance z k) := by
  intro y z h
  have h' := congrArg (fun w => retreat w k) h
  rw [retreat_advance_self, retreat_advance_self] at h'
  exact h'

theorem windowPos_advance_add {n : Nat} [NeZero n] (z : Fin n) (δ a u : Nat) :
    windowPos (advance z (δ + a)) a u = advance z (δ + u) := by
  unfold windowPos
  rw [← advance_add, retreat_advance_self, advance_add]

/-! ### Size Parameters for Arbitrary Ring Size `n` -/

def paramN (d : Nat) : Nat := 9 ^ d
def paramM (d : Nat) : Nat := halfPred d
def paramQ (n d : Nat) : Nat := n / paramN d
def paramR (n d : Nat) : Nat := n % paramN d
def paramS (n d : Nat) : Nat := paramR n d % paramM d
def paramA (n d : Nat) : Nat := paramQ n d + paramR n d / paramM d - paramS n d
def paramB (n d : Nat) : Nat := paramQ n d + paramS n d
def paramMin (n d : Nat) : Nat := if paramA n d ≤ paramB n d then paramA n d else paramB n d
def paramStride (n d : Nat) : Nat := paramA n d + paramB n d

theorem paramN_eq (d : Nat) : paramN d = 2 * paramM d + 1 :=
  nine_pow_odd d

theorem paramM_pos {d : Nat} (hd : 2 ≤ d) : 0 < paramM d := by
  have h81 : 81 ≤ 9 ^ d := nine_pow_le_nine_pow hd
  have hodd := paramN_eq d
  unfold paramN at hodd
  omega

theorem paramN_le_paramQ {n d : Nat} (hn : 9 ^ (2 * d) ≤ n) : paramN d ≤ paramQ n d := by
  have hsq : paramN d * paramN d ≤ n := by
    unfold paramN
    rw [← nine_pow_add, show d + d = 2 * d by omega]
    exact hn
  by_cases hle : paramN d ≤ paramQ n d
  · exact hle
  · exfalso
    have hlt : paramQ n d + 1 ≤ paramN d := by omega
    have hmul : paramN d * (paramQ n d + 1) ≤ paramN d * paramN d :=
      Nat.mul_le_mul_left (paramN d) hlt
    have hdiv : paramN d * paramQ n d + paramR n d = n := Nat.div_add_mod n (paramN d)
    have hmod : paramR n d < paramN d := Nat.mod_lt n (nine_pow_pos d)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem paramS_lt_paramM {n d : Nat} (hd : 2 ≤ d) : paramS n d < paramM d :=
  Nat.mod_lt _ (paramM_pos hd)

theorem paramMin_le_paramA (n d : Nat) : paramMin n d ≤ paramA n d := by
  unfold paramMin; split <;> omega

theorem paramMin_le_paramB (n d : Nat) : paramMin n d ≤ paramB n d := by
  unfold paramMin; split <;> omega

theorem le_paramMin {n d x : Nat} (ha : x ≤ paramA n d) (hb : x ≤ paramB n d) :
    x ≤ paramMin n d := by
  unfold paramMin; split <;> omega

theorem paramQ_sub_paramM_le_paramMin {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) :
    paramQ n d - paramM d ≤ paramMin n d := by
  have hq : paramN d ≤ paramQ n d := paramN_le_paramQ hn
  have hodd : paramN d = 2 * paramM d + 1 := paramN_eq d
  have hs : paramS n d < paramM d := paramS_lt_paramM hd
  apply le_paramMin
  · change paramQ n d - paramM d ≤ paramQ n d + paramR n d / paramM d - paramS n d
    exact Nat.le_trans (Nat.sub_le_sub_right (Nat.le_add_right _ _) _)
      (Nat.sub_le_sub_left (Nat.le_of_lt hs) _)
  · unfold paramB; omega

theorem paramMin_pos {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) :
    0 < paramMin n d := by
  have hq : paramN d ≤ paramQ n d := paramN_le_paramQ hn
  have hodd : paramN d = 2 * paramM d + 1 := paramN_eq d
  have hmin : paramQ n d - paramM d ≤ paramMin n d := paramQ_sub_paramM_le_paramMin hd hn
  omega

theorem paramA_mul_add_paramB_mul {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) :
    paramA n d * paramM d + paramB n d * (paramM d + 1) = n := by
  have hq : paramN d ≤ paramQ n d := paramN_le_paramQ hn
  have hodd : paramN d = 2 * paramM d + 1 := paramN_eq d
  have hs : paramS n d < paramM d := paramS_lt_paramM hd
  have hdivN : paramN d * paramQ n d + paramR n d = n := Nat.div_add_mod n (paramN d)
  have hdivM : paramM d * (paramR n d / paramM d) + paramS n d = paramR n d :=
    Nat.div_add_mod (paramR n d) (paramM d)
  have hAs : paramA n d + paramS n d = paramQ n d + paramR n d / paramM d := by
    exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hs)
      (Nat.le_trans (by omega : paramM d ≤ paramQ n d) (Nat.le_add_right _ _)))
  have hkey : (paramA n d * paramM d + paramB n d * (paramM d + 1)) + paramS n d * paramM d =
      n + paramS n d * paramM d := by
    calc
      (paramA n d * paramM d + paramB n d * (paramM d + 1)) + paramS n d * paramM d
        = (paramA n d + paramS n d) * paramM d + paramB n d * (paramM d + 1) := by
          rw [Nat.add_mul]; omega
      _ = (paramQ n d + paramR n d / paramM d) * paramM d +
            (paramQ n d + paramS n d) * (paramM d + 1) := by
          rw [hAs]; rfl
      _ = (paramQ n d * paramM d + paramR n d / paramM d * paramM d) +
            (paramQ n d * paramM d + paramQ n d + (paramS n d * paramM d + paramS n d)) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
      _ = (2 * paramM d + 1) * paramQ n d +
            (paramM d * (paramR n d / paramM d) + paramS n d) + paramS n d * paramM d := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (paramM d) (paramQ n d),
              Nat.mul_comm (paramM d) (paramR n d / paramM d)]
          omega
      _ = paramN d * paramQ n d + paramR n d + paramS n d * paramM d := by
          rw [← hodd, hdivM]
      _ = n + paramS n d * paramM d := by
          rw [hdivN]
  omega

theorem le_two_mul_paramN_mul_paramMin {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) :
    n ≤ 2 * paramN d * paramMin n d := by
  have hq : paramN d ≤ paramQ n d := paramN_le_paramQ hn
  have hodd : paramN d = 2 * paramM d + 1 := paramN_eq d
  have hmin : paramQ n d - paramM d ≤ paramMin n d := paramQ_sub_paramM_le_paramMin hd hn
  have h1 : paramQ n d + 1 ≤ 2 * paramMin n d := by omega
  have h2 : paramN d * (paramQ n d + 1) ≤ paramN d * (2 * paramMin n d) :=
    Nat.mul_le_mul_left (paramN d) h1
  have hdiv : paramN d * paramQ n d + paramR n d = n := Nat.div_add_mod n (paramN d)
  have hmod : paramR n d < paramN d := Nat.mod_lt n (nine_pow_pos d)
  rw [Nat.mul_add, Nat.mul_one] at h2
  have hcomm : paramN d * (2 * paramMin n d) = 2 * paramN d * paramMin n d := by
    rw [← Nat.mul_assoc, Nat.mul_comm (paramN d) 2]
  omega

/-! ### 9-Ary Block Types, Child Ranks, and Exhaustive Adjacent-Pair Table -/

inductive BlockType where
  | A : BlockType
  | B : BlockType
  deriving DecidableEq, Repr

def BlockType.flip : BlockType → BlockType
  | .A => .B
  | .B => .A

/-- Child type disagrees with its parent precisely at zero-based indices 1, 2, 5, 6. -/
def childFlip (k : Nat) : Bool :=
  k == 1 || k == 2 || k == 5 || k == 6

def childType (parent : BlockType) (k : Nat) : BlockType :=
  if childFlip k then parent.flip else parent

/-- Positional relative label ranks `(0, 1, 2, 3, 8, 7, 6, 5, 4)` of the 9 children. -/
def childRank : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 8
  | 5 => 7
  | 6 => 6
  | 7 => 5
  | 8 => 4
  | k => k

theorem childRank_lt_aux : ∀ k < 9, childRank k < 9 := by decide

theorem childRank_lt {k : Nat} (hk : k < 9) : childRank k < 9 :=
  childRank_lt_aux k hk

theorem childRank_inj_aux : ∀ a < 9, ∀ b < 9, childRank a = childRank b → a = b := by decide

theorem childRank_inj {a b : Nat} (ha : a < 9) (hb : b < 9)
    (h : childRank a = childRank b) : a = b :=
  childRank_inj_aux a ha b hb h

theorem sumNat_childType_eq (parentTy target : BlockType) :
    sumNat 9 (fun k => if childType parentTy k = target then 1 else 0) =
      4 + if parentTy = target then 1 else 0 := by
  cases parentTy <;> cases target <;> decide

def pairOffset (sameL sameR : Bool) : Nat :=
  match sameL, sameR with
  | true, false  => 0
  | false, false => 1
  | false, true  => 2
  | true, true   => 3

/-- Unique internal adjacent pair `(k, k + 1)` inside a `parentTy` block realizing
the ordered pair `(leftTy, rightTy)` with relative rank order `leftLt`. -/
def matchChildIdx (parentTy leftTy rightTy : BlockType) (leftLt : Bool) : Nat :=
  (if leftLt then 0 else 4) +
    pairOffset (decide (leftTy = parentTy)) (decide (rightTy = parentTy))

theorem matchChildIdx_spec (parentTy leftTy rightTy : BlockType) (leftLt : Bool) :
    matchChildIdx parentTy leftTy rightTy leftLt < 8 ∧
    childType parentTy (matchChildIdx parentTy leftTy rightTy leftLt) = leftTy ∧
    childType parentTy (matchChildIdx parentTy leftTy rightTy leftLt + 1) = rightTy ∧
    decide (childRank (matchChildIdx parentTy leftTy rightTy leftLt) <
      childRank (matchChildIdx parentTy leftTy rightTy leftLt + 1)) = leftLt := by
  cases parentTy <;> cases leftTy <;> cases rightTy <;> cases leftLt <;> decide

/-! ### Hierarchical Block Types, Path Ranks, and Subtree Sizes -/

/-- Type of block `w` at level `i` (root at level `0` has type `B`). -/
def blockType : Nat → Nat → BlockType
  | 0, _ => .B
  | i + 1, w => childType (blockType i (w / 9)) (w % 9)

/-- Type of descendant `u` at depth `h` below a node of type `ty`. -/
def relBlockType (ty : BlockType) : Nat → Nat → BlockType
  | 0, _ => ty
  | h + 1, u => childType (relBlockType ty h (u / 9)) (u % 9)

/-- Base-9 path rank of block `w` at level `i`. -/
def pathRank : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, w => pathRank i (w / 9) * 9 + childRank (w % 9)

/-- Relative base-9 path rank of descendant `u` at depth `h`. -/
def relPathRank : Nat → Nat → Nat
  | 0, _ => 0
  | h + 1, u => relPathRank h (u / 9) * 9 + childRank (u % 9)

theorem blockType_eq_relBlockType (d : Nat) : ∀ u, blockType d u = relBlockType .B d u := by
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro u
    simp only [blockType, relBlockType, ih]

theorem blockType_descendant (i h w : Nat) :
    ∀ u < 9 ^ h, blockType (i + h) (w * 9 ^ h + u) = relBlockType (blockType i w) h u := by
  induction h with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp [relBlockType]
  | succ h ih =>
    intro u hu
    rw [Nat.add_succ]
    simp only [blockType, relBlockType]
    have hmul : w * 9 ^ (h + 1) + u = (w * 9 ^ h) * 9 + u := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have ⟨hdiv, hmod⟩ := div_mod_nine_add_mul (w * 9 ^ h) u
    rw [hmul, hdiv, hmod]
    have hu' : u / 9 < 9 ^ h := by
      rw [Nat.pow_succ] at hu
      have := Nat.div_add_mod u 9
      omega
    rw [ih (u / 9) hu']

theorem blockType_descendant_of_le {i d : Nat} (hi : i ≤ d) (w u : Nat)
    (hu : u < 9 ^ (d - i)) :
    blockType d (w * 9 ^ (d - i) + u) = relBlockType (blockType i w) (d - i) u := by
  obtain ⟨h, rfl⟩ : ∃ h, d = i + h := ⟨d - i, by omega⟩
  rw [Nat.add_sub_cancel_left] at hu ⊢
  exact blockType_descendant i h w u hu

theorem pathRank_lt (i : Nat) : ∀ w, pathRank i w < 9 ^ i := by
  induction i with
  | zero => intro _; simp [pathRank]
  | succ i ih =>
    intro w
    simp only [pathRank, Nat.pow_succ]
    have h1 := ih (w / 9)
    have h2 : childRank (w % 9) < 9 := childRank_lt (Nat.mod_lt w (by decide))
    omega

theorem relPathRank_lt (h : Nat) : ∀ u, relPathRank h u < 9 ^ h := by
  induction h with
  | zero => intro _; simp [relPathRank]
  | succ h ih =>
    intro u
    simp only [relPathRank, Nat.pow_succ]
    have h1 := ih (u / 9)
    have h2 : childRank (u % 9) < 9 := childRank_lt (Nat.mod_lt u (by decide))
    omega

theorem pathRank_inj (i : Nat) :
    ∀ w₁ < 9 ^ i, ∀ w₂ < 9 ^ i, pathRank i w₁ = pathRank i w₂ → w₁ = w₂ := by
  induction i with
  | zero =>
    intro w₁ hw₁ w₂ hw₂ _
    simp at hw₁ hw₂
    omega
  | succ i ih =>
    intro w₁ hw₁ w₂ hw₂ h
    simp only [pathRank] at h
    have hr₁ : childRank (w₁ % 9) < 9 := childRank_lt (Nat.mod_lt w₁ (by decide))
    have hr₂ : childRank (w₂ % 9) < 9 := childRank_lt (Nat.mod_lt w₂ (by decide))
    have h' : 9 * pathRank i (w₁ / 9) + childRank (w₁ % 9) =
        9 * pathRank i (w₂ / 9) + childRank (w₂ % 9) := by
      rw [Nat.mul_comm 9, Nat.mul_comm 9]
      exact h
    obtain ⟨hq, hr⟩ := euclid_unique hr₁ hr₂ h'
    have hdiv₁ : w₁ / 9 < 9 ^ i := by
      rw [Nat.pow_succ] at hw₁
      have := Nat.div_add_mod w₁ 9
      omega
    have hdiv₂ : w₂ / 9 < 9 ^ i := by
      rw [Nat.pow_succ] at hw₂
      have := Nat.div_add_mod w₂ 9
      omega
    have hqeq : w₁ / 9 = w₂ / 9 := ih (w₁ / 9) hdiv₁ (w₂ / 9) hdiv₂ hq
    have hreq : w₁ % 9 = w₂ % 9 :=
      childRank_inj (Nat.mod_lt w₁ (by decide)) (Nat.mod_lt w₂ (by decide)) hr
    have hd₁ := Nat.div_add_mod w₁ 9
    have hd₂ := Nat.div_add_mod w₂ 9
    omega

theorem pathRank_descendant (i h w : Nat) :
    ∀ u < 9 ^ h, pathRank (i + h) (w * 9 ^ h + u) = pathRank i w * 9 ^ h + relPathRank h u := by
  induction h with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp [relPathRank]
  | succ h ih =>
    intro u hu
    rw [Nat.add_succ]
    simp only [pathRank, relPathRank]
    have hmul : w * 9 ^ (h + 1) + u = (w * 9 ^ h) * 9 + u := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have ⟨hdiv, hmod⟩ := div_mod_nine_add_mul (w * 9 ^ h) u
    rw [hmul, hdiv, hmod]
    have hu' : u / 9 < 9 ^ h := by
      rw [Nat.pow_succ] at hu
      have := Nat.div_add_mod u 9
      omega
    rw [ih (u / 9) hu', Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]

theorem pathRank_descendant_of_le {i d : Nat} (hi : i ≤ d) (w u : Nat)
    (hu : u < 9 ^ (d - i)) :
    pathRank d (w * 9 ^ (d - i) + u) = pathRank i w * 9 ^ (d - i) + relPathRank (d - i) u := by
  obtain ⟨h, rfl⟩ : ∃ h, d = i + h := ⟨d - i, by omega⟩
  rw [Nat.add_sub_cancel_left] at hu ⊢
  exact pathRank_descendant i h w u hu

theorem blockType_child (j p k : Nat) (hk : k < 9) :
    blockType (j + 1) (p * 9 + k) = childType (blockType j p) k := by
  simp only [blockType]
  have hd : (p * 9 + k) / 9 = p := by omega
  have hm : (p * 9 + k) % 9 = k := by omega
  rw [hd, hm]

theorem pathRank_child (j p k : Nat) (hk : k < 9) :
    pathRank (j + 1) (p * 9 + k) = pathRank j p * 9 + childRank k := by
  simp only [pathRank]
  have hd : (p * 9 + k) / 9 = p := by omega
  have hm : (p * 9 + k) % 9 = k := by omega
  rw [hd, hm]

def numType (ty target : BlockType) (h : Nat) : Nat :=
  sumNat (9 ^ h) (fun u => if relBlockType ty h u = target then 1 else 0)

theorem numType_eq (ty target : BlockType) (h : Nat) :
    numType ty target h = halfPred h + if ty = target then 1 else 0 := by
  induction h with
  | zero =>
    simp only [numType, halfPred_zero, Nat.pow_zero]
    change (0 + if ty = target then 1 else 0) = 0 + if ty = target then 1 else 0
    rfl
  | succ h ih =>
    unfold numType
    rw [Nat.pow_succ, sumNat_mul_right]
    have hcongr : sumNat (9 ^ h) (fun v => sumNat 9 (fun k =>
        if relBlockType ty (h + 1) (v * 9 + k) = target then 1 else 0)) =
      sumNat (9 ^ h) (fun v => 4 + if relBlockType ty h v = target then 1 else 0) := by
      apply sumNat_congr
      intro v _
      have hinner : sumNat 9 (fun k =>
          if relBlockType ty (h + 1) (v * 9 + k) = target then 1 else 0) =
        sumNat 9 (fun k => if childType (relBlockType ty h v) k = target then 1 else 0) := by
        apply sumNat_congr
        intro k hk
        simp only [relBlockType]
        have hd : (v * 9 + k) / 9 = v := by omega
        have hm : (v * 9 + k) % 9 = k := by omega
        simp only [hd, hm]
      rw [hinner, sumNat_childType_eq]
    rw [hcongr, sumNat_add_fn, sumNat_const]
    change 9 ^ h * 4 + numType ty target h = halfPred (h + 1) + if ty = target then 1 else 0
    rw [ih, halfPred_succ]
    omega

def termLen (n d : Nat) : BlockType → Nat
  | .A => paramA n d
  | .B => paramB n d

theorem termLen_lt_paramStride {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n)
    (ty : BlockType) : termLen n d ty < paramStride n d := by
  have hpos : 0 < paramMin n d := paramMin_pos hd hn
  have hA : paramMin n d ≤ paramA n d := paramMin_le_paramA n d
  have hB : paramMin n d ≤ paramB n d := paramMin_le_paramB n d
  cases ty <;> simp only [termLen, paramStride] <;> omega

theorem termLen_split (n d : Nat) (ty : BlockType) :
    termLen n d ty =
      (if ty = .A then 1 else 0) * paramA n d + (if ty = .B then 1 else 0) * paramB n d := by
  cases ty <;> simp [termLen]

/-- Number of leaves in any subtree of height `h` rooted at type `ty`. -/
def blockLen (n d h : Nat) (ty : BlockType) : Nat :=
  sumNat (9 ^ h) (fun u => termLen n d (relBlockType ty h u))

theorem blockLen_eq (n d h : Nat) (ty : BlockType) :
    blockLen n d h ty =
      numType ty .A h * paramA n d + numType ty .B h * paramB n d := by
  unfold blockLen numType
  have hcongr : sumNat (9 ^ h) (fun u => termLen n d (relBlockType ty h u)) =
      sumNat (9 ^ h) (fun u =>
        (if relBlockType ty h u = .A then 1 else 0) * paramA n d +
        (if relBlockType ty h u = .B then 1 else 0) * paramB n d) :=
    sumNat_congr (fun u _ => termLen_split n d _)
  rw [hcongr, sumNat_add_fn, sumNat_mul_const, sumNat_mul_const]

theorem blockLen_root_eq_n {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) :
    blockLen n d d .B = n := by
  rw [blockLen_eq, numType_eq, numType_eq]
  simp only [show ¬(BlockType.B = BlockType.A) by decide, ite_false, ite_true, Nat.add_zero]
  rw [Nat.mul_comm (halfPred d) (paramA n d), Nat.mul_comm (halfPred d + 1) (paramB n d)]
  exact paramA_mul_add_paramB_mul hd hn

theorem blockLen_ge_nine_pow_mul_paramMin (n d h : Nat) (ty : BlockType) :
    9 ^ h * paramMin n d ≤ blockLen n d h ty := by
  rw [blockLen_eq, numType_eq, numType_eq]
  have hA : paramMin n d ≤ paramA n d := paramMin_le_paramA n d
  have hB : paramMin n d ≤ paramB n d := paramMin_le_paramB n d
  have hodd : 2 * halfPred h + 1 = 9 ^ h := two_mul_halfPred_add_one h
  cases ty with
  | A =>
    simp only [ite_true, show ¬(BlockType.A = BlockType.B) by decide, ite_false, Nat.add_zero]
    have h1 : (halfPred h + 1) * paramMin n d ≤ (halfPred h + 1) * paramA n d :=
      Nat.mul_le_mul_left _ hA
    have h2 : halfPred h * paramMin n d ≤ halfPred h * paramB n d :=
      Nat.mul_le_mul_left _ hB
    have hsum : (halfPred h + 1) * paramMin n d + halfPred h * paramMin n d =
        9 ^ h * paramMin n d := by
      rw [← Nat.add_mul, show halfPred h + 1 + halfPred h = 9 ^ h by omega]
    omega
  | B =>
    simp only [ite_true, show ¬(BlockType.B = BlockType.A) by decide, ite_false, Nat.add_zero]
    have h1 : halfPred h * paramMin n d ≤ halfPred h * paramA n d :=
      Nat.mul_le_mul_left _ hA
    have h2 : (halfPred h + 1) * paramMin n d ≤ (halfPred h + 1) * paramB n d :=
      Nat.mul_le_mul_left _ hB
    have hsum : halfPred h * paramMin n d + (halfPred h + 1) * paramMin n d =
        9 ^ h * paramMin n d := by
      rw [← Nat.add_mul, show halfPred h + (halfPred h + 1) = 9 ^ h by omega]
    omega

theorem blockLen_pos {n d h : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (ty : BlockType) :
    0 < blockLen n d h ty := by
  have h1 : 0 < 9 ^ h * paramMin n d := Nat.mul_pos (nine_pow_pos h) (paramMin_pos hd hn)
  have h2 := blockLen_ge_nine_pow_mul_paramMin n d h ty
  omega

/-! ### Explicit ID Assignment, Injectivity, and Level-`i` Window Replication -/

def termStart (n d w : Nat) : Nat :=
  sumNat w (fun k => termLen n d (blockType d k))

def findTerm (n d pos : Nat) : Nat :=
  findBlock (fun k => termLen n d (blockType d k)) (9 ^ d) pos

def generalIdVal (n d pos : Nat) : Nat :=
  let w := findTerm n d pos
  pathRank d w * paramStride n d + (pos - termStart n d w)

/-- Explicit constructive ID assignment on a ring of arbitrary size `n`. -/
def generalId (n d : Nat) (i : Fin n) : Nat :=
  generalIdVal n d i.val

theorem termStart_full {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) :
    termStart n d (9 ^ d) = n := by
  unfold termStart
  have hcongr : sumNat (9 ^ d) (fun k => termLen n d (blockType d k)) =
      sumNat (9 ^ d) (fun k => termLen n d (relBlockType .B d k)) :=
    sumNat_congr (fun k _ => by rw [blockType_eq_relBlockType])
  rw [hcongr]
  exact blockLen_root_eq_n hd hn

/-- All IDs assigned by `generalId n d` to `Fin n` are distinct. -/
theorem generalId_injective {n d : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) :
    Function.Injective (generalId n d) := by
  intro i₁ i₂ h
  have hfull : termStart n d (9 ^ d) = n := termStart_full hd hn
  have hpos₁ : i₁.val < termStart n d (9 ^ d) := by rw [hfull]; exact i₁.isLt
  have hpos₂ : i₂.val < termStart n d (9 ^ d) := by rw [hfull]; exact i₂.isLt
  obtain ⟨hw₁, hlo₁, hhi₁⟩ :=
    findBlock_spec (fun k => termLen n d (blockType d k)) (9 ^ d) i₁.val hpos₁
  obtain ⟨hw₂, hlo₂, hhi₂⟩ :=
    findBlock_spec (fun k => termLen n d (blockType d k)) (9 ^ d) i₂.val hpos₂
  let w₁ := findTerm n d i₁.val
  let w₂ := findTerm n d i₂.val
  let off₁ := i₁.val - termStart n d w₁
  let off₂ := i₂.val - termStart n d w₂
  change w₁ < 9 ^ d at hw₁
  change termStart n d w₁ ≤ i₁.val at hlo₁
  change i₁.val < termStart n d w₁ + termLen n d (blockType d w₁) at hhi₁
  change w₂ < 9 ^ d at hw₂
  change termStart n d w₂ ≤ i₂.val at hlo₂
  change i₂.val < termStart n d w₂ + termLen n d (blockType d w₂) at hhi₂
  have hoff₁ : off₁ < paramStride n d :=
    Nat.lt_trans (by dsimp only [off₁]; omega) (termLen_lt_paramStride hd hn (blockType d w₁))
  have hoff₂ : off₂ < paramStride n d :=
    Nat.lt_trans (by dsimp only [off₂]; omega) (termLen_lt_paramStride hd hn (blockType d w₂))
  have heq : paramStride n d * pathRank d w₁ + off₁ = paramStride n d * pathRank d w₂ + off₂ := by
    rw [Nat.mul_comm (paramStride n d), Nat.mul_comm (paramStride n d)]
    exact h
  obtain ⟨hrank, hoff⟩ := euclid_unique hoff₁ hoff₂ heq
  have hweq : w₁ = w₂ := pathRank_inj d w₁ hw₁ w₂ hw₂ hrank
  have hval : i₁.val = i₂.val := by
    dsimp only [off₁, off₂] at hoff
    rw [hweq] at hlo₁ hoff
    omega
  exact Fin.ext hval

def blockStart (n d i w : Nat) : Nat :=
  termStart n d (w * 9 ^ (d - i))

theorem blockStart_succ {n d i : Nat} (hi : i ≤ d) (w : Nat) :
    blockStart n d i (w + 1) = blockStart n d i w + blockLen n d (d - i) (blockType i w) := by
  unfold blockStart termStart blockLen
  rw [Nat.succ_mul, sumNat_add]
  congr 1
  apply sumNat_congr
  intro u hu
  rw [blockType_descendant_of_le hi w u hu]

theorem blockStart_eq_sumNat {n d i : Nat} (hi : i ≤ d) (k : Nat) :
    blockStart n d i k = sumNat k (fun w => blockLen n d (d - i) (blockType i w)) := by
  induction k with
  | zero => simp [blockStart, termStart, sumNat]
  | succ k ih =>
    rw [blockStart_succ hi k, ih]
    rfl

theorem blockStart_full {n d i : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hi : i ≤ d) :
    blockStart n d i (9 ^ i) = n := by
  unfold blockStart
  rw [← nine_pow_add, show i + (d - i) = d by omega]
  exact termStart_full hd hn

theorem blockStart_lt_of_lt {n d i : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hi : i ≤ d)
    {w₁ w₂ : Nat} (hlt : w₁ < w₂) :
    blockStart n d i w₁ < blockStart n d i w₂ := by
  rw [blockStart_eq_sumNat hi w₁, blockStart_eq_sumNat hi w₂]
  have hle : sumNat (w₁ + 1) (fun w => blockLen n d (d - i) (blockType i w)) ≤
      sumNat w₂ (fun w => blockLen n d (d - i) (blockType i w)) :=
    sumNat_mono_bound hlt _
  simp only [sumNat] at hle
  have hpos : 0 < blockLen n d (d - i) (blockType i w₁) := blockLen_pos hd hn _
  omega

theorem blockStart_injective {n d i : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hi : i ≤ d) :
    Function.Injective (blockStart n d i) := by
  intro w₁ w₂ h
  by_cases h1 : w₁ < w₂
  · exact False.elim (Nat.ne_of_lt (blockStart_lt_of_lt hd hn hi h1) h)
  · by_cases h2 : w₂ < w₁
    · exact False.elim (Nat.ne_of_lt (blockStart_lt_of_lt hd hn hi h2) h.symm)
    · omega

theorem blockStart_lt_n {n d i : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hi : i ≤ d)
    {w : Nat} (hw : w < 9 ^ i) :
    blockStart n d i w < n := by
  calc
    blockStart n d i w < blockStart n d i (9 ^ i) := blockStart_lt_of_lt hd hn hi hw
    _ = n := blockStart_full hd hn hi

def relTermIdx (n d h : Nat) (ty : BlockType) (x : Nat) : Nat :=
  findBlock (fun u => termLen n d (relBlockType ty h u)) (9 ^ h) x

def relTermOff (n d h : Nat) (ty : BlockType) (x : Nat) : Nat :=
  x - sumNat (relTermIdx n d h ty x) (fun u => termLen n d (relBlockType ty h u))

def relId (n d h : Nat) (ty : BlockType) (x : Nat) : Nat :=
  relPathRank h (relTermIdx n d h ty x) * paramStride n d + relTermOff n d h ty x

theorem relId_lt {n d h : Nat} (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (ty : BlockType)
    {x : Nat} (hx : x < blockLen n d h ty) :
    relId n d h ty x < 9 ^ h * paramStride n d := by
  obtain ⟨_, hlo, hhi⟩ :=
    findBlock_spec (fun u => termLen n d (relBlockType ty h u)) (9 ^ h) x hx
  have hoff : relTermOff n d h ty x < paramStride n d := by
    unfold relTermOff relTermIdx
    simp only [sumNat] at hhi
    have hlt : x - sumNat (findBlock (fun u => termLen n d (relBlockType ty h u)) (9 ^ h) x)
        (fun u => termLen n d (relBlockType ty h u)) <
        termLen n d (relBlockType ty h
          (findBlock (fun u => termLen n d (relBlockType ty h u)) (9 ^ h) x)) := by
      omega
    exact Nat.lt_trans hlt (termLen_lt_paramStride hd hn _)
  have hrank : relPathRank h (relTermIdx n d h ty x) < 9 ^ h := relPathRank_lt h _
  have hle : relPathRank h (relTermIdx n d h ty x) + 1 ≤ 9 ^ h := hrank
  have hmul : (relPathRank h (relTermIdx n d h ty x) + 1) * paramStride n d ≤
      9 ^ h * paramStride n d := Nat.mul_le_mul_right _ hle
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold relId
  omega

/-- Inside any level-`i` block `w`, the ID splits cleanly into `pathRank i w` (high part)
and `relId` (low part depending only on height `d - i`, `blockType i w`, and internal offset `x`). -/
theorem generalIdVal_at_blockOffset {n d i : Nat} (hi : i ≤ d)
    {w x : Nat} (hw : w < 9 ^ i) (hx : x < blockLen n d (d - i) (blockType i w)) :
    generalIdVal n d (blockStart n d i w + x) =
      pathRank i w * (9 ^ (d - i) * paramStride n d) +
        relId n d (d - i) (blockType i w) x := by
  let h := d - i
  let ty := blockType i w
  let fRel : Nat → Nat := fun u => termLen n d (relBlockType ty h u)
  let u := relTermIdx n d h ty x
  let off := relTermOff n d h ty x
  obtain ⟨hu, hlo, hhi⟩ := findBlock_spec fRel (9 ^ h) x hx
  change u < 9 ^ h at hu
  change sumNat u fRel ≤ x at hlo
  change x < sumNat u fRel + fRel u at hhi
  have hoff_lt : off < termLen n d (blockType d (w * 9 ^ h + u)) := by
    rw [blockType_descendant_of_le hi w u hu]
    change x - sumNat u fRel < fRel u
    omega
  have hwu_lt : w * 9 ^ h + u < 9 ^ d := by
    have hle : (w + 1) * 9 ^ h ≤ 9 ^ i * 9 ^ h := Nat.mul_le_mul_right _ hw
    rw [Nat.add_mul, Nat.one_mul, ← nine_pow_add, show i + h = d by omega] at hle
    omega
  have hts : termStart n d (w * 9 ^ h + u) = blockStart n d i w + sumNat u fRel := by
    unfold termStart blockStart
    rw [sumNat_add]
    congr 1
    apply sumNat_congr
    intro v hv
    rw [blockType_descendant_of_le hi w v (Nat.lt_trans hv hu)]
  have hpos_eq : blockStart n d i w + x = termStart n d (w * 9 ^ h + u) + off := by
    rw [hts]
    change blockStart n d i w + x = blockStart n d i w + sumNat u fRel + (x - sumNat u fRel)
    omega
  have hft : findTerm n d (blockStart n d i w + x) = w * 9 ^ h + u := by
    rw [hpos_eq]
    exact findBlock_of_sumNat_add (fun k => termLen n d (blockType d k)) hwu_lt hoff_lt
  unfold generalIdVal
  rw [hft, hpos_eq]
  dsimp only
  rw [Nat.add_sub_cancel_left]
  rw [pathRank_descendant_of_le hi w u hu, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rfl

theorem ne_next_mod_nine_pow {i w : Nat} (hi : 1 ≤ i) (hw : w < 9 ^ i) :
    w ≠ (w + 1) % 9 ^ i := by
  have h9 : 9 ≤ 9 ^ i := nine_pow_le_nine_pow hi
  by_cases h : w + 1 < 9 ^ i
  · rw [Nat.mod_eq_of_lt h]; omega
  · have heq : w + 1 = 9 ^ i := by omega
    rw [heq, Nat.mod_self]; omega

/-- Advancing from the start of level-`i` block `w₁` through the two cyclically consecutive blocks
`(w₁, (w₁ + 1) % 9 ^ i)` hits offsets inside `w₁` followed by offsets inside `(w₁ + 1) % 9 ^ i`,
including across the cyclic wrap-around seam `w₁ = 9 ^ i - 1`. -/
theorem advance_pair_val {n d i : Nat} [NeZero n]
    (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hid : i ≤ d)
    {w₁ : Nat} (hw₁ : w₁ < 9 ^ i)
    {k : Nat}
    (hk : k < blockLen n d (d - i) (blockType i w₁) +
      blockLen n d (d - i) (blockType i ((w₁ + 1) % 9 ^ i))) :
    let s₁ : Fin n := ⟨blockStart n d i w₁, blockStart_lt_n hd hn hid hw₁⟩
    let len₁ := blockLen n d (d - i) (blockType i w₁)
    let w₂ := (w₁ + 1) % 9 ^ i
    (advance s₁ k).val =
      if k < len₁ then blockStart n d i w₁ + k
      else blockStart n d i w₂ + (k - len₁) := by
  intro s₁ len₁ w₂
  change (blockStart n d i w₁ + k) % n =
    if k < len₁ then blockStart n d i w₁ + k else blockStart n d i w₂ + (k - len₁)
  by_cases hlt : k < len₁
  · rw [ite_eq_left hlt]
    have hlt_n : blockStart n d i w₁ + k < n := by
      have hsucc : blockStart n d i (w₁ + 1) = blockStart n d i w₁ + len₁ :=
        blockStart_succ hid w₁
      have hle : blockStart n d i (w₁ + 1) ≤ n := by
        calc
          blockStart n d i (w₁ + 1) ≤ blockStart n d i (9 ^ i) := by
            rw [blockStart_eq_sumNat hid (w₁ + 1), blockStart_eq_sumNat hid (9 ^ i)]
            exact sumNat_mono_bound hw₁ _
          _ = n := blockStart_full hd hn hid
      omega
    exact Nat.mod_eq_of_lt hlt_n
  · rw [ite_eq_right hlt]
    have hsucc : blockStart n d i (w₁ + 1) = blockStart n d i w₁ + len₁ :=
      blockStart_succ hid w₁
    by_cases hwrap : w₁ + 1 < 9 ^ i
    · have hw₂ : w₂ = w₁ + 1 := Nat.mod_eq_of_lt hwrap
      have hsum : blockStart n d i w₁ + k = blockStart n d i w₂ + (k - len₁) := by
        rw [hw₂, hsucc]; omega
      have hlt_n : blockStart n d i w₂ + (k - len₁) < n := by
        have hsucc₂ : blockStart n d i (w₂ + 1) =
            blockStart n d i w₂ + blockLen n d (d - i) (blockType i w₂) :=
          blockStart_succ hid w₂
        have hle : blockStart n d i (w₂ + 1) ≤ n := by
          calc
            blockStart n d i (w₂ + 1) ≤ blockStart n d i (9 ^ i) := by
              rw [blockStart_eq_sumNat hid (w₂ + 1), blockStart_eq_sumNat hid (9 ^ i)]
              exact sumNat_mono_bound (by rw [hw₂]; exact hwrap) _
            _ = n := blockStart_full hd hn hid
        change k < len₁ + blockLen n d (d - i) (blockType i w₂) at hk
        omega
      rw [hsum]
      exact Nat.mod_eq_of_lt hlt_n
    · have heq9 : w₁ + 1 = 9 ^ i := by omega
      have hw₂ : w₂ = 0 := by
        dsimp only [w₂]
        rw [heq9, Nat.mod_self]
      have hfull : blockStart n d i w₁ + len₁ = n := by
        rw [← hsucc, heq9]
        exact blockStart_full hd hn hid
      have hsum : blockStart n d i w₁ + k = n + (k - len₁) := by omega
      have h0 : blockStart n d i w₂ = 0 := by
        rw [hw₂]; simp [blockStart, termStart, sumNat]
      have hlt_n : k - len₁ < n := by
        have h1le : 1 ≤ 9 ^ i := nine_pow_pos i
        have hle : blockStart n d i 1 ≤ n := by
          calc
            blockStart n d i 1 ≤ blockStart n d i (9 ^ i) := by
              rw [blockStart_eq_sumNat hid 1, blockStart_eq_sumNat hid (9 ^ i)]
              exact sumNat_mono_bound h1le _
            _ = n := blockStart_full hd hn hid
        have h1 : blockStart n d i 1 = blockLen n d (d - i) (blockType i 0) := by
          rw [blockStart_succ hid 0]
          simp [blockStart, termStart, sumNat]
        rw [← hw₂] at h1
        change k < len₁ + blockLen n d (d - i) (blockType i w₂) at hk
        omega
      rw [hsum, h0, Nat.zero_add, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hlt_n

/-- Two cyclically adjacent level-`i` block pairs with identical types and identical relative
path-rank order induce the exact same pairwise strict order of IDs over their full combined length. -/
theorem generalId_pair_order_equiv {n d i : Nat} [NeZero n]
    (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hi1 : 1 ≤ i) (hid : i ≤ d)
    {w₁ w₁' : Nat} (hw₁ : w₁ < 9 ^ i) (hw₁' : w₁' < 9 ^ i)
    (hty₁ : blockType i w₁' = blockType i w₁)
    (hty₂ : blockType i ((w₁' + 1) % 9 ^ i) = blockType i ((w₁ + 1) % 9 ^ i))
    (hord : pathRank i w₁ < pathRank i ((w₁ + 1) % 9 ^ i) ↔
      pathRank i w₁' < pathRank i ((w₁' + 1) % 9 ^ i))
    {k₁ k₂ : Nat}
    (hk₁ : k₁ < blockLen n d (d - i) (blockType i w₁) +
      blockLen n d (d - i) (blockType i ((w₁ + 1) % 9 ^ i)))
    (hk₂ : k₂ < blockLen n d (d - i) (blockType i w₁) +
      blockLen n d (d - i) (blockType i ((w₁ + 1) % 9 ^ i))) :
    let s₁ : Fin n := ⟨blockStart n d i w₁, blockStart_lt_n hd hn hid hw₁⟩
    let s₁' : Fin n := ⟨blockStart n d i w₁', blockStart_lt_n hd hn hid hw₁'⟩
    generalId n d (advance s₁ k₁) < generalId n d (advance s₁ k₂) ↔
      generalId n d (advance s₁' k₁) < generalId n d (advance s₁' k₂) := by
  intro s₁ s₁'
  let w₂ := (w₁ + 1) % 9 ^ i
  let w₂' := (w₁' + 1) % 9 ^ i
  change pathRank i w₁ < pathRank i w₂ ↔ pathRank i w₁' < pathRank i w₂' at hord
  change blockType i w₂' = blockType i w₂ at hty₂
  let len₁ := blockLen n d (d - i) (blockType i w₁)
  let len₂ := blockLen n d (d - i) (blockType i w₂)
  have hw₂ : w₂ < 9 ^ i := Nat.mod_lt _ (nine_pow_pos i)
  have hw₂' : w₂' < 9 ^ i := Nat.mod_lt _ (nine_pow_pos i)
  have hne : w₁ ≠ w₂ := ne_next_mod_nine_pow hi1 hw₁
  have hne' : w₁' ≠ w₂' := ne_next_mod_nine_pow hi1 hw₁'
  have hrank_ne : pathRank i w₁ ≠ pathRank i w₂ := fun h => hne (pathRank_inj i w₁ hw₁ w₂ hw₂ h)
  have hrank_ne' : pathRank i w₁' ≠ pathRank i w₂' := fun h => hne' (pathRank_inj i w₁' hw₁' w₂' hw₂' h)
  have hk₁' : k₁ < blockLen n d (d - i) (blockType i w₁') +
      blockLen n d (d - i) (blockType i w₂') := by
    rw [hty₁, hty₂]; exact hk₁
  have hk₂' : k₂ < blockLen n d (d - i) (blockType i w₁') +
      blockLen n d (d - i) (blockType i w₂') := by
    rw [hty₁, hty₂]; exact hk₂
  have hv₁ := advance_pair_val hd hn hid hw₁ hk₁
  have hv₂ := advance_pair_val hd hn hid hw₁ hk₂
  have hv₁' := advance_pair_val hd hn hid hw₁' hk₁'
  have hv₂' := advance_pair_val hd hn hid hw₁' hk₂'
  dsimp only at hv₁ hv₂ hv₁' hv₂'
  unfold generalId
  rw [hv₁, hv₂, hv₁', hv₂', hty₁]
  change k₁ < len₁ + len₂ at hk₁
  change k₂ < len₁ + len₂ at hk₂
  by_cases h1 : k₁ < blockLen n d (d - i) (blockType i w₁)
  · by_cases h2 : k₂ < blockLen n d (d - i) (blockType i w₁)
    · rw [ite_eq_left h1, ite_eq_left h2] <;>
        try rw [ite_eq_left h1, ite_eq_left h2]
      have h1' : k₁ < blockLen n d (d - i) (blockType i w₁') := by rw [hty₁]; exact h1
      have h2' : k₂ < blockLen n d (d - i) (blockType i w₁') := by rw [hty₁]; exact h2
      rw [generalIdVal_at_blockOffset hid (w := w₁) (x := k₁) hw₁ h1,
          generalIdVal_at_blockOffset hid (w := w₁) (x := k₂) hw₁ h2,
          generalIdVal_at_blockOffset hid (w := w₁') (x := k₁) hw₁' h1',
          generalIdVal_at_blockOffset hid (w := w₁') (x := k₂) hw₁' h2', hty₁]
      omega
    · rw [ite_eq_left h1, ite_eq_right h2] <;>
        try rw [ite_eq_left h1, ite_eq_right h2]
      have h1' : k₁ < blockLen n d (d - i) (blockType i w₁') := by rw [hty₁]; exact h1
      have h2b : k₂ - len₁ < len₂ := by omega
      have h2b' : k₂ - len₁ < blockLen n d (d - i) (blockType i w₂') := by rw [hty₂]; exact h2b
      rw [generalIdVal_at_blockOffset hid (w := w₁) (x := k₁) hw₁ h1,
          generalIdVal_at_blockOffset hid (w := w₂) (x := k₂ - len₁) hw₂ h2b,
          generalIdVal_at_blockOffset hid (w := w₁') (x := k₁) hw₁' h1',
          generalIdVal_at_blockOffset hid (w := w₂') (x := k₂ - len₁) hw₂' h2b']
      rw [mul_add_lt_iff_of_ne (relId_lt hd hn _ h1) (relId_lt hd hn _ h2b) hrank_ne,
          mul_add_lt_iff_of_ne (relId_lt hd hn _ h1') (relId_lt hd hn _ h2b') hrank_ne']
      exact hord
  · by_cases h2 : k₂ < blockLen n d (d - i) (blockType i w₁)
    · rw [ite_eq_right h1, ite_eq_left h2] <;>
        try rw [ite_eq_right h1, ite_eq_left h2]
      have h1b : k₁ - len₁ < len₂ := by omega
      have h1b' : k₁ - len₁ < blockLen n d (d - i) (blockType i w₂') := by rw [hty₂]; exact h1b
      have h2' : k₂ < blockLen n d (d - i) (blockType i w₁') := by rw [hty₁]; exact h2
      rw [generalIdVal_at_blockOffset hid (w := w₂) (x := k₁ - len₁) hw₂ h1b,
          generalIdVal_at_blockOffset hid (w := w₁) (x := k₂) hw₁ h2,
          generalIdVal_at_blockOffset hid (w := w₂') (x := k₁ - len₁) hw₂' h1b',
          generalIdVal_at_blockOffset hid (w := w₁') (x := k₂) hw₁' h2']
      rw [mul_add_lt_iff_of_ne (relId_lt hd hn _ h1b) (relId_lt hd hn _ h2) hrank_ne.symm,
          mul_add_lt_iff_of_ne (relId_lt hd hn _ h1b') (relId_lt hd hn _ h2') hrank_ne'.symm]
      change pathRank i w₂ < pathRank i w₁ ↔ pathRank i w₂' < pathRank i w₁'
      omega
    · rw [ite_eq_right h1, ite_eq_right h2] <;>
        try rw [ite_eq_right h1, ite_eq_right h2]
      have h1b : k₁ - len₁ < len₂ := by omega
      have h2b : k₂ - len₁ < len₂ := by omega
      have h1b' : k₁ - len₁ < blockLen n d (d - i) (blockType i w₂') := by rw [hty₂]; exact h1b
      have h2b' : k₂ - len₁ < blockLen n d (d - i) (blockType i w₂') := by rw [hty₂]; exact h2b
      rw [generalIdVal_at_blockOffset hid (w := w₂) (x := k₁ - len₁) hw₂ h1b,
          generalIdVal_at_blockOffset hid (w := w₂) (x := k₂ - len₁) hw₂ h2b,
          generalIdVal_at_blockOffset hid (w := w₂') (x := k₁ - len₁) hw₂' h1b',
          generalIdVal_at_blockOffset hid (w := w₂') (x := k₂ - len₁) hw₂' h2b', hty₂]
      simp only [Nat.add_lt_add_iff_left]

/-- Level-`i` replication theorem: for any `1 ≤ i ≤ d`, any position `x`, and any cyclic window
`[-a, b]` of length `a + b + 1 ≤ 9 ^ (d - i) * paramMin n d + 1`, there are `9 ^ (i - 1)` distinct
ring positions whose `[-a, b]` windows have the exact same pairwise strict ID order as `x`. -/
theorem generalId_level_peers {n d i : Nat} [NeZero n]
    (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hi1 : 1 ≤ i) (hid : i ≤ d)
    (x : Fin n) (a b : Nat) (hlen : a + b + 1 ≤ 9 ^ (d - i) * paramMin n d + 1) :
    ∃ g : Fin (9 ^ (i - 1)) → Fin n, Function.Injective g ∧
      ∀ r : Fin (9 ^ (i - 1)), ∀ u < a + b + 1, ∀ v < a + b + 1,
        generalId n d (windowPos x a u) < generalId n d (windowPos x a v) ↔
          generalId n d (windowPos (g r) a u) < generalId n d (windowPos (g r) a v) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  let start : Fin n := retreat x a
  let fBlk : Nat → Nat := fun w => blockLen n d (d - (j + 1)) (blockType (j + 1) w)
  have hstart_lt : start.val < sumNat (9 ^ (j + 1)) fBlk := by
    rw [← blockStart_eq_sumNat hid (9 ^ (j + 1)), blockStart_full hd hn hid]
    exact start.isLt
  obtain ⟨hw₁, hlo, hhi⟩ := findBlock_spec fBlk (9 ^ (j + 1)) start.val hstart_lt
  let w₁ := findBlock fBlk (9 ^ (j + 1)) start.val
  change w₁ < 9 ^ (j + 1) at hw₁
  rw [← blockStart_eq_sumNat hid] at hlo
  rw [← blockStart_eq_sumNat hid, blockStart_succ hid] at hhi
  let len₁ := blockLen n d (d - (j + 1)) (blockType (j + 1) w₁)
  let δ := start.val - blockStart n d (j + 1) w₁
  have hδ_lt : δ < len₁ := by dsimp only [δ, len₁, w₁]; omega
  let s₁ : Fin n := ⟨blockStart n d (j + 1) w₁, blockStart_lt_n hd hn hid hw₁⟩
  have hstart_eq : start = advance s₁ δ := by
    apply Fin.ext
    change start.val = (blockStart n d (j + 1) w₁ + δ) % n
    have hadd : blockStart n d (j + 1) w₁ + δ = start.val := by dsimp only [δ, w₁]; omega
    rw [hadd]
    exact (Nat.mod_eq_of_lt start.isLt).symm
  have hwin_x : ∀ u, windowPos x a u = advance s₁ (δ + u) := by
    intro u
    change advance start u = advance s₁ (δ + u)
    rw [hstart_eq, advance_add]
  let w₂ := (w₁ + 1) % 9 ^ (j + 1)
  let ty₁ := blockType (j + 1) w₁
  let ty₂ := blockType (j + 1) w₂
  let lt := decide (pathRank (j + 1) w₁ < pathRank (j + 1) w₂)
  let kOf : Fin (9 ^ j) → Nat := fun r => matchChildIdx (blockType j r.val) ty₁ ty₂ lt
  let w₁' : Fin (9 ^ j) → Nat := fun r => r.val * 9 + kOf r
  have hk_lt : ∀ r : Fin (9 ^ j), kOf r < 8 := fun r =>
    (matchChildIdx_spec (blockType j r.val) ty₁ ty₂ lt).1
  have hw₁'_succ_lt : ∀ r : Fin (9 ^ j), w₁' r + 1 < 9 ^ (j + 1) := by
    intro r
    have hk := hk_lt r
    have hr := r.isLt
    rw [Nat.pow_succ]
    dsimp only [w₁']
    omega
  have hw₁'_lt : ∀ r : Fin (9 ^ j), w₁' r < 9 ^ (j + 1) := fun r =>
    Nat.lt_of_succ_lt (hw₁'_succ_lt r)
  let s₁' : Fin (9 ^ j) → Fin n :=
    fun r => ⟨blockStart n d (j + 1) (w₁' r), blockStart_lt_n hd hn hid (hw₁'_lt r)⟩
  let g : Fin (9 ^ j) → Fin n := fun r => advance (s₁' r) (δ + a)
  refine ⟨g, ?_, ?_⟩
  · intro r₁ r₂ hEq
    have hs : s₁' r₁ = s₁' r₂ := advance_injective (δ + a) hEq
    have hbs : blockStart n d (j + 1) (w₁' r₁) = blockStart n d (j + 1) (w₁' r₂) :=
      congrArg Fin.val hs
    have hw : w₁' r₁ = w₁' r₂ := blockStart_injective hd hn hid hbs
    have hk₁ := hk_lt r₁
    have hk₂ := hk_lt r₂
    dsimp only [w₁'] at hw
    exact Fin.ext (by omega)
  · intro r u hu v hv
    obtain ⟨hk8, htyL, htyR, hlt_spec⟩ := matchChildIdx_spec (blockType j r.val) ty₁ ty₂ lt
    change kOf r < 8 at hk8
    have hk9 : kOf r < 9 := Nat.lt_trans hk8 (by decide)
    have hks9 : kOf r + 1 < 9 := Nat.succ_lt_succ hk8
    have hw₂'_eq : (w₁' r + 1) % 9 ^ (j + 1) = r.val * 9 + (kOf r + 1) := by
      rw [Nat.mod_eq_of_lt (hw₁'_succ_lt r)]
      dsimp only [w₁']
      omega
    have hty₁' : blockType (j + 1) (w₁' r) = ty₁ := by
      dsimp only [w₁']
      rw [blockType_child j r.val (kOf r) hk9]
      exact htyL
    have hty₂' : blockType (j + 1) ((w₁' r + 1) % 9 ^ (j + 1)) = ty₂ := by
      rw [hw₂'_eq, blockType_child j r.val (kOf r + 1) hks9]
      exact htyR
    have hord' : pathRank (j + 1) w₁ < pathRank (j + 1) w₂ ↔
        pathRank (j + 1) (w₁' r) < pathRank (j + 1) ((w₁' r + 1) % 9 ^ (j + 1)) := by
      rw [hw₂'_eq]
      dsimp only [w₁']
      rw [pathRank_child j r.val (kOf r) hk9,
          pathRank_child j r.val (kOf r + 1) hks9]
      have hiff : childRank (kOf r) < childRank (kOf r + 1) ↔
          pathRank (j + 1) w₁ < pathRank (j + 1) w₂ := by
        change decide (childRank (kOf r) < childRank (kOf r + 1)) =
          decide (pathRank (j + 1) w₁ < pathRank (j + 1) w₂) at hlt_spec
        exact decide_eq_decide.mp hlt_spec
      omega
    have hlen₂ : 9 ^ (d - (j + 1)) * paramMin n d ≤ blockLen n d (d - (j + 1)) ty₂ :=
      blockLen_ge_nine_pow_mul_paramMin n d (d - (j + 1)) ty₂
    have hdu : δ + u < len₁ + blockLen n d (d - (j + 1)) ty₂ := by omega
    have hdv : δ + v < len₁ + blockLen n d (d - (j + 1)) ty₂ := by omega
    rw [hwin_x u, hwin_x v, windowPos_advance_add (s₁' r) δ a u,
        windowPos_advance_add (s₁' r) δ a v]
    exact generalId_pair_order_equiv hd hn hi1 hid hw₁ (hw₁'_lt r) hty₁' hty₂' hord' hdu hdv

end DistributedAlgorithms.RingReplication

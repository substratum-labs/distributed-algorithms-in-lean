import DistributedAlgorithms.MutualExclusion.BoundedBypass
import DistributedAlgorithms.MutualExclusion.TournamentMachine
import DistributedAlgorithms.IOA.FairExtensionPrefix

/-! Lynch, *Distributed Algorithms* (1996), §10.5.3, pp. 293–294.
Unbounded bypass for the split-register tournament mutual exclusion algorithm
with at least four leaves (`h ≥ 2`) and cyclic region users.

Leaf `0` enters its trying region, writes its level-0 flag (`1`), and is then
suspended before writing its level-0 turn. Leaf `2^h - 1` repeatedly executes
complete solo critical-section cycles: at level `0` leaf `0` is not among its
opponents, and at every higher level `k ≥ 1` leaf `0`'s flag value `1` is low
(`1 ≤ k`), so every fresh flag scan passes on flags alone regardless of the
contents of the turn registers. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA SharedMemory.LocalReplay

local instance (h : Nat) : DecidableEq (ports (signature h)).Var :=
  inferInstanceAs (DecidableEq (Register h))

/-- Cyclic region users (Lynch §10.2): each user's state is its current `Region`,
starting in `.remainder`, issuing requests from `b.source` to `b.target`,
accepting replies into `b.target`, and preserving its region on private steps. -/
def cyclicUsers (h : Nat) : Collection (signature h) where
  User _ := Region
  region u := u
  start u := u = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal _ u v := v = u
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent h := h

/-- Leaf `0`, the trying process suspended after its level-0 flag write. -/
def zeroLeaf (h : Nat) : Leaf h :=
  ⟨0, Nat.pow_pos (by decide)⟩

/-- Leaf `2^h - 1`, the fixed peer that bypasses `zeroLeaf h` arbitrarily often. -/
def lastLeaf (h : Nat) : Leaf h :=
  ⟨2 ^ h - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩

/-- Bottom tournament level `0` (printed level 1 in Lynch §10.5.3). -/
def levelZero {h : Nat} (hh : 2 ≤ h) : Level h :=
  ⟨0, by omega⟩

private theorem four_le_two_pow {h : Nat} (hh : 2 ≤ h) : 4 ≤ 2 ^ h := by
  have hpow : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
  omega

/-- For height `h ≥ 2`, the first and last leaves are distinct. -/
theorem lastLeaf_ne_zeroLeaf {h : Nat} (hh : 2 ≤ h) : lastLeaf h ≠ zeroLeaf h := by
  intro heq
  have hval : (lastLeaf h).val = (zeroLeaf h).val := congrArg Fin.val heq
  have h4 := four_le_two_pow hh
  change 2 ^ h - 1 = 0 at hval
  omega

private theorem zeroLeaf_ne_lastLeaf {h : Nat} (hh : 2 ≤ h) : zeroLeaf h ≠ lastLeaf h :=
  (lastLeaf_ne_zeroLeaf hh).symm

private theorem flag_zeroLeaf_ne_lastLeaf {h : Nat} (hh : 2 ≤ h) :
    (Register.flag (zeroLeaf h) : Register h) ≠ Register.flag (lastLeaf h) :=
  fun heq => zeroLeaf_ne_lastLeaf hh (Register.flag.inj heq)

/-- For height `h ≥ 2` (at least four leaves), leaf `0` and leaf `2^h - 1` do
not share a bottom-level competition node, so leaf `0` is not a level-0 opponent
of leaf `2^h - 1`. -/
theorem zeroLeaf_not_mem_opponents_levelZero {h : Nat} (hh : 2 ≤ h) :
    zeroLeaf h ∉ opponents (lastLeaf h) (levelZero hh) := by
  intro hmem
  have hcomp : comp (zeroLeaf h) (levelZero hh) = comp (lastLeaf h) (levelZero hh) :=
    (mem_opponents.mp hmem).1
  have hbits := congrArg (fun x : Node h => x.bits.val) hcomp
  change childPrefix (zeroLeaf h) (levelZero hh) / 2 =
    childPrefix (lastLeaf h) (levelZero hh) / 2 at hbits
  simp only [childPrefix, zeroLeaf, lastLeaf, levelZero, Nat.pow_zero, Nat.div_one] at hbits
  have h4 := four_le_two_pow hh
  omega

private theorem opponent_ne_self {h : Nat} {i j : Leaf h} {k : Level h}
    (hmem : j ∈ opponents i k) : j ≠ i := by
  intro heq
  subst heq
  exact (mem_opponents.mp hmem).2 rfl

private theorem opponent_level_pos_of_zeroLeaf {h : Nat} (hh : 2 ≤ h) {k : Level h}
    (hmem : zeroLeaf h ∈ opponents (lastLeaf h) k) : 1 ≤ k.val := by
  by_contra hlt
  have hk0 : k = levelZero hh := Fin.ext (by change k.val = 0; omega)
  rw [hk0] at hmem
  exact zeroLeaf_not_mem_opponents_levelZero hh hmem

private theorem next_zero_eq {h : Nat} (hh : 2 ≤ h) :
    next h 0 = .round (levelZero hh) .setFlag := by
  simp [next, levelZero, show 0 < h by omega]

private theorem next_lt_eq {h : Nat} (k : Level h) :
    next h k.val = .round k .setFlag := by
  simp [next, k.isLt]

private theorem next_top_eq (h : Nat) :
    next h h = .grant := by
  simp [next]

/-! ### Finite execution fragments and list-based indexing -/

private theorem word_prepend_ofList {α : Type} (xs ys : List α) :
    Word.prepend xs (Word.ofList ys) = Word.ofList (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, Word.ofList_cons, Word.prepend, ih]

private theorem getElem?_append_lt {α : Type} (xs ys : List α) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? :=
  List.getElem?_append_left hi

private theorem getElem?_append_add {α : Type} (xs ys : List α) (i : Nat) :
    (xs ++ ys)[xs.length + i]? = ys[i]? := by
  change (Word.ofList (xs ++ ys)).get? (xs.length + i) = (Word.ofList ys).get? i
  rw [← word_prepend_ofList]
  exact Word.prepend_get?_add xs (Word.ofList ys) i

private theorem path_join_ofList {S Act : Type} (s u : S) (xs ys : List (Act × S)) :
    (Path.ofList s xs).join xs (Path.ofList u ys) = Path.ofList s (xs ++ ys) :=
  congrArg (Path.mk s) (word_prepend_ofList xs ys)

/-- A finite list of `(action, poststate)` pairs forming a legal fragment of `A`
from start state `s` to end state `t`. -/
def LegalFrag {S Act : Type} (A : Automaton S Act) (s : S) (xs : List (Act × S)) (t : S) : Prop :=
  (Path.ofList s xs).Legal A ∧ (Path.ofList s xs).stateAt xs.length = t

private theorem LegalFrag.nil {S Act : Type} (A : Automaton S Act) (s : S) :
    LegalFrag A s [] s :=
  ⟨fun _ _ _ h => by simp [Path.ofList, Word.ofList] at h, rfl⟩

private theorem LegalFrag.single {S Act : Type} {A : Automaton S Act} {s t : S} {a : Act}
    (h : A.step s a t) : LegalFrag A s [(a, t)] t := by
  refine ⟨?_, rfl⟩
  intro n b u he
  cases n with
  | zero =>
    change some (a, t) = some (b, u) at he
    cases Option.some.inj he
    exact h
  | succ n =>
    simp [Path.ofList, Word.ofList] at he

private theorem LegalFrag.append {S Act : Type} {A : Automaton S Act}
    {s u t : S} {xs ys : List (Act × S)}
    (h1 : LegalFrag A s xs u) (h2 : LegalFrag A u ys t) :
    LegalFrag A s (xs ++ ys) t := by
  have hjoin := path_join_ofList s u xs ys
  have hlegal : (Path.ofList s (xs ++ ys)).Legal A :=
    hjoin ▸ Path.join_legal h1.1 rfl h1.2.symm h2.1
  have hend : (Path.ofList s (xs ++ ys)).stateAt (xs ++ ys).length = t := by
    rw [List.length_append, ← hjoin]
    exact (Path.join_state_add (Path.ofList s xs) (Path.ofList u ys) rfl h1.2.symm ys.length).trans
      h2.2
  exact ⟨hlegal, hend⟩

/-! ### Initial configuration and primitive closed-machine step builders -/

/-- Concrete initial configuration: all PCs at `.rem`, all flags `0`, all turns
`0`, and all cyclic users in `.remainder`. -/
def initState (h : Nat) : Config (cyclicUsers h) :=
  (⟨fun _ => .rem, fun x => match x with
    | .flag _ => (0 : Fin (h + 1))
    | .turn _ => (0 : Fin 2)⟩, fun _ => .remainder)

/-- `initState h` satisfies the initial predicate of the closed tournament machine. -/
theorem initState_initial (h : Nat) :
    (closed (machine h) (cyclicUsers h)).initial (initState h) :=
  ⟨⟨fun _ => rfl, fun x => by cases x with | flag _ => rfl | turn _ => trivial⟩, fun _ => rfl⟩

private theorem step_tryEntry {h : Nat} {s : Config (cyclicUsers h)} {i : Leaf h}
    (hrem : s.2 i = .remainder) :
    (closed (machine h) (cyclicUsers h)).step s ⟨i, .port .input .tryEntry⟩
      (⟨Function.update s.1.proc i (next h 0), s.1.heap⟩, Function.update s.2 i Region.trying) :=
  ⟨⟨⟨Function.update_self .., rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
    ⟨hrem, Function.update_self ..⟩, fun _ ne => Function.update_of_ne ne ..⟩

private theorem step_grant {h : Nat} {s : Config (cyclicUsers h)} {i : Leaf h}
    (hpc : localPC s i = .grant) :
    (closed (machine h) (cyclicUsers h)).step s ⟨i, .port .output .grant⟩
      (⟨Function.update s.1.proc i PC.critical, s.1.heap⟩,
        Function.update s.2 i Region.critical) :=
  ⟨⟨⟨⟨hpc, Function.update_self ..⟩, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
    Function.update_self .., fun _ ne => Function.update_of_ne ne ..⟩

private theorem step_release {h : Nat} {s : Config (cyclicUsers h)} {i : Leaf h}
    (hcrit : s.2 i = .critical) :
    (closed (machine h) (cyclicUsers h)).step s ⟨i, .port .input .release⟩
      (⟨Function.update s.1.proc i PC.reset, s.1.heap⟩, Function.update s.2 i Region.exit) :=
  ⟨⟨⟨Function.update_self .., rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
    ⟨hcrit, Function.update_self ..⟩, fun _ ne => Function.update_of_ne ne ..⟩

private theorem step_done {h : Nat} {s : Config (cyclicUsers h)} {i : Leaf h}
    (hpc : localPC s i = .done) :
    (closed (machine h) (cyclicUsers h)).step s ⟨i, .port .output .done⟩
      (⟨Function.update s.1.proc i PC.rem, s.1.heap⟩, Function.update s.2 i Region.remainder) :=
  ⟨⟨⟨⟨hpc, Function.update_self ..⟩, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
    Function.update_self .., fun _ ne => Function.update_of_ne ne ..⟩

private theorem step_setFlag {h : Nat} {s : Config (cyclicUsers h)} {i : Leaf h} {k : Level h}
    (hpc : localPC s i = .round k .setFlag) :
    (closed (machine h) (cyclicUsers h)).step s ⟨i, .access (Register.flag i) (.setFlag k)⟩
      (⟨Function.update s.1.proc i (PC.round k .setTurn),
        Function.update s.1.heap (Register.flag i) k.succ⟩, s.2) :=
  (access_step_iff (.setFlag k)).mpr
    ⟨⟨hpc, Prod.ext (Function.update_self ..) (Function.update_self ..),
      fun _ ne => Function.update_of_ne ne ..⟩,
      fun _ ne => Function.update_of_ne ne .., rfl, fun _ _ => rfl⟩

private theorem step_setTurn {h : Nat} {s : Config (cyclicUsers h)} {i : Leaf h} {k : Level h}
    (hpc : localPC s i = .round k .setTurn) :
    (closed (machine h) (cyclicUsers h)).step s
      ⟨i, .access (Register.turn (comp i k)) (.setTurn k)⟩
      (⟨Function.update s.1.proc i (PC.round k (.scan (opponents i k) ∅)),
        Function.update s.1.heap (Register.turn (comp i k)) (role i k)⟩, s.2) :=
  (access_step_iff (.setTurn k)).mpr
    ⟨⟨hpc, Prod.ext (Function.update_self ..) (Function.update_self ..),
      fun _ ne => Function.update_of_ne ne ..⟩,
      fun _ ne => Function.update_of_ne ne .., rfl, fun _ _ => rfl⟩

private theorem step_readFlag {h : Nat} {s : Config (cyclicUsers h)} {i j : Leaf h} {k : Level h}
    {R L : Finset (Leaf h)} {nextPC : PC h}
    (hjNe : j ≠ i) (hpc : localPC s i = .round k (.scan R L))
    (hjR : j ∈ R) (hjOpp : j ∈ opponents i k)
    (hnext : afterRead i k (R.erase j) (sample j k (flags s j) L) = nextPC) :
    (closed (machine h) (cyclicUsers h)).step s
      ⟨i, .access (Register.flag j) (.readFlag k j hjNe)⟩
      (⟨Function.update s.1.proc i nextPC, s.1.heap⟩, s.2) := by
  apply (access_step_iff (.readFlag k j hjNe)).mpr
  refine ⟨⟨⟨R, L, hpc, hjR, hjOpp⟩, ?_, fun _ _ => rfl⟩,
    fun _ ne => Function.update_of_ne ne .., rfl, fun _ _ => rfl⟩
  rw [hpc]
  exact Prod.ext ((Function.update_self ..).trans hnext.symm) rfl

private theorem step_reset {h : Nat} {s : Config (cyclicUsers h)} {i : Leaf h}
    (hpc : localPC s i = .reset) :
    (closed (machine h) (cyclicUsers h)).step s ⟨i, .access (Register.flag i) .reset⟩
      (⟨Function.update s.1.proc i PC.done,
        Function.update s.1.heap (Register.flag i) (0 : Fin (h + 1))⟩, s.2) :=
  (access_step_iff (Access.reset (i := i))).mpr
    ⟨⟨hpc, Prod.ext (Function.update_self ..) (Function.update_self ..),
      fun _ ne => Function.update_of_ne ne ..⟩,
      fun _ ne => Function.update_of_ne ne .., rfl, fun _ _ => rfl⟩

/-! ### Solo-cycle invariants and construction modulo turn registers -/

/-- State invariant between repeated solo cycles of `lastLeaf h`, modulo turn
register values: `zeroLeaf h` is suspended in `.trying` at level `0`, `.setTurn`
with flag `1`; `lastLeaf h` is idle at `.rem` in `.remainder`; and every flag
other than `zeroLeaf h`'s is `0`. -/
structure CycleInvariant {h : Nat} (hh : 2 ≤ h) (s : Config (cyclicUsers h)) : Prop where
  pc_zero : localPC s (zeroLeaf h) = .round (levelZero hh) .setTurn
  pc_last : localPC s (lastLeaf h) = .rem
  flag_zero : flags s (zeroLeaf h) = (levelZero hh).succ
  flag_other : ∀ j, j ≠ zeroLeaf h → flags s j = 0
  user_zero : s.2 (zeroLeaf h) = .trying
  user_last : s.2 (lastLeaf h) = .remainder

/-- Invariant at the boundary of level `l` during `lastLeaf h`'s climb. -/
private structure AtLevel {h : Nat} (hh : 2 ≤ h) (l : Nat) (s : Config (cyclicUsers h)) : Prop where
  pc_zero : localPC s (zeroLeaf h) = .round (levelZero hh) .setTurn
  pc_last : localPC s (lastLeaf h) = next h l
  flag_zero : flags s (zeroLeaf h) = (levelZero hh).succ
  flag_other : ∀ j, j ≠ zeroLeaf h → j ≠ lastLeaf h → flags s j = 0
  user_zero : s.2 (zeroLeaf h) = .trying
  user_last : s.2 (lastLeaf h) = .trying

/-- Invariant while `lastLeaf h` scans its unread opponents at level `k`. -/
private structure InScan {h : Nat} (hh : 2 ≤ h) (k : Level h)
    (unread low : Finset (Leaf h)) (s : Config (cyclicUsers h)) : Prop where
  pc_zero : localPC s (zeroLeaf h) = .round (levelZero hh) .setTurn
  pc_last : localPC s (lastLeaf h) = .round k (.scan unread low)
  flag_zero : flags s (zeroLeaf h) = (levelZero hh).succ
  flag_other : ∀ j, j ≠ zeroLeaf h → j ≠ lastLeaf h → flags s j = 0
  user_zero : s.2 (zeroLeaf h) = .trying
  user_last : s.2 (lastLeaf h) = .trying
  sub : unread ⊆ opponents (lastLeaf h) k
  cover : opponents (lastLeaf h) k ⊆ unread ∪ low

/-- Two-step initial prefix: `zeroLeaf h` enters trying and executes its owned
level-0 `.setFlag` access, establishing `CycleInvariant`. -/
private theorem prefix_zero_suspended {h : Nat} (hh : 2 ≤ h) :
    ∃ (e0 e1 : Label (signature h) × Config (cyclicUsers h)),
      LegalFrag (closed (machine h) (cyclicUsers h)) (initState h) [e0, e1] e1.2 ∧
      e0.2.2 (zeroLeaf h) = .trying ∧
      e1.2.2 (zeroLeaf h) = .trying ∧
      Owned (zeroLeaf h) e1.1 ∧
      CycleInvariant hh e1.2 := by
  let s0 := initState h
  let s1 : Config (cyclicUsers h) :=
    (⟨Function.update s0.1.proc (zeroLeaf h) (next h 0), s0.1.heap⟩,
      Function.update s0.2 (zeroLeaf h) Region.trying)
  have step0 : (closed (machine h) (cyclicUsers h)).step s0
      ⟨zeroLeaf h, .port .input .tryEntry⟩ s1 :=
    step_tryEntry (s := s0) (i := zeroLeaf h) rfl
  have hpc1 : localPC s1 (zeroLeaf h) = .round (levelZero hh) .setFlag := by
    have self : localPC s1 (zeroLeaf h) = next h 0 :=
      Function.update_self (zeroLeaf h) (next h 0) s0.1.proc
    exact self.trans (next_zero_eq hh)
  let s2 : Config (cyclicUsers h) :=
    (⟨Function.update s1.1.proc (zeroLeaf h) (PC.round (levelZero hh) .setTurn),
      Function.update s1.1.heap (Register.flag (zeroLeaf h)) (levelZero hh).succ⟩, s1.2)
  have step1 : (closed (machine h) (cyclicUsers h)).step s1
      ⟨zeroLeaf h, .access (Register.flag (zeroLeaf h)) (.setFlag (levelZero hh))⟩ s2 :=
    step_setFlag hpc1
  have huser : s1.2 (zeroLeaf h) = .trying :=
    Function.update_self (zeroLeaf h) Region.trying s0.2
  refine ⟨(⟨zeroLeaf h, .port .input .tryEntry⟩, s1),
    (⟨zeroLeaf h, .access (Register.flag (zeroLeaf h)) (.setFlag (levelZero hh))⟩, s2),
    (LegalFrag.single step0).append (LegalFrag.single step1),
    huser, huser, ⟨rfl, rfl⟩, ?_⟩
  change CycleInvariant hh s2
  refine ⟨?_, ?_, ?_, ?_, huser, ?_⟩
  · exact Function.update_self (zeroLeaf h) (PC.round (levelZero hh) .setTurn) s1.1.proc
  · have ne := lastLeaf_ne_zeroLeaf hh
    exact (Function.update_of_ne ne (PC.round (levelZero hh) .setTurn) s1.1.proc).trans
      (Function.update_of_ne ne (next h 0) s0.1.proc)
  · exact Function.update_self (Register.flag (zeroLeaf h)) (levelZero hh).succ s1.1.heap
  · intro j hj0
    have hreg : (Register.flag j : Register h) ≠ Register.flag (zeroLeaf h) :=
      fun heq => hj0 (Register.flag.inj heq)
    exact Function.update_of_ne hreg (levelZero hh).succ s1.1.heap
  · exact Function.update_of_ne (lastLeaf_ne_zeroLeaf hh) Region.trying s0.2

private theorem flag_le_level_of_opponent {h : Nat} (hh : 2 ≤ h) {k : Level h}
    {R L : Finset (Leaf h)} {s : Config (cyclicUsers h)} (hs : InScan hh k R L s)
    {j : Leaf h} (hj : j ∈ opponents (lastLeaf h) k) :
    (flags s j).val ≤ k.val := by
  by_cases hj0 : j = zeroLeaf h
  · subst hj0
    rw [hs.flag_zero]
    exact opponent_level_pos_of_zeroLeaf hh hj
  · have hjLast : j ≠ lastLeaf h := opponent_ne_self hj
    rw [hs.flag_other j hj0 hjLast]
    exact Nat.zero_le _

/-- Inductively scan the finite unread opponent set by erasing one element per
step. Because every opponent's flag is at most `k.val`, the pass finishes at
`next h (k.val + 1)` without consulting any turn register. -/
private theorem scan_opponents {h : Nat} (hh : 2 ≤ h) (k : Level h) :
    ∀ (n : Nat) (R L : Finset (Leaf h)) (s : Config (cyclicUsers h)),
      R.card = n + 1 → InScan hh k R L s →
      ∃ (xs : List (Label (signature h) × Config (cyclicUsers h))) (t : Config (cyclicUsers h)),
        LegalFrag (closed (machine h) (cyclicUsers h)) s xs t ∧
        (∀ e ∈ xs, e.2.2 (zeroLeaf h) = .trying) ∧
        AtLevel hh (k.val + 1) t := by
  intro n
  induction n with
  | zero =>
    intro R L s hcard hs
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hjR⟩ := hne
    have hjOpp : j ∈ opponents (lastLeaf h) k := hs.sub hjR
    have hjNe : j ≠ lastLeaf h := opponent_ne_self hjOpp
    have hlow : (flags s j).val ≤ k.val := flag_le_level_of_opponent hh hs hjOpp
    have hsample : sample j k (flags s j) L = insert j L := by
      simp [sample, hlow]
    have herase_empty : R.erase j = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hjR, hcard]
    have hcov : opponents (lastLeaf h) k ⊆ insert j L := by
      intro x hx
      rcases Finset.mem_union.mp (hs.cover hx) with hxR | hxL
      · by_cases hxj : x = j
        · subst x
          exact Finset.mem_insert_self j L
        · have hxErase : x ∈ R.erase j := Finset.mem_erase.mpr ⟨hxj, hxR⟩
          rw [herase_empty] at hxErase
          simp at hxErase
      · exact Finset.mem_insert_of_mem hxL
    have hafter : afterRead (lastLeaf h) k (R.erase j) (sample j k (flags s j) L) =
        next h (k.val + 1) := by
      rw [hsample, herase_empty]
      simp [afterRead, hcov]
    let t : Config (cyclicUsers h) :=
      (⟨Function.update s.1.proc (lastLeaf h) (next h (k.val + 1)), s.1.heap⟩, s.2)
    have hstep := step_readFlag hjNe hs.pc_last hjR hjOpp hafter
    refine ⟨[(⟨lastLeaf h, .access (Register.flag j) (.readFlag k j hjNe)⟩, t)], t,
      LegalFrag.single hstep, ?_, ?_⟩
    · intro e he
      simp at he
      subst he
      exact hs.user_zero
    · exact ⟨(Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs.pc_zero,
        Function.update_self .., hs.flag_zero, hs.flag_other, hs.user_zero, hs.user_last⟩
  | succ n ih =>
    intro R L s hcard hs
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hjR⟩ := hne
    have hjOpp : j ∈ opponents (lastLeaf h) k := hs.sub hjR
    have hjNe : j ≠ lastLeaf h := opponent_ne_self hjOpp
    have hlow : (flags s j).val ≤ k.val := flag_le_level_of_opponent hh hs hjOpp
    have hsample : sample j k (flags s j) L = insert j L := by
      simp [sample, hlow]
    have hcard' : (R.erase j).card = n + 1 := by
      rw [Finset.card_erase_of_mem hjR, hcard]
      omega
    have herase_ne : R.erase j ≠ ∅ := by
      intro h0
      rw [h0, Finset.card_empty] at hcard'
      omega
    have hafter : afterRead (lastLeaf h) k (R.erase j) (sample j k (flags s j) L) =
        .round k (.scan (R.erase j) (insert j L)) := by
      rw [hsample]
      simp [afterRead, herase_ne]
    let s1 : Config (cyclicUsers h) :=
      (⟨Function.update s.1.proc (lastLeaf h) (PC.round k (.scan (R.erase j) (insert j L))),
        s.1.heap⟩, s.2)
    have hstep := step_readFlag hjNe hs.pc_last hjR hjOpp hafter
    have hs1 : InScan hh k (R.erase j) (insert j L) s1 := by
      refine ⟨(Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs.pc_zero,
        Function.update_self .., hs.flag_zero, hs.flag_other, hs.user_zero, hs.user_last,
        (Finset.erase_subset j R).trans hs.sub, ?_⟩
      intro x hx
      rcases Finset.mem_union.mp (hs.cover hx) with hxR | hxL
      · by_cases hxj : x = j
        · subst x
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self j L))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hxj, hxR⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hxL))
    obtain ⟨xs2, t, hfrag2, htry2, ht⟩ := ih (R.erase j) (insert j L) s1 hcard' hs1
    refine ⟨[(⟨lastLeaf h, .access (Register.flag j) (.readFlag k j hjNe)⟩, s1)] ++ xs2, t,
      (LegalFrag.single hstep).append hfrag2, ?_, ht⟩
    intro e he
    rcases List.mem_append.mp he with he1 | he2
    · simp at he1
      subst he1
      exact hs.user_zero
    · exact htry2 e he2

/-- Complete a single tournament round `k` for `lastLeaf h`: `setFlag`, `setTurn`,
and a full flag scan of all level-`k` opponents. -/
private theorem do_round {h : Nat} (hh : 2 ≤ h) (k : Level h)
    {s : Config (cyclicUsers h)} (hs : AtLevel hh k.val s) :
    ∃ (xs : List (Label (signature h) × Config (cyclicUsers h))) (t : Config (cyclicUsers h)),
      LegalFrag (closed (machine h) (cyclicUsers h)) s xs t ∧
      (∀ e ∈ xs, e.2.2 (zeroLeaf h) = .trying) ∧
      AtLevel hh (k.val + 1) t := by
  have hpc0 : localPC s (lastLeaf h) = .round k .setFlag :=
    hs.pc_last.trans (next_lt_eq k)
  let s1 : Config (cyclicUsers h) :=
    (⟨Function.update s.1.proc (lastLeaf h) (PC.round k .setTurn),
      Function.update s.1.heap (Register.flag (lastLeaf h)) k.succ⟩, s.2)
  have step1 := step_setFlag hpc0
  have hpc1 : localPC s1 (lastLeaf h) = .round k .setTurn := Function.update_self ..
  let s2 : Config (cyclicUsers h) :=
    (⟨Function.update s1.1.proc (lastLeaf h) (PC.round k (.scan (opponents (lastLeaf h) k) ∅)),
      Function.update s1.1.heap (Register.turn (comp (lastLeaf h) k)) (role (lastLeaf h) k)⟩, s1.2)
  have step2 := step_setTurn hpc1
  have hs2 : InScan hh k (opponents (lastLeaf h) k) ∅ s2 := by
    refine ⟨?_, Function.update_self .., ?_, ?_, hs.user_zero, hs.user_last,
      Finset.Subset.refl _, ?_⟩
    · exact (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans
        ((Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs.pc_zero)
    · have hnt : (Register.flag (zeroLeaf h) : Register h) ≠
          Register.turn (comp (lastLeaf h) k) := by intro heq; cases heq
      exact (Function.update_of_ne hnt (role (lastLeaf h) k) s1.1.heap).trans
        ((Function.update_of_ne (flag_zeroLeaf_ne_lastLeaf hh) k.succ s.1.heap).trans
          hs.flag_zero)
    · intro j hj0 hjLast
      have hnt : (Register.flag j : Register h) ≠
          Register.turn (comp (lastLeaf h) k) := by intro heq; cases heq
      have hnf : (Register.flag j : Register h) ≠ Register.flag (lastLeaf h) :=
        fun heq => hjLast (by cases heq; rfl)
      exact (Function.update_of_ne hnt (role (lastLeaf h) k) s1.1.heap).trans
        ((Function.update_of_ne hnf k.succ s.1.heap).trans (hs.flag_other j hj0 hjLast))
    · intro x hx
      exact Finset.mem_union.mpr (Or.inl hx)
  have hpos : 0 < (opponents (lastLeaf h) k).card :=
    Finset.card_pos.mpr (opponents_nonempty (lastLeaf h) k)
  let n := (opponents (lastLeaf h) k).card - 1
  have hcard : (opponents (lastLeaf h) k).card = n + 1 := by omega
  obtain ⟨xs_scan, t, hfrag_scan, htry_scan, ht⟩ :=
    scan_opponents hh k n (opponents (lastLeaf h) k) ∅ s2 hcard hs2
  let e1 : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .access (Register.flag (lastLeaf h)) (.setFlag k)⟩, s1)
  let e2 : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .access (Register.turn (comp (lastLeaf h) k)) (.setTurn k)⟩, s2)
  refine ⟨([e1] ++ [e2]) ++ xs_scan, t,
    ((LegalFrag.single step1).append (LegalFrag.single step2)).append hfrag_scan, ?_, ht⟩
  intro e he
  rcases List.mem_append.mp he with he12 | heScan
  · rcases List.mem_append.mp he12 with he1 | he2
    · simp at he1; subst he1; exact hs.user_zero
    · simp at he2; subst he2; exact hs.user_zero
  · exact htry_scan e heScan

/-- Climb the remaining `d` tournament levels from level `l` up to `h = l + d`. -/
private theorem climb_levels {h : Nat} (hh : 2 ≤ h) :
    ∀ (d l : Nat), l + d = h → ∀ (s : Config (cyclicUsers h)), AtLevel hh l s →
      ∃ (xs : List (Label (signature h) × Config (cyclicUsers h))) (t : Config (cyclicUsers h)),
        LegalFrag (closed (machine h) (cyclicUsers h)) s xs t ∧
        (∀ e ∈ xs, e.2.2 (zeroLeaf h) = .trying) ∧
        AtLevel hh h t := by
  intro d
  induction d with
  | zero =>
    intro l hl s hs
    have hle : l = h := by omega
    subst hle
    exact ⟨[], s, LegalFrag.nil _ s, by simp, hs⟩
  | succ d ih =>
    intro l hld s hs
    let k : Level h := ⟨l, by omega⟩
    obtain ⟨xs1, s1, hfrag1, htry1, hs1⟩ := do_round hh k hs
    obtain ⟨xs2, t, hfrag2, htry2, ht⟩ := ih (l + 1) (by omega) s1 hs1
    refine ⟨xs1 ++ xs2, t, hfrag1.append hfrag2, ?_, ht⟩
    intro e he
    rcases List.mem_append.mp he with he1 | he2
    · exact htry1 e he1
    · exact htry2 e he2

/-- One complete solo critical-section cycle by `lastLeaf h` starting from any
state satisfying `CycleInvariant`: try, climb all `h` levels, grant, release,
reset flag to `0`, and done. Restores `CycleInvariant` (modulo turns) while
keeping `zeroLeaf h` in `.trying` throughout and recording a `.grant` position. -/
theorem solo_cycle {h : Nat} (hh : 2 ≤ h) {s : Config (cyclicUsers h)}
    (hs : CycleInvariant hh s) :
    ∃ (xs : List (Label (signature h) × Config (cyclicUsers h))) (t : Config (cyclicUsers h))
      (g : Nat),
      LegalFrag (closed (machine h) (cyclicUsers h)) s xs t ∧
      CycleInvariant hh t ∧
      (∀ e ∈ xs, e.2.2 (zeroLeaf h) = .trying) ∧
      g < xs.length ∧
      ∃ u, xs[g]? = some (⟨lastLeaf h, .port .output .grant⟩, u) := by
  -- 1. Try entry by lastLeaf.
  let s_try : Config (cyclicUsers h) :=
    (⟨Function.update s.1.proc (lastLeaf h) (next h 0), s.1.heap⟩,
      Function.update s.2 (lastLeaf h) Region.trying)
  have step_try := step_tryEntry (s := s) (i := lastLeaf h) hs.user_last
  have hs_try_zero : s_try.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs.user_zero
  have hs_try : AtLevel hh 0 s_try :=
    ⟨(Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs.pc_zero,
      Function.update_self .., hs.flag_zero, fun j hj0 _ => hs.flag_other j hj0,
      hs_try_zero, Function.update_self ..⟩
  -- 2. Climb all h tournament levels to .grant.
  obtain ⟨xs_climb, s_grant, hfrag_climb, htry_climb, hs_grant⟩ :=
    climb_levels hh h 0 (Nat.zero_add h) s_try hs_try
  have hpc_grant : localPC s_grant (lastLeaf h) = .grant :=
    hs_grant.pc_last.trans (next_top_eq h)
  -- 3. Grant, release, reset, done.
  let s_crit : Config (cyclicUsers h) :=
    (⟨Function.update s_grant.1.proc (lastLeaf h) PC.critical, s_grant.1.heap⟩,
      Function.update s_grant.2 (lastLeaf h) Region.critical)
  have step_g := step_grant hpc_grant
  have hcrit_last : s_crit.2 (lastLeaf h) = .critical := Function.update_self ..
  let s_exit : Config (cyclicUsers h) :=
    (⟨Function.update s_crit.1.proc (lastLeaf h) PC.reset, s_crit.1.heap⟩,
      Function.update s_crit.2 (lastLeaf h) Region.exit)
  have step_rel := step_release hcrit_last
  have hpc_reset : localPC s_exit (lastLeaf h) = .reset := Function.update_self ..
  let s_done : Config (cyclicUsers h) :=
    (⟨Function.update s_exit.1.proc (lastLeaf h) PC.done,
      Function.update s_exit.1.heap (Register.flag (lastLeaf h)) (0 : Fin (h + 1))⟩, s_exit.2)
  have step_rst := step_reset hpc_reset
  have hpc_done : localPC s_done (lastLeaf h) = .done := Function.update_self ..
  let s_end : Config (cyclicUsers h) :=
    (⟨Function.update s_done.1.proc (lastLeaf h) PC.rem, s_done.1.heap⟩,
      Function.update s_done.2 (lastLeaf h) Region.remainder)
  have step_d := step_done hpc_done
  -- Assemble pre-grant and post-grant fragments.
  let e_try : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .input .tryEntry⟩, s_try)
  let e_grant : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .output .grant⟩, s_crit)
  let e_rel : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .input .release⟩, s_exit)
  let e_rst : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .access (Register.flag (lastLeaf h)) .reset⟩, s_done)
  let e_done : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .output .done⟩, s_end)
  let xs_pre := [e_try] ++ xs_climb
  let xs_post := ([e_grant] ++ [e_rel]) ++ ([e_rst] ++ [e_done])
  have hfrag_pre : LegalFrag (closed (machine h) (cyclicUsers h)) s xs_pre s_grant :=
    (LegalFrag.single step_try).append hfrag_climb
  have hfrag_post : LegalFrag (closed (machine h) (cyclicUsers h)) s_grant xs_post s_end :=
    ((LegalFrag.single step_g).append (LegalFrag.single step_rel)).append
      ((LegalFrag.single step_rst).append (LegalFrag.single step_d))
  -- Check zeroLeaf remains in .trying at every poststate of xs_post.
  have hzero_crit : s_crit.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs_grant.user_zero
  have hzero_exit : s_exit.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hzero_crit
  have hzero_end : s_end.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hzero_exit
  -- Restore CycleInvariant at s_end.
  have hs_end : CycleInvariant hh s_end := by
    refine ⟨?_, Function.update_self .., ?_, ?_, hzero_end, Function.update_self ..⟩
    · exact (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans
        ((Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans
          ((Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans
            ((Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs_grant.pc_zero)))
    · exact (Function.update_of_ne (flag_zeroLeaf_ne_lastLeaf hh) ..).trans hs_grant.flag_zero
    · intro j hj0
      by_cases hjLast : j = lastLeaf h
      · subst hjLast
        exact Function.update_self ..
      · have hreg : (Register.flag j : Register h) ≠ Register.flag (lastLeaf h) :=
          fun heq => hjLast (by cases heq; rfl)
        exact (Function.update_of_ne hreg ..).trans (hs_grant.flag_other j hj0 hjLast)
  refine ⟨xs_pre ++ xs_post, s_end, xs_pre.length, hfrag_pre.append hfrag_post, hs_end,
    ?_, ?_, s_crit, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hpre | hpost
    · rcases List.mem_append.mp hpre with h1 | h2
      · simp at h1; subst h1; exact hs_try_zero
      · exact htry_climb e h2
    · simp only [xs_post, List.mem_append, List.mem_singleton] at hpost
      rcases hpost with (rfl | rfl) | (rfl | rfl)
      · exact hzero_crit
      · exact hzero_exit
      · exact hzero_exit
      · exact hzero_end
  · calc
      xs_pre.length < xs_pre.length + xs_post.length :=
        Nat.lt_add_of_pos_right (show 0 < 4 from by decide)
      _ = (xs_pre ++ xs_post).length := (List.length_append ..).symm
  · change (xs_pre ++ xs_post)[xs_pre.length + 0]? = some e_grant
    rw [getElem?_append_add]
    rfl

/-- Iterating `n` solo cycles of `lastLeaf h` from any `CycleInvariant` state
produces a legal fragment with `n` injectively indexed `.grant` positions while
keeping `zeroLeaf h` in `.trying` throughout. -/
theorem iterated_cycles {h : Nat} (hh : 2 ≤ h) :
    ∀ (n : Nat) {s : Config (cyclicUsers h)}, CycleInvariant hh s →
      ∃ (xs : List (Label (signature h) × Config (cyclicUsers h))) (t : Config (cyclicUsers h))
        (pos : Fin n → Nat),
        LegalFrag (closed (machine h) (cyclicUsers h)) s xs t ∧
        CycleInvariant hh t ∧
        (∀ e ∈ xs, e.2.2 (zeroLeaf h) = .trying) ∧
        Function.Injective pos ∧
        ∀ a : Fin n, pos a < xs.length ∧
          ∃ u, xs[pos a]? = some (⟨lastLeaf h, .port .output .grant⟩, u) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    refine ⟨[], s, Fin.elim0, LegalFrag.nil _ s, hs, by simp, ?_, ?_⟩
    · intro a
      exact Fin.elim0 a
    · intro a
      exact Fin.elim0 a
  | succ n ih =>
    intro s hs
    obtain ⟨xs1, u, pos1, hfrag1, hu, htry1, hinj1, hpos1⟩ := ih hs
    obtain ⟨cyc, t, g, hfrag2, ht, htry2, hg_lt, u_grant, hgrant⟩ := solo_cycle hh hu
    let pos : Fin (n + 1) → Nat := fun a =>
      if ha : a.val < n then pos1 ⟨a.val, ha⟩ else xs1.length + g
    refine ⟨xs1 ++ cyc, t, pos, hfrag1.append hfrag2, ht, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact htry1 e h1
      · exact htry2 e h2
    · intro a b hab
      dsimp only [pos] at hab
      by_cases ha : a.val < n <;> by_cases hb : b.val < n
      · simp only [dite_eq_left ha, dite_eq_left hb] at hab
        have hfin := hinj1 hab
        exact Fin.ext (congrArg (Fin.val (n := n)) hfin)
      · simp only [dite_eq_left ha, dite_eq_right hb] at hab
        have hlt := (hpos1 ⟨a.val, ha⟩).1
        omega
      · simp only [dite_eq_right ha, dite_eq_left hb] at hab
        have hlt := (hpos1 ⟨b.val, hb⟩).1
        omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    · intro a
      dsimp only [pos]
      by_cases ha : a.val < n
      · simp only [dite_eq_left ha]
        obtain ⟨hlt, v, hv⟩ := hpos1 ⟨a.val, ha⟩
        refine ⟨by rw [List.length_append]; omega, v, ?_⟩
        rw [getElem?_append_lt xs1 cyc hlt]
        exact hv
      · simp only [dite_eq_right ha]
        refine ⟨by rw [List.length_append]; omega, u_grant, ?_⟩
        rw [getElem?_append_add xs1 cyc g]
        exact hgrant

/-! ### Trace accounting, unbounded bypass witness, and `not_boundedBypass` -/

private theorem at_zeroLeaf_trying_succ {h : Nat} {s0 : Config (cyclicUsers h)}
    {e0 : Label (signature h) × Config (cyclicUsers h)}
    {rest : List (Label (signature h) × Config (cyclicUsers h))}
    (hall : ∀ e ∈ e0 :: rest, e.2.2 (zeroLeaf h) = .trying) :
    ∀ n, At (Path.ofList s0 (e0 :: rest)) (n + 1) (zeroLeaf h) = .trying
  | 0 => hall e0 (by simp)
  | n + 1 => by
    rw [At, Path.stateAt]
    cases he : (Path.ofList s0 (e0 :: rest)).events.get? (n + 1) with
    | none => exact at_zeroLeaf_trying_succ hall n
    | some e => exact hall e (List.mem_of_getElem? he)

/-- Finite-list witness for unbounded bypass at any height `h ≥ 2` and bound `k`:
exhibits an explicit finite event list `xs` whose `Path.ofList (initState h) xs`
is a legal initialized execution of `closed (machine h) (cyclicUsers h)`, has a
`TryingStep` by `zeroLeaf h` at index `1`, and has `k + 1` injectively indexed
positions in `bypasses _ 1 (zeroLeaf h) (lastLeaf h)`, witnessing
`(k : ENat) < (bypasses _ 1 (zeroLeaf h) (lastLeaf h)).encard`. -/
theorem bypass_witness_finite {h : Nat} (hh : 2 ≤ h) (k : Nat) :
    ∃ (xs : List (Label (signature h) × Config (cyclicUsers h)))
      (pos : Fin (k + 1) → Nat),
      let r := Path.ofList (initState h) xs
      r.IsExecution (closed (machine h) (cyclicUsers h)) ∧
      TryingStep r 1 (zeroLeaf h) ∧
      Function.Injective pos ∧
      (∀ a : Fin (k + 1), pos a ∈ bypasses r 1 (zeroLeaf h) (lastLeaf h)) ∧
      ((k : Nat) : ENat) < (bypasses r 1 (zeroLeaf h) (lastLeaf h)).encard := by
  obtain ⟨e0, e1, hpre_frag, he0_try, he1_try, he1_own, hs2⟩ := prefix_zero_suspended hh
  obtain ⟨xs_cyc, _, pos0, hcyc_frag, _, hcyc_try, hinj0, hpos0⟩ :=
    iterated_cycles hh (k + 1) hs2
  let xs := [e0, e1] ++ xs_cyc
  let r := Path.ofList (initState h) xs
  let pos : Fin (k + 1) → Nat := fun a => 2 + pos0 a
  have hlegal : r.Legal (closed (machine h) (cyclicUsers h)) :=
    (hpre_frag.append hcyc_frag).1
  have hall_try : ∀ e ∈ e0 :: (e1 :: xs_cyc), e.2.2 (zeroLeaf h) = .trying := by
    intro e he
    have he' : e ∈ [e0, e1] ++ xs_cyc := he
    rcases List.mem_append.mp he' with hpre | hcyc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl
      · exact he0_try
      · exact he1_try
    · exact hcyc_try e hcyc
  have hat_pos : ∀ m, 1 ≤ m → At r m (zeroLeaf h) = .trying := by
    intro m hm
    cases m with
    | zero => omega
    | succ n => exact at_zeroLeaf_trying_succ hall_try n
  have htry : TryingStep r 1 (zeroLeaf h) :=
    ⟨hat_pos 1 (Nat.le_refl 1), e1.1, e1.2, rfl, he1_own⟩
  have hinj : Function.Injective pos := fun a b hab =>
    hinj0 (by dsimp only [pos] at hab; omega)
  have hmem : ∀ a : Fin (k + 1), pos a ∈ bypasses r 1 (zeroLeaf h) (lastLeaf h) := by
    intro a
    obtain ⟨_, u, hu⟩ := hpos0 a
    refine ⟨by dsimp only [pos]; omega, fun m hm _ => hat_pos m (by omega), u, ?_⟩
    change ([e0, e1] ++ xs_cyc)[[e0, e1].length + pos0 a]? = _
    rw [getElem?_append_add [e0, e1] xs_cyc (pos0 a)]
    exact hu
  let W : Finset Nat := Finset.univ.image pos
  have hWcard : W.card = k + 1 := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hWsub : (W : Set Nat) ⊆ bypasses r 1 (zeroLeaf h) (lastLeaf h) := by
    intro l hl
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl) with ⟨a, _, rfl⟩
    exact hmem a
  have hmono : (W : Set Nat).encard ≤ (bypasses r 1 (zeroLeaf h) (lastLeaf h)).encard :=
    Set.encard_mono hWsub
  rw [Set.encard_coe_eq_coe_finsetCard, hWcard] at hmono
  have hlt : ((k : Nat) : ENat) < ((k + 1 : Nat) : ENat) := by
    exact_mod_cast Nat.lt_succ_self k
  have hgt : ((k : Nat) : ENat) < (bypasses r 1 (zeroLeaf h) (lastLeaf h)).encard :=
    lt_of_lt_of_le hlt hmono
  exact ⟨xs, pos, ⟨initState_initial h, hlegal⟩, htry, hinj, hmem, hgt⟩

/-- Path-level unbounded-bypass witness for every height `h ≥ 2` and bound `k`:
there is a legal finite execution prefix with a `TryingStep` by `zeroLeaf h`
whose `bypasses` set for `lastLeaf h` has extended cardinality strictly greater
than `k`. -/
theorem bypass_witness {h : Nat} (hh : 2 ≤ h) (k : Nat) :
    ∃ (r : Path (Config (cyclicUsers h)) (Label (signature h)))
      (xs : List (Label (signature h) × Config (cyclicUsers h))),
      r.IsExecution (closed (machine h) (cyclicUsers h)) ∧
      r.events = Word.ofList xs ∧
      TryingStep r 1 (zeroLeaf h) ∧
      ((k : Nat) : ENat) < (bypasses r 1 (zeroLeaf h) (lastLeaf h)).encard := by
  obtain ⟨xs, _, hrun, htry, _, _, hgt⟩ := bypass_witness_finite hh k
  exact ⟨Path.ofList (initState h) xs, xs, hrun, rfl, htry, hgt⟩

/-- Lynch §10.5.3, pp. 293–294: for every tournament height `h ≥ 2` (at least
four leaves) and every finite bound `k`, the split-register tournament
algorithm with cyclic region users fails `BoundedBypass k`. Compatible with
lockout freedom because every counterexample is a finite prefix. -/
theorem not_boundedBypass {h : Nat} (hh : 2 ≤ h) (k : Nat) :
    ¬ BoundedBypass (machine h) (cyclicUsers h) k := by
  intro hbound
  obtain ⟨r, _, hrun, _, htry, hgt⟩ := bypass_witness hh k
  have hle := hbound r hrun 1 (zeroLeaf h) htry (lastLeaf h) (lastLeaf_ne_zeroLeaf hh)
  exact lt_irrefl ((k : Nat) : ENat) (lt_of_lt_of_le hgt hle)

/-! ### Four-leaf (`h = 2`) specialization check -/

/-- Concrete four-leaf check: `zeroLeaf 2 = 0` and `lastLeaf 2 = 3`. -/
theorem four_leaves_endpoints :
    zeroLeaf 2 = (0 : Leaf 2) ∧ lastLeaf 2 = (3 : Leaf 2) := by
  decide

/-- Concrete four-leaf (`h = 2`) witness specialization: leaf `3` bypasses leaf
`0` strictly more than `k` times on a finite legal execution prefix. -/
theorem bypass_witness_four_leaves (k : Nat) :
    ∃ (r : Path (Config (cyclicUsers 2)) (Label (signature 2)))
      (xs : List (Label (signature 2) × Config (cyclicUsers 2))),
      r.IsExecution (closed (machine 2) (cyclicUsers 2)) ∧
      r.events = Word.ofList xs ∧
      TryingStep r 1 (0 : Leaf 2) ∧
      ((k : Nat) : ENat) < (bypasses r 1 (0 : Leaf 2) (3 : Leaf 2)).encard := by
  simpa only [four_leaves_endpoints.1, four_leaves_endpoints.2] using
    bypass_witness (h := 2) (Nat.le_refl 2) k

/-- Concrete four-leaf (`h = 2`) specialization of unbounded bypass. -/
theorem not_boundedBypass_four_leaves (k : Nat) :
    ¬ BoundedBypass (machine 2) (cyclicUsers 2) k :=
  not_boundedBypass (h := 2) (Nat.le_refl 2) k

end DistributedAlgorithms.MutualExclusion.Tournament

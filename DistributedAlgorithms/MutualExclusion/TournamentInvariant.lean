import DistributedAlgorithms.MutualExclusion.TournamentLevels

/-! Simultaneous invariant for all levels. Child uniqueness is obtained by
induction on tree height within the pre-state, so a same-side turn writer
cannot invalidate another scanner's observations. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA
variable {h : Nat} {U : Collection (signature h)}

def view (s : Config U) (k : Level h) (i : Leaf h) := status k (localPC s i)
def Winner (s : Config U) (k : Level h) (i : Leaf h) := view s k i = .won
def Competitor (s : Config U) (k : Level h) (i : Leaf h) := ActiveAt (view s k i)

def History (k : Level h) (v : Leaf h → Status h) (o : Leaf h → Fin 2) :=
  ∀ a b, b ∈ opponents a k → Protected (v a) b → ActiveAt (v b) → o a ≠ role a k

/-- This includes a child winner paused between the flag and turn writes. -/
def SideUnique (k : Level h) (v : Leaf h → Status h) :=
  ∀ a b, comp a k = comp b k → role a k = role b k →
    v a ≠ .outside → v b ≠ .outside → a = b

theorem History.step {k : Level h} {v w o u i p q}
    (old : History k v o) (side : SideUnique k v) (mv : Projected i k v o p q u)
    (pre : v i = p) (post : w i = q) (frame : ∀ j, j ≠ i → w j = v j) :
    History k w u := by
  intro a b opp seen active mine
  obtain ⟨same,opposite⟩ := mem_opponents.mp opp
  have diff : b ≠ a := fun eq => opposite (congrArg (fun j => role j k) eq)
  cases mv with
  | localMove noEntry history =>
    by_cases ai : a = i
    · subst a
      rw [frame b diff] at active
      rw [post] at seen
      exact old i b opp (pre ▸ history mine b opp active seen) active mine
    · rw [frame a ai] at seen
      apply old a b opp seen _ mine
      by_cases bi : b = i
      · subst b; rw [post] at active; exact pre ▸ noEntry active
      · rwa [← frame b bi]
  | claim =>
    by_cases node : comp a k = comp i k
    · simp only [node,ite_true] at mine
      have ai : a = i := by
        by_contra ne
        rw [frame a ne] at seen
        exact ne (side a i node mine.symm (protected_present seen) (by rw [pre]; simp))
      subst a
      rw [post] at seen
      exact Finset.notMem_empty b seen
    · simp only [node,ite_false] at mine
      have ai : a ≠ i := fun eq => node (eq ▸ rfl)
      have bi : b ≠ i := fun eq => node (same.symm.trans (congrArg (fun j => comp j k) eq))
      exact old a b opp (frame a ai ▸ seen) (frame b bi ▸ active) mine

theorem present_won_below {k l : Level h} (lt : k < l) {p : PC h}
    (present : status l p ≠ .outside) : status k p = .won := by
  cases p with
  | round r phase =>
    have le : l ≤ r := by
      by_contra! neg
      exact present (by simp [status,focus,not_lt.mpr neg.le,ne_of_gt neg])
    simp [status,focus,lt_of_lt_of_le lt le]
  | rem | done => exact (present rfl).elim
  | _ => rfl

/-- Opposite winners would force the binary turn to differ from both bits. -/
private theorem unique_of_side (s : Config U) (k : Level h)
    (guard : History k (view s k) (fun i => turns s (comp i k))) (side : SideUnique k (view s k))
    {a b} (same : comp a k = comp b k) (wa : Winner s k a) (wb : Winner s k b) : a = b := by
  by_cases eq : role a k = role b k
  · exact side a b same eq (wa ▸ by simp) (wb ▸ by simp)
  · have ga := guard a b (mem_opponents.mpr ⟨same.symm,Ne.symm eq⟩)
      (wa ▸ (show Protected (.won : Status h) b from trivial))
      (wb ▸ (show ActiveAt (.won : Status h) from trivial))
    have gb := guard b a (mem_opponents.mpr ⟨same,eq⟩)
      (wb ▸ (show Protected (.won : Status h) a from trivial))
      (wa ▸ (show ActiveAt (.won : Status h) from trivial))
    change turns s (comp b k) ≠ role b k at gb
    change turns s (comp a k) ≠ role a k at ga
    rw [← same] at gb
    simp only [Fin.ext_iff] at ga gb eq
    have := (role a k).isLt
    have := (role b k).isLt
    have := (turns s (comp a k)).isLt
    omega

/-- Equal roles in one node identify a single leaf at printed level one.
Above it, both present processes must have won in the same child node. -/
theorem side_unique_of_history (s : Config U)
    (guards : ∀ k, History k (view s k) (fun i => turns s (comp i k))) (k : Level h) :
    SideUnique k (view s k) := by
  obtain ⟨r,bound⟩ := k
  induction r with
  | zero =>
    intro a b same bit _ _
    exact Fin.ext (by simpa [childPrefix] using same_child same bit)
  | succ r ih =>
    let prev : Level h := ⟨r,by omega⟩
    let curr : Level h := ⟨r+1,bound⟩
    have lt : prev < curr := Nat.lt_succ_self _
    intro a b same bit pa pb
    have child := same_child same bit
    have addr : comp a prev = comp b prev := by
      unfold comp
      congr 2
      simpa only [childPrefix,Nat.div_div_eq_div_mul,← Nat.pow_succ,prev,curr] using child
    exact unique_of_side s prev (guards prev) (ih prev.isLt) addr
      (present_won_below lt pa) (present_won_below lt pb)

/-- A flag pass has a fresh opponent available. Each saved low observation
belongs to this competition and has been removed from the unread set. -/
def ScanOK (i : Leaf h) : PC h → Prop
  | .round k (.scan R L) => R.Nonempty ∧ R ⊆ opponents i k ∧ ∀ j ∈ L, j ∈ opponents i k ∧ j ∉ R
  | _ => True

private theorem scan_next (i : Leaf h) (l) : ScanOK i (next h l) := by
  unfold next; split <;> trivial

theorem Move.scanOK {i : Leaf h} {p q o f u} (mv : Move i o f p q u) (ok : ScanOK i p) :
    ScanOK i q := by
  cases mv with
  | idle => exact ok
  | request | pass => exact scan_next _ _
  | claim k | retry k =>
    exact ⟨opponents_nonempty i k,Finset.Subset.rfl,fun j hj => (Finset.notMem_empty j hj).elim⟩
  | read k R L j _ opp =>
    obtain ⟨_,subset,saved⟩ := ok
    unfold afterRead
    split
    · split
      · exact scan_next _ _
      · trivial
    · rename_i more
      refine ⟨Finset.nonempty_iff_ne_empty.mpr more,(Finset.erase_subset _ _).trans subset,?_⟩
      intro b mem
      have old (hb : b ∈ L) : b ∈ opponents i k ∧ b ∉ R.erase j :=
        ⟨(saved b hb).1,fun he => (saved b hb).2 (Finset.mem_of_mem_erase he)⟩
      unfold sample at mem
      split at mem
      · rcases Finset.mem_insert.mp mem with rfl | hb
        · exact ⟨opp,Finset.notMem_erase _ _⟩
        · exact old hb
      · exact old mem
  | _ => trivial

structure Invariant (s : Config U) : Prop where
  aligned : Aligned s
  scan : ∀ i, ScanOK i (localPC s i)
  history : ∀ k, History k (view s k) (fun i => turns s (comp i k))

theorem invariant_initial {s : Config U} (init : (closed (machine h) U).initial s) :
    Invariant s := by
  have rem (i) : localPC s i = .rem := init.1.1 i
  constructor
  · intro i; rw [rem]; exact ⟨init.1.2 (.flag i),U.remainder (init.2 i)⟩
  · intro i; rw [rem]; trivial
  · intro k a b _ seen
    simp [view,rem,status,Protected] at seen

theorem invariant_step {s t : Config U} {a} (inv : Invariant s)
    (st : (closed (machine h) U).step s a t) : Invariant t := by
  obtain ⟨i,op⟩ := a
  obtain ⟨mv,aligned⟩ := simulate_step inv.aligned st
  have scan (j) : ScanOK j (localPC t j) := by
    by_cases eq : j = i
    · subst j; exact mv.scanOK (inv.scan i)
    · rw [show localPC t j = localPC s j from st.1.2 j eq]; exact inv.scan j
  refine ⟨aligned,scan,fun k => ?_⟩
  exact (inv.history k).step (side_unique_of_history s inv.history k)
    (project_move mv k (localPC s) (fun j => (inv.aligned j).1)) rfl rfl
    (fun j ne => congrArg (status k) (st.1.2 j ne))

theorem reachable_invariant {s : Config U} (reach : Reachable (machine h) U s) : Invariant s := by
  obtain ⟨z,as,init,run⟩ := reach
  have lift {x y : Config U} {as} (seg : Execution (closed (machine h) U) x as y) :
      Invariant x → Invariant y := by
    induction seg with
    | nil => exact id
    | cons st _ ih => exact fun inv => ih (invariant_step inv st)
  exact lift run (invariant_initial init)

/-- Assertion 10.5.6, for every subtree rooted at printed level k+1. -/
theorem assertion_10_5_6 {s : Config U} (reach : Reachable (machine h) U s) {k a b}
    (same : comp a k = comp b k) (wa : Winner s k a) (wb : Winner s k b) : a = b := by
  have guard := (reachable_invariant reach).history
  exact unique_of_side s k (guard k) (side_unique_of_history s guard k) same wa wb

end DistributedAlgorithms.MutualExclusion.Tournament

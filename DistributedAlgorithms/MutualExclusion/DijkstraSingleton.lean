import DistributedAlgorithms.MutualExclusion.DijkstraProgress

/-! The scan at the literal singleton has no fresh register. The distinct
vacuous-loop convention completes it on the write of flag 2. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
open IOA
variable {n : Nat} {c : Convention} {r : Run n}

theorem finite_fair_iff {xs} (fin : r.events = Word.ofList xs) :
    Fair c r ↔ ∀ i, ¬ Enabled c (r.stateAt xs.length) i := by
  have emptyAt l (le : xs.length ≤ l) : r.events.get? l = none := by simp [fin,Word.ofList,le]
  have same l (le : xs.length ≤ l) : r.stateAt l = r.stateAt xs.length := by
    induction le with
    | refl => rfl
    | step le ih => simpa [Path.stateAt,emptyAt _ le] using ih
  constructor
  · intro fair i enabled
    obtain ⟨l,le,e,_,t,he⟩ := fair i xs.length (fun l le => same l le ▸ enabled)
    rw [emptyAt l le] at he
    contradiction
  · intro terminal i k continuous
    have en := continuous (max k xs.length) (le_max_left ..)
    rw [same _ (le_max_right ..)] at en
    exact (terminal i en).elim

private def alone (p : PC 1) : State 1 := ⟨0,fun _ => p⟩

def literalSingletonEvents : List (Label 1 × State 1) :=
  [((0,.input .tryEntry),alone (.set1 false)), ((0,.writeFlag .one),alone .testTurn),
   ((0,.readTurn),alone .set2), ((0,.writeFlag .two),alone (.check {0}))]

def literalSingleton : Run 1 := Path.ofList (initial 0) literalSingletonEvents

theorem literal_singleton_legal : Legal .literal literalSingleton := by
  refine ⟨⟨0,rfl⟩,?_⟩
  intro k a t he
  have mk {p q : PC 1} {e} (m : Move .literal 0 0 (fun _ => p.flag) p e q 0) :
      Step .literal (alone p) (0,e) (alone q) := ⟨m,fun j ne => (ne (Subsingleton.elim j 0)).elim⟩
  cases k with
  | zero => cases he; exact mk .request
  | succ k => cases k with
    | zero => cases he; exact mk (.raise false)
    | succ k => cases k with
      | zero => cases he; exact mk (.mine rfl)
      | succ k => cases k with
        | zero => cases he; exact mk .announce
        | succ k => simp [literalSingleton,Path.ofList,literalSingletonEvents,Word.ofList] at he

theorem literal_singleton_terminal (i : Fin 1) : ¬ Enabled .literal (literalSingleton.stateAt 4) i := by
  rintro ⟨e,t,own,m,_⟩
  change Move .literal i 0 _ (.check {0}) e _ _ at m
  generalize t.pc i = p at m
  generalize t.turn = o at m
  cases m <;> simp_all [Event.localTask,Subsingleton.elim (α := Fin 1) _ 0]

/-- Four actual events leave an outstanding request and a disabled process.
Every subsequent event position is absent. -/
theorem literal_singleton_counterexample :
    Legal .literal literalSingleton ∧ Fair .literal literalSingleton ∧
    Now literalSingleton 4 0 = .check {0} ∧ (Now literalSingleton 4 0).region = .trying ∧
    (∀ i, (Now literalSingleton 4 i).region ≠ .critical) ∧
    ∀ l ≥ 4, ¬ Emits literalSingleton l .grant := by
  refine ⟨literal_singleton_legal,(finite_fair_iff (xs := literalSingletonEvents) rfl).2
    literal_singleton_terminal,rfl,rfl,fun _ => Region.noConfusion,?_⟩
  rintro l le ⟨i,t,he⟩
  have emptyAt : literalSingleton.events.get? l = none :=
    literalSingleton.events.none_of_le (i := 4) rfl le
  rw [emptyAt] at he
  contradiction

/-- For the pseudocode convention the singleton's global entry is its own. -/
theorem vacuous_singleton_entry {r : Run 1} (legal : Legal .vacuous r)
    (fair : Fair .vacuous r) {k} (h : (Now r k 0).region = .trying) :
    ∃ l ≥ k, Occurs r l 0 (.output .grant) := by
  have noHolder j : (Now r k j).region ≠ .critical := by
    rw [Subsingleton.elim j 0,h]; decide
  obtain ⟨l,le,j,act⟩ := entry_progress legal fair (.inr rfl) ⟨0,h⟩ noHolder
  exact ⟨l,le,Subsingleton.elim j 0 ▸ act⟩

end DistributedAlgorithms.MutualExclusion.Dijkstra

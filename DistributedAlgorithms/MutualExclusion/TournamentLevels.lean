import DistributedAlgorithms.MutualExclusion.TournamentSteps

/-! Project a real step to a fixed printed level. Publication reserves the
child's place, but competition begins only with the subsequent turn write. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

variable {h : Nat}

inductive Status (h : Nat) where
  | outside | pending | scanning (low : Finset (Leaf h)) | waiting | won
  deriving DecidableEq

def Phase.status : Phase h → Status h
  | .setFlag => .outside
  | .setTurn => .pending
  | .scan _ L => .scanning L
  | .testTurn => .waiting

def focus (k l : Level h) (here : Status h) : Status h :=
  if k < l then .won else if k = l then here else .outside

def status (k : Level h) : PC h → Status h
  | .rem | .done => .outside
  | .round l phase => focus k l phase.status
  | .grant | .critical | .reset => .won

def ActiveAt : Status h → Prop
  | .outside | .pending => False
  | _ => True

/-- A winner has completed the wait. A scanner remembers precisely the
opponents it has already read low in this pass. -/
def Protected : Status h → Leaf h → Prop
  | .won, _ => True
  | .scanning L, j => j ∈ L
  | _, _ => False

theorem protected_present {p : Status h} {j} (seen : Protected p j) : p ≠ .outside := by
  intro eq; subst p; exact seen

theorem protected_active {p : Status h} {j} (seen : Protected p j) : ActiveAt p := by
  cases p <;> trivial

theorem active_flag {k : Level h} {p : PC h} (active : ActiveAt (status k p)) :
    k.val < p.flag.val := by
  cases p with
  | round l a =>
    cases a <;> simp only [status,focus,Phase.status,PC.flag,Fin.val_castSucc,Fin.val_succ] at *
    all_goals split_ifs at active <;> first | exact active.elim | (subst_vars; simp only [Fin.lt_def] at *; omega)
  | rem | done => exact active.elim
  | _ => exact k.isLt

@[simp] theorem focus_self (k : Level h) (p : Status h) : focus k k p = p := by simp [focus]

private theorem focus_other {k l : Level h} (ne : k ≠ l) (a b : Status h) :
    focus k l a = focus k l b := by simp [focus,ne]

theorem status_next (k : Level h) {l : Nat} (bound : l ≤ h) :
    status k (next h l) = if k.val < l then .won else .outside := by
  unfold next
  split
  · simp [status,focus,Phase.status,Fin.lt_def]
  · have lt : k.val < l := by have := k.isLt; omega
    simp [lt,status]

theorem status_advance (k l : Level h) : status k (next h (l.val+1)) = focus k l .won := by
  rw [status_next k l.isLt]
  simp only [focus,Fin.lt_def,Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- At k, non-claim steps cannot introduce a competitor. While the turn
names the actor's side, each newly protected active opponent must already
have been protected. The two implications refer to the same pre-step vector. -/
inductive Projected (i : Leaf h) (k : Level h) (v : Leaf h → Status h)
    (o : Leaf h → Fin 2) : Status h → Status h → (Leaf h → Fin 2) → Prop where
  | localMove {p q} (noEntry : ActiveAt q → ActiveAt p)
      (history : o i = role i k → ∀ j ∈ opponents i k, ActiveAt (v j) →
        Protected q j → Protected p j) : Projected i k v o p q o
  | claim : Projected i k v o .pending (.scanning ∅)
      (fun j => if comp j k = comp i k then role i k else o j)

private theorem unchanged {i : Leaf h} {k v o} (p) : Projected i k v o p p o :=
  .localMove id fun _ _ _ _ => id

private theorem observe {i : Leaf h} {k : Level h} {v o} (R L : Finset (Leaf h))
    (j : Leaf h) (f : Fin (h+1)) (high : ActiveAt (v j) → k.val < f.val) :
    Projected i k v o (.scanning L)
      (status k (afterRead i k R (sample j k f L))) o := by
  have prior {b} (active : ActiveAt (v b)) (mem : b ∈ sample j k f L) : b ∈ L := by
    unfold sample at mem
    split at mem
    · rcases Finset.mem_insert.mp mem with rfl | old
      · have := high active; omega
      · exact old
    · exact mem
  unfold afterRead
  split
  · split
    · rename_i allLow
      rw [status_advance,focus_self]
      exact .localMove (fun _ => trivial) fun _ b opp act _ => prior act (allLow opp)
    · simp only [status,Phase.status,focus_self]
      exact .localMove (fun _ => trivial) fun _ _ _ _ seen => seen.elim
  · simp only [status,Phase.status,focus_self]
    exact .localMove (fun _ => trivial) fun _ _ _ act seen => prior act seen

theorem project_move {i : Leaf h} {o u f p q} (mv : Move i o f p q u) (k : Level h)
    (pcs : Leaf h → PC h) (flagOK : ∀ j, f j = (pcs j).flag) :
    Projected i k (fun j => status k (pcs j)) (fun j => o (comp j k))
      (status k p) (status k q) (fun j => u (comp j k)) := by
  cases mv with
  | idle | grant | release | done => exact unchanged _
  | reset => exact .localMove (fun a => a.elim) fun _ _ _ _ a => a.elim
  | request => rw [status_next k (Nat.zero_le h)]; simp only [Nat.not_lt_zero,ite_false]; exact unchanged _
  | publish l =>
    by_cases eq : k = l
    · subst l; simp only [status,focus_self,Phase.status]
      exact .localMove (fun a => a.elim) fun _ _ _ _ a => a.elim
    · simp only [status]; rw [focus_other eq Phase.setFlag.status Phase.setTurn.status]; exact unchanged _
  | claim l =>
    by_cases eq : k = l
    · subst l
      simp only [status,Phase.status,focus_self,Function.update_apply]
      exact .claim
    · have diff j : comp j k ≠ comp i l := fun bad => eq (congrArg Node.level bad)
      simp only [status,Function.update_of_ne (diff _)]
      rw [focus_other eq Phase.setTurn.status (Phase.scan (opponents i l) ∅).status]
      exact unchanged _
  | read l R L j _ _ =>
    by_cases eq : k = l
    · subst l
      simp only [status,Phase.status,focus_self]
      apply observe
      intro a; rw [flagOK]; exact active_flag a
    · unfold afterRead
      split
      · split
        · rw [status_advance, status, focus_other eq (Phase.scan R L).status .won]
          exact unchanged _
        · simp only [status]; rw [focus_other eq (Phase.scan R L).status Phase.testTurn.status]
          exact unchanged _
      · simp only [status]
        rw [focus_other eq (Phase.scan R L).status (.scanning (sample j l (f j) L))]
        exact unchanged _
  | retry l _ =>
    by_cases eq : k = l
    · subst l; simp only [status,Phase.status,focus_self]
      exact .localMove (fun _ => trivial) fun _ _ _ _ seen => (Finset.notMem_empty _ seen).elim
    · simp only [status]; rw [focus_other eq Phase.testTurn.status (Phase.scan (opponents i l) ∅).status]
      exact unchanged _
  | pass l other =>
    rw [status_advance]
    by_cases eq : k = l
    · subst l; simp only [status,Phase.status,focus_self]
      exact .localMove (fun _ => trivial) fun eq => (other eq).elim
    · simp only [status]; rw [focus_other eq Phase.testTurn.status .won]; exact unchanged _

end DistributedAlgorithms.MutualExclusion.Tournament

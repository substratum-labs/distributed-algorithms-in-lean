import DistributedAlgorithms.MutualExclusion.PetersonNPSteps

/-! Project one action onto a single level of the Peterson tournament. -/
namespace DistributedAlgorithms.MutualExclusion.PetersonNP

variable {m : Nat}

inductive Status (m : Nat) where
  | outside | scanning (seen : Finset (Id m)) | waiting | won
  deriving DecidableEq

/-- From level k, a process already above k is a winner, and one still
below k is outside. Only at the same level does its instruction matter. -/
def focus (k l : Level m) (here : Status m) : Status m :=
  if k < l then .won else if k = l then here else .outside

def status (k : Level m) : PC m → Status m
  | .rem | .leaveExit => .outside
  | .setFlag l | .setTurn l => focus k l .outside
  | .checkFlag l S => focus k l (.scanning S)
  | .checkTurn l => focus k l .waiting
  | .leaveTry | .critical | .reset => .won

@[simp] theorem focus_self (k : Level m) (s : Status m) : focus k k s = s := by
  simp [focus]

private theorem focus_other {k l : Level m} (ne : k ≠ l) (a b : Status m) :
    focus k l a = focus k l b := by simp [focus,ne]

@[simp] theorem status_advance (k l : Level m) : status k (advance l) = focus k l .won := by
  unfold advance
  split <;> simp only [status,focus] <;> split_ifs <;>
    first | rfl | (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at *; omega)

theorem competitor_flag {k : Level m} {p : PC m} (comp : status k p ≠ .outside) :
    k.val < p.flag.val := by
  cases p <;> simp only [PC.flag,status,focus,Fin.val_last,Fin.val_succ,Fin.val_castSucc] at *
  all_goals first | contradiction | exact k.isLt | split_ifs at comp <;>
    first | contradiction | (subst_vars; simp only [Fin.lt_def] at *; omega)

/-- One step in the single-level projection. `outside` on a low read is
justified below from the pre-read flag and flag alignment. -/
inductive LevelMove (i : Id m) (v : Id m → Status m) (o : Id m) :
    Status m → Status m → Id m → Prop where
  | idle a : LevelMove i v o a a o
  | claim : LevelMove i v o .outside (.scanning {i}) i
  | more S j (low : v j = .outside) :
      LevelMove i v o (.scanning S) (.scanning (insert j S)) o
  | last S j (low : v j = .outside) (full : insert j S = Finset.univ) :
      LevelMove i v o (.scanning S) .won o
  | busy S : LevelMove i v o (.scanning S) .waiting o
  | retry : LevelMove i v o .waiting (.scanning {i}) o
  | pass (other : o ≠ i) : LevelMove i v o .waiting .won o
  | depart : LevelMove i v o .won .outside o

theorem project_move {i : Id m} {o u : Turns m} {f : Id m → Fin (m+2)} {p q : PC m}
    (mv : Move i o f p q u) (k : Level m) (pcs : Id m → PC m)
    (flagsOK : ∀ j, f j = (pcs j).flag) :
    LevelMove i (fun j => status k (pcs j)) (o k) (status k p) (status k q) (u k) := by
  have low {j} (read : (f j).val ≤ k.val) : status k (pcs j) = .outside := by
    by_contra comp
    have high := competitor_flag comp
    rw [flagsOK] at read
    omega
  cases mv with
  | idle | raise | grant | release | done => exact .idle _
  | reset => exact .depart
  | request => simp [status,focus]; exact .idle _
  | claim l =>
    by_cases eq : k = l
    · subst l; simp [status]; exact .claim
    · simp only [status,Function.update_of_ne eq]
      rw [focus_other eq .outside (.scanning {i})]
      exact .idle _
  | more l S j fresh read partialScan =>
    by_cases eq : k = l
    · subst l; simpa only [status,focus_self] using
        (LevelMove.more (i := i) (o := o k) S j (low read))
    · simp only [status]; rw [focus_other eq (.scanning S) (.scanning (insert j S))]
      exact .idle _
  | last l S j fresh read full =>
    by_cases eq : k = l
    · subst l; rw [status_advance]; simp only [status,focus_self]
      exact .last S j (low read) full
    · rw [status_advance]; simp only [status]; rw [focus_other eq (.scanning S) .won]
      exact .idle _
  | busy l S j fresh high =>
    by_cases eq : k = l
    · subst l; simp only [status,focus_self]; exact .busy S
    · simp only [status]; rw [focus_other eq (.scanning S) .waiting]; exact .idle _
  | retry l mine =>
    by_cases eq : k = l
    · subst l; simp only [status,focus_self]; exact .retry
    · simp only [status]; rw [focus_other eq .waiting (.scanning {i})]; exact .idle _
  | pass l other =>
    by_cases eq : k = l
    · subst l; rw [status_advance]; simp only [status,focus_self]; exact .pass other
    · rw [status_advance]; simp only [status]; rw [focus_other eq .waiting .won]; exact .idle _

end DistributedAlgorithms.MutualExclusion.PetersonNP

import DistributedAlgorithms.MutualExclusion.PetersonNPLevels

/-! Lynch §10.5.2. Assertions about the turn owner at one level, maintained
together so that a reset can use the pre-state winner assertion. -/
namespace DistributedAlgorithms.MutualExclusion.PetersonNP

open IOA
variable {m : Nat} {U : Collection (signature m)}

/-- If j is a different competitor, the turn owner's location restricts j.
An owner outside the tournament, or one that already won, permits no such j. -/
def permits (p : Status m) (j : Id m) : Prop :=
  match p with
  | .outside | .won => False
  | .scanning S => j ∉ S
  | .waiting => True

def OwnerInvariant (v : Id m → Status m) (o : Id m) :=
  ∀ j, j ≠ o → v j ≠ .outside → permits (v o) j

theorem OwnerInvariant.step {v w : Id m → Status m} {o u i : Id m} {p q}
    (inv : OwnerInvariant v o) (mv : LevelMove i v o p q u)
    (before : v i = p) (after : w i = q) (frame : ∀ j, j ≠ i → w j = v j) :
    OwnerInvariant w u := by
  -- Without a turn write, a nonowner cannot become a new competitor.
  -- When the owner acts, check the change to its permitted peers.
  have stable {a b : Status m} (pre : v i = a) (post : w i = b)
      (noEntry : a = .outside → b = .outside)
      (owner : o = i → ∀ j, j ≠ i → v j ≠ .outside → permits a j → permits b j) :
      OwnerInvariant w o := by
    intro j ne comp
    by_cases mine : o = i
    · subst o
      rw [post]
      have prev : v j ≠ .outside := frame j ne ▸ comp
      exact owner rfl j ne prev (pre ▸ inv j ne prev)
    · rw [frame o mine]
      apply inv j ne
      by_cases eq : j = i
      · subst j
        intro out
        exact comp (post.trans (noEntry (pre.symm.trans out)))
      · exact frame j eq ▸ comp
  cases mv with
  | idle => exact stable before after id fun _ _ _ _ => id
  | claim =>
    intro j ne _
    rw [after]
    simpa [permits] using ne
  | more S a low =>
    apply stable before after (by simp)
    intro _ j _ competing unseen mem
    rcases Finset.mem_insert.mp mem with eq | old
    · exact competing (eq ▸ low)
    · exact unseen old
  | last S a low full =>
    apply stable before after (by simp)
    intro _ j _ competing unseen
    have mem : j ∈ insert a S := full ▸ Finset.mem_univ j
    rcases Finset.mem_insert.mp mem with eq | old
    · exact competing (eq ▸ low)
    · exact unseen old
  | busy => exact stable before after (by simp) fun _ _ _ _ _ => trivial
  | retry =>
    apply stable before after (by simp)
    intro _ j ne _ _
    simpa [permits] using ne
  | pass other => exact stable before after (by simp) fun eq => (other eq).elim
  | depart => exact stable before after (by simp) fun _ _ _ _ => id

/-- At every flag scan the actor has marked itself and at least one peer
remains unread. The PC encoding makes the saved set empty elsewhere. -/
def ScanOK (i : Id m) : PC m → Prop
  | .checkFlag _ S => i ∈ S ∧ S ≠ Finset.univ
  | _ => True

private theorem singleton_proper (i : Id m) : ({i} : Finset _) ≠ Finset.univ := by
  intro eq
  have h := congrArg Finset.card eq
  simp at h

private theorem scan_advance (i : Id m) (k : Level m) : ScanOK i (advance k) := by
  unfold advance; split <;> trivial

theorem Move.scanOK {i : Id m} {o u f p q} (mv : Move i o f p q u) (ok : ScanOK i p) :
    ScanOK i q := by
  cases mv with
  | idle => exact ok
  | claim | retry => exact ⟨by simp,singleton_proper i⟩
  | more _ _ _ _ _ partialScan => exact ⟨Finset.mem_insert_of_mem ok.1, partialScan⟩
  | pass | last => exact scan_advance _ _
  | _ => trivial

def view (s : Config U) (k : Level m) (i : Id m) := status k (localPC s i)

structure Invariant (s : Config U) : Prop where
  aligned : Aligned s
  scan : ∀ i, ScanOK i (localPC s i)
  owner : ∀ k, OwnerInvariant (view s k) (turns s k)

theorem invariant_initial {s : Config U} (init : (closed (machine m) U).initial s) :
    Invariant s := by
  have raw (i) : s.1.proc i = (PC.rem : PC m).encode := init.1.1 i
  have rem (i) : localPC s i = .rem := congrArg Local.pc (raw i)
  constructor
  · intro i
    rw [rem]
    exact ⟨init.1.2 (.flag i), U.remainder (init.2 i), raw i⟩
  · intro i; rw [rem]; trivial
  · intro k j _ comp
    exact (comp (by simp [view,rem,status])).elim

theorem invariant_step {s t : Config U} {a} (inv : Invariant s)
    (st : (closed (machine m) U).step s a t) : Invariant t := by
  obtain ⟨i,op⟩ := a
  obtain ⟨mv,aligned⟩ := simulate_step inv.aligned st
  have frame (j) (ne : j ≠ i) : localPC t j = localPC s j := congrArg Local.pc (st.1.2 j ne)
  refine ⟨aligned, ?_, ?_⟩
  · intro j
    by_cases eq : j = i
    · subst j; exact mv.scanOK (inv.scan i)
    · rw [frame j eq]; exact inv.scan j
  · intro k
    exact (inv.owner k).step (project_move mv k (localPC s) (fun j => (inv.aligned j).1))
      rfl rfl (fun j ne => congrArg (status k) (frame j ne))

theorem reachable_invariant {s : Config U} (reach : Reachable (machine m) U s) : Invariant s := by
  obtain ⟨z,as,init,run⟩ := reach
  have lift {x y : Config U} {as} (seg : Execution (closed (machine m) U) x as y) :
      Invariant x → Invariant y := by
    induction seg with
    | nil => exact id
    | cons st _ ih => exact fun inv => ih (invariant_step inv st)
  exact lift run (invariant_initial init)

end DistributedAlgorithms.MutualExclusion.PetersonNP

import DistributedAlgorithms.MutualExclusion.Tournament
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA

variable {h : Nat} {U : Collection (signature h)}

theorem opposing_roles_equal {i a b : Leaf h} {k : Level h}
    (ha : a ∈ opponents i k) (hb : b ∈ opponents i k) : role a k = role b k := by
  have ar := (mem_opponents.mp ha).2
  have br := (mem_opponents.mp hb).2
  have ia := (role a k).isLt
  have ib := (role b k).isLt
  have ii := (role i k).isLt
  simp only [Fin.ext_iff] at *
  omega

/-- A scan uses at most the width of the other child subtree. -/
theorem card_opponents_le (i : Leaf h) (k : Level h) :
    (opponents i k).card ≤ 2 ^ k.val := by
  let pos : 0 < 2 ^ k.val := Nat.pow_pos (by decide)
  let f (j : Leaf h) : Fin (2 ^ k.val) := ⟨j.val % 2 ^ k.val, Nat.mod_lt _ pos⟩
  have hc := Finset.card_le_card_of_injOn f (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (s := opponents i k) (by
      intro a ha b hb equal
      have pn := (mem_opponents.mp ha).1.trans (mem_opponents.mp hb).1.symm
      have eq := same_child pn (opposing_roles_equal ha hb)
      have remainder := congrArg Fin.val equal
      change a.val % 2 ^ k.val = b.val % 2 ^ k.val at remainder
      apply Fin.ext
      exact (Nat.div_add_mod a.val (2 ^ k.val)).symm.trans
        (by rw [show a.val / 2 ^ k.val = b.val / 2 ^ k.val from eq, remainder, Nat.div_add_mod]))
  simpa using hc

theorem present_iff_high_flag {p : PC h} {k : Level h} :
    status k p ≠ .outside ↔ k.val < p.flag.val := by
  cases p with
  | round l phase =>
    cases phase <;> simp only [status,focus,Phase.status,PC.flag,Fin.val_castSucc,Fin.val_succ,Fin.lt_def,Fin.ext_iff] <;>
      split_ifs <;> simp_all <;> omega
  | rem | done => simp [status,PC.flag]
  | grant | critical | reset => simp [status,PC.flag]

theorem high_opponent_unique {s : Config U} (reach : Reachable (machine h) U s)
    {i a b : Leaf h} {k : Level h}
    (ha : a ∈ opponents i k) (hb : b ∈ opponents i k)
    (hiA : k.val < (flags s a).val) (hiB : k.val < (flags s b).val) : a = b := by
  have inv := reachable_invariant reach
  rw [(inv.aligned a).1] at hiA
  rw [(inv.aligned b).1] at hiB
  exact side_unique_of_history s inv.history k a b
    ((mem_opponents.mp ha).1.trans (mem_opponents.mp hb).1.symm)
    (opposing_roles_equal ha hb) (present_iff_high_flag.mpr hiA) (present_iff_high_flag.mpr hiB)

private theorem timing_after_read_flag (i : Leaf h) (k : Level h) (R L) :
    (afterRead i k R L).flag.val = k.val + 1 := by
  unfold afterRead
  split <;> try split
  all_goals first | exact next_flag k.isLt | rfl

/-- Crossing a flag threshold requires the publication at that level; the
next local instruction is the separate write to that competition's turn. -/
theorem flag_rise_at_level {i : Leaf h} {o t f p q} {k : Level h}
    (mv : Move i o f p q t) (before : p.flag.val ≤ k.val) (after : k.val < q.flag.val) :
    p = .round k .setFlag ∧ q = .round k .setTurn := by
  cases mv with
  | idle => omega
  | request => rw [next_flag (Nat.zero_le h)] at after; omega
  | publish l =>
    change l.val ≤ k.val at before
    change k.val < l.val + 1 at after
    have eq : l = k := Fin.ext (by omega)
    subst l
    exact ⟨rfl,rfl⟩
  | claim | retry | grant | release =>
    exact (Nat.not_lt_of_ge before after).elim
  | read l R L j _ _ =>
    rw [timing_after_read_flag] at after
    change l.val + 1 ≤ k.val at before
    omega
  | pass l _ =>
    rw [next_flag l.isLt] at after
    change l.val + 1 ≤ k.val at before
    omega
  | reset | done => simp [PC.flag] at after

/-- A low-to-high change on a path has the same cause, with user and
other-process steps eliminated by their frames. -/
theorem flag_rise_on_path {r : Path (Config U) (Label (signature h))}
    (run : r.IsExecution (closed (machine h) U)) {s i} {k : Level h}
    (before : (flags (r.stateAt s) i).val ≤ k.val)
    (after : k.val < (flags (r.stateAt (s+1)) i).val) :
    localPC (r.stateAt (s+1)) i = .round k .setTurn := by
  cases e : r.events.get? s with
  | none =>
    rw [Path.stateAt, e] at after
    exact (Nat.not_lt_of_ge before after).elim
  | some a =>
    obtain ⟨⟨j,op⟩,t⟩ := a
    have inv := (reachable_invariant (reachable_at run s)).aligned
    have st := run.2 _ _ _ e
    obtain ⟨mv,post⟩ := simulate_step inv st
    rw [Path.poststate e] at after ⊢
    rw [(inv i).1] at before
    rw [(post i).1] at after
    by_cases eq : i = j
    · subst j
      exact (flag_rise_at_level mv before after).2
    · rw [show localPC t i = localPC (r.stateAt s) i from st.1.2 i eq] at after
      exact (Nat.not_lt_of_ge before after).elim

end DistributedAlgorithms.MutualExclusion.Tournament

import DistributedAlgorithms.NetworkRandomLevels
namespace DistributedAlgorithms.NetworkRandomCoordination

private def install {n} (v : Fin n) (box : Fin n → Option (LocalState n)) (a : Option Nat) (u : Fin n) :=
  if u=v then a else match a,box u with | some k,_ => some k | none,some p => p.key | none,none => none

private theorem keep_key {n} (v : Fin n) (box : Fin n → Option (LocalState n)) (k : Nat) (u : Fin n) :
    install v box (some k) u = some k := by simp [install]

private theorem key_source {n} (s : Fin n → LocalState n) (m : Omission.Mask n) (t : Nat) (v : Fin n)
    (k : Nat) (valid : ∀ u, (s u).key = none ∨ (s u).key = some k) :
    let key := receiveKey v (s v) (heard m t v s)
    (key = none ∨ key = some k) ∧
    ((s v).key = some k → key = some k) ∧
    ∀ u, incoming m t v u → (s u).key = some k → key = some k := by
  let box := heard m t v s
  let xs := List.finRange n
  let clean := fun a : Option Nat => a = none ∨ a = some k
  have next (a) (ha : clean a) (u) : clean (install v box a u) := by
    rcases ha with rfl|rfl
    · by_cases recv : incoming m t v u
      · simpa [install,box,heard,incoming,recv.1,recv.2,clean] using valid u
      · by_cases same : u=v <;> simp [clean,install,box,heard,same,recv]
    · exact Or.inr (keep_key ..)
  have clean_fold (ys : List (Fin n)) (a) (ha : clean a) : clean (ys.foldl (install v box) a) :=
    List.foldlRecOn ys _ ha (fun _ hc u _ => next _ hc u)
  refine ⟨clean_fold xs _ (valid v),?_,?_⟩
  · intro own
    apply List.foldlRecOn (motive := fun a => a = some k) xs (install v box) own
    rintro _ rfl u _; exact keep_key ..
  · intro u recv sender
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp (List.mem_finRange u)
    change (List.finRange n).foldl (install v box) (s v).key = some k
    rw [eq,List.foldl_append,List.foldl_cons]
    apply List.foldlRecOn (motive := fun a => a = some k) post (install v box)
    · rcases clean_fold pre _ (valid v) with missing|known
      · simp [install,box,heard,incoming,recv.1,recv.2,missing,sender]
      · rw [known]; exact keep_key ..
    · rintro _ rfl i _; exact keep_key ..

structure Accurate {n} (input : Fin n → Bool) (k : Nat) (v : Fin n) (s : LocalState n) : Prop where
  bits : ∀ j, 0 < (s.table j).height → (s.table j).bit = input j
  keys : s.key = none ∨ s.key = some k
  root : ∀ o : Fin n, o.val=0 → 0 < (s.table o).height → s.key = some k
  complete : 0 < s.level → ∀ j, 0 < (s.table j).height

/-- Every positive entry records its subject's actual bit. Evidence for the
root carries the true threshold. A positive own level certifies a complete table. -/
theorem accurate_run {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) : Accurate x k v (states k x m t v) := by
  induction t generalizing v with
  | zero =>
    constructor
    · intro j; by_cases eq : j=v <;> simp [states,Omission.run,machine,eq]
    · by_cases h : v.val=0 <;> simp [states,Omission.run,machine,h]
    · intro o ho; by_cases eq : o=v <;> simp_all [states,Omission.run,machine]
    · simp [states,Omission.run,machine]
  | succ t ih =>
    let s := states k x m t
    let box := heard m t v s
    let tab := aggregate v (s v) box
    let l := max (s v).level (remoteMinimum v tab)
    let key := receiveKey v (s v) box
    have ownBit : ((s v).table v).bit = x v := own_bit n k x m t v
    have ⟨valid,oldKey,recvKey⟩ := key_source s m t v k (fun u => (ih u).keys)
    rw [actual_next]
    constructor
    · intro j
      by_cases eq : j=v
      · subst j; simpa [machine] using (fun _ => ownBit : 0 < l+1 → ((s v).table v).bit = x v)
      · have bit := aggregate_property (s := s) (mask := m) (t := t) (v := v) (j := j)
          (fun a => 0 < a.height → a.bit = x j) ((ih v).bits j) (fun u _ => (ih u).bits j)
        simpa only [machine,eq,ite_false] using bit
    · exact valid
    · intro o ho
      by_cases eq : o=v
      · subst o
        intro _
        exact oldKey ((ih v).root v ho (by rw [show ((s v).table v).height = (s v).level+1 from own_height n k x m t v]; omega))
      · change 0 < (if o=v then _ else tab o).height → key = some k
        rw [ite_eq_right eq]
        intro pos
        apply Classical.byContradiction; intro missing
        have zero : (tab o).height = 0 := by
          apply aggregate_property (s := s) (mask := m) (t := t) (v := v) (j := o) (fun a => a.height = 0)
          · apply Classical.byContradiction; intro nz
            exact missing (oldKey ((ih v).root o ho (Nat.pos_of_ne_zero nz)))
          · intro u recv
            apply Classical.byContradiction; intro nz
            exact missing (recvKey u recv ((ih u).root o ho (Nat.pos_of_ne_zero nz)))
        omega
    · change 0 < l → ∀ j, 0 < (if j=v then Evidence.mk (l+1) ((s v).table v).bit else tab j).height
      intro pos j
      by_cases eq : j=v
      · simp [eq]
      rw [ite_eq_right eq]
      by_cases old : 0 < (s v).level
      · exact Nat.lt_of_lt_of_le ((ih v).complete old j) (aggregate_ge_old v j _ _)
      · have fresh : 1 ≤ remoteMinimum v tab := by dsimp [l] at pos; omega
        exact (floor_spec hn v tab 1).mp fresh j eq

/-- Positive levels certify a true threshold and all private inputs, including
ones learned through multi-hop relays. -/
theorem positive_level_information {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) (pos : 0 < (states k x m t v).level) :
    (states k x m t v).key = some k ∧ ∀ j, 0 < ((states k x m t v).table j).height ∧
      ((states k x m t v).table j).bit = x j := by
  have a := accurate_run hn k x m t v
  let o : Fin n := ⟨0, by omega⟩
  exact ⟨a.root o rfl (a.complete pos o), fun j => ⟨a.complete pos j,a.bits j (a.complete pos j)⟩⟩

/-- A decision computed by the real machine reduces to a threshold comparison
only after proving completeness, true bits and true key. -/
theorem decision_iff {n} (hn : 2 ≤ n) (k : Nat) (hk : 0 < k) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    decision (states k x m t v) = true ↔ (∀ j, x j = true) ∧ k ≤ (states k x m t v).level := by
  let s := states k x m t v
  have a := accurate_run hn k x m t v
  constructor
  · intro yes
    obtain ⟨bits,threshold⟩ := Bool.and_eq_true_iff.mp yes
    have known (j : Fin n) := List.all_eq_true.mp bits j (List.mem_finRange j)
    have allBits (j : Fin n) : x j = true := by
      have ⟨height,bit⟩ := Bool.and_eq_true_iff.mp (known j)
      exact (a.bits j (of_decide_eq_true height)).symm.trans bit
    rcases a.keys with missing|key
    · simp [missing] at threshold
    · exact ⟨allBits,by simpa [key] using threshold⟩
  · rintro ⟨allBits,le⟩
    have pos := positive_level_information hn k x m t v (Nat.lt_of_lt_of_le hk le)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun j _ => ?_),by simp [pos.1,le]⟩
    simp [(pos.2 j).1,(pos.2 j).2,allBits j]

end DistributedAlgorithms.NetworkRandomCoordination

import DistributedAlgorithms.NetworkRandomCoordination
namespace DistributedAlgorithms.NetworkRandomCoordination
open DistributedAlgorithms.Synchronous

theorem best_height (a b : Evidence) : (best a b).height = max a.height b.height := by
  unfold best; split <;> omega

abbrev incoming {n : Nat} (mask : Omission.Mask n) (t : Nat) (v u : Fin n) :=
  u ≠ v ∧ mask t u v = true

private theorem inbox_eq {n} (k : Nat) (mask : Omission.Mask n) (t : Nat) (s : Fin n → LocalState n) (u v : Fin n) :
    Omission.delivery (machine n k) mask t s u v =
      (if incoming mask t v u then some (s u) else none) := by
  unfold incoming
  by_cases same : u = v <;> cases h : mask t u v <;>
    simp [Omission.delivery,delivery,machine,same,h]

def heard {n} (mask : Omission.Mask n) (t : Nat) (v : Fin n) (s : Fin n → LocalState n) :=
  fun u => if incoming mask t v u then some (s u) else none

theorem aggregate_property {n} {s : Fin n → LocalState n} {mask : Omission.Mask n} {t v j}
    (P : Evidence → Prop) (old : P ((s v).table j))
    (recv : ∀ u, incoming mask t v u → P ((s u).table j)) :
    P (aggregate v (s v) (heard mask t v s) j) := by
  apply List.foldlRecOn (motive := P) _ _ old
  intro acc ha u _
  by_cases m : incoming mask t v u
  · have ne := m.1
    have eq : heard mask t v s u = some (s u) := by simp [heard, incoming, ne, m.2]
    simp only [ne, ite_false, eq, best]
    split <;> first | exact ha | exact recv u m
  · by_cases same : u=v <;> simp [same,heard,m,ha]

private theorem fold_rises {α β} (xs : List α) (f : β → α → β) (h : β → Nat)
    (rise : ∀ a u, h a ≤ h (f a u)) (b : β) : h b ≤ h (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.le_trans (rise b a) (ih _)

theorem forced_in_fold {α β} (xs : List α) (f : β → α → β) (P : β → Prop)
    (keep : ∀ a u, P a → P (f a u)) (x : α) (mem : x ∈ xs) (force : ∀ a, P (f a x)) (b : β) :
    P (xs.foldl f b) := by
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
  subst xs
  rw [List.foldl_append,List.foldl_cons]
  exact List.foldlRecOn post f (force _) (fun a ha u _ => keep a u ha)

private def takeEntry {n} (v j : Fin n) (box : Fin n → Option (LocalState n)) (a : Evidence) (u : Fin n) :=
  if u = v then a else match box u with | none => a | some q => best a (q.table j)

private theorem take_rises {n} (v j : Fin n) (box : Fin n → Option (LocalState n)) (a : Evidence) (u : Fin n) :
    a.height ≤ (takeEntry v j box a u).height := by
  by_cases same : u=v <;> cases h : box u <;> simp [takeEntry,same,h,best_height] <;> omega

theorem aggregate_ge_old {n} (v j : Fin n) (s : LocalState n) (box : Fin n → Option (LocalState n)) :
    (s.table j).height ≤ (aggregate v s box j).height :=
  fold_rises _ (takeEntry v j box) Evidence.height (take_rises v j box) _

private theorem aggregate_ge_heard {n} (s : Fin n → LocalState n) (mask : Omission.Mask n) (t : Nat)
    (v u j : Fin n) (recv : incoming mask t v u) :
    ((s u).table j).height ≤ (aggregate v (s v) (heard mask t v s) j).height := by
  let box := heard mask t v s
  apply forced_in_fold (List.finRange n) (takeEntry v j box) (fun a => ((s u).table j).height ≤ a.height)
    (fun a w ha => Nat.le_trans ha (take_rises v j box a w)) u (List.mem_finRange _)
  intro a
  simp [takeEntry, box, heard,incoming,recv.1,recv.2,best_height]; omega

theorem other_exists {n : Nat} (hn : 2 ≤ n) (v : Fin n) : ∃ j : Fin n, j ≠ v := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  by_cases eq : v = a
  · exact ⟨b,by subst v; intro e; have := congrArg Fin.val e; contradiction⟩
  · exact ⟨a,Ne.symm eq⟩

theorem floor_spec {n} (hn : 2 ≤ n) (v : Fin n) (tab : Fin n → Evidence) (b : Nat) :
    b ≤ remoteMinimum v tab ↔ ∀ j, j ≠ v → b ≤ (tab j).height := by
  let xs := ((List.finRange n).filter (fun j => j != v)).map (fun j => (tab j).height)
  have mem (j : Fin n) (hj : j ≠ v) : (tab j).height ∈ xs := by
    exact List.mem_map.mpr ⟨j,by simp [hj],rfl⟩
  obtain ⟨j,hj⟩ := other_exists hn v
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem (mem j hj))
  change b ≤ xs.min?.getD 0 ↔ _
  rw [hm]
  change b ≤ m ↔ _
  rw [List.le_min?_iff hm]
  constructor
  · exact fun le i hi => le _ (mem i hi)
  · intro le x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact le i (by simpa using hi)

abbrev states {n : Nat} (k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n) (t : Nat) :=
  Omission.run (machine n k) input mask t

theorem actual_next {n} (k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n) (t : Nat) (v : Fin n) :
    states k input mask (t+1) v = (machine n k).update v (states k input mask t v)
      (heard mask t v (states k input mask t)) := by
  change (machine n k).update v _ _ = _
  congr 1
  funext u
  exact inbox_eq _ _ _ _ _ _

theorem table_height_upper {n} (k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v j : Fin n) : ((states k input mask t v).table j).height ≤ (states k input mask t j).level+1 := by
  induction t generalizing v j with
  | zero => by_cases eq : j=v <;> simp [states,Omission.run,machine,eq]
  | succ t ih =>
    by_cases eq : j=v
    · subst j; exact Nat.le_of_eq (own_height n k input mask _ v)
    · have bound := aggregate_property (s := states k input mask t) (mask := mask) (t := t) (v := v) (j := j)
          (fun a => a.height ≤ (states k input mask t j).level+1) (ih v j) (fun u _ => ih u j)
      calc
        _ = (aggregate v (states k input mask t v) (heard mask t v (states k input mask t)) j).height := by
          rw [actual_next]; simp [machine,eq]
        _ ≤ _ := Nat.le_trans bound (Nat.add_le_add_right (level_monotone_step n k input mask t j) 1)

theorem levels_spread {n} (hn : 2 ≤ n) (k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v j : Fin n) : (states k input mask t v).level ≤ (states k input mask t j).level + 1 := by
  induction t generalizing v j with
  | zero => simp [states,Omission.run,machine]
  | succ t ih =>
    by_cases eq : v=j
    · subst j; omega
    let s := states k input mask t
    let tab := aggregate v (s v) (heard mask t v s)
    have bound : (tab j).height ≤ (s j).level+1 := aggregate_property (s := s) (mask := mask) (t := t) (v := v) (j := j)
      (fun a => a.height ≤ (s j).level+1) (table_height_upper k input mask t v j) (fun u _ => table_height_upper k input mask t u j)
    have floor := (floor_spec hn v tab _).mp (Nat.le_refl _) j (Ne.symm eq)
    have step : (states k input mask (t+1) v).level = max (s v).level (remoteMinimum v tab) := by
      rw [actual_next]; rfl
    rw [step]
    exact Nat.le_trans (Nat.max_le.mpr ⟨ih v j,Nat.le_trans floor bound⟩)
      (Nat.add_le_add_right (level_monotone_step n k input mask t j) 1)

theorem level_le_round {n} (hn : 2 ≤ n) (k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) : (states k input mask t v).level ≤ t := by
  induction t generalizing v with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    let s := states k input mask t
    let tab := aggregate v (s v) (heard mask t v s)
    obtain ⟨j,hj⟩ := other_exists hn v
    have bound : (tab j).height ≤ (s j).level+1 := aggregate_property (s := s) (mask := mask) (t := t) (v := v) (j := j)
      (fun a => a.height ≤ (s j).level+1) (table_height_upper k input mask t v j) (fun u _ => table_height_upper k input mask t u j)
    have floor := (floor_spec hn v tab _).mp (Nat.le_refl _) j hj
    rw [actual_next]
    change max (s v).level (remoteMinimum v tab) ≤ t+1
    exact Nat.max_le.mpr ⟨Nat.le_succ_of_le (ih v),Nat.le_trans floor (Nat.le_trans bound (Nat.succ_le_succ (ih j)))⟩

private theorem merge_congr {α β γ} (xs : List α) (f : β → α → β) (g : γ → α → γ)
    (P : β → γ → Prop) (step : ∀ a b u, P a b → P (f a u) (g b u)) {a b} (base : P a b) :
    P (xs.foldl f a) (xs.foldl g b) := by
  induction xs generalizing a b with
  | nil => exact base
  | cons u xs ih => exact ih (step a b u base)

/-- Erasing bits and keys leaves the same full table of heights and the same
local level, even though the machines carry different private information. -/
theorem heights_independent {n} (k q : Nat) (x y : Fin n → Bool) (m : Omission.Mask n) (t : Nat) (v : Fin n) :
    (states k x m t v).level = (states q y m t v).level ∧ ∀ j,
      ((states k x m t v).table j).height = ((states q y m t v).table j).height := by
  induction t generalizing v with
  | zero =>
    refine ⟨rfl,fun j => ?_⟩
    by_cases eq : j=v <;> simp [states,Omission.run,machine,eq]
  | succ t ih =>
    let s := states k x m t
    let z := states q y m t
    let left := aggregate v (s v) (heard m t v s)
    let right := aggregate v (z v) (heard m t v z)
    have heights (j : Fin n) : (left j).height = (right j).height := by
      apply merge_congr (List.finRange n) (takeEntry v j _) (takeEntry v j _) (fun a b => a.height = b.height) _ ((ih v).2 j)
      intro a b u eq
      have hu : ((s u).table j).height = ((z u).table j).height := (ih u).2 j
      by_cases recv : incoming m t v u
      · simp [takeEntry,heard,incoming,recv.1,recv.2,best_height,eq,hu]
      · by_cases same : u=v <;> simp [takeEntry,heard,recv,same,eq]
    have floor : remoteMinimum v left = remoteMinimum v right := by
      unfold remoteMinimum
      rw [funext heights]
    have lev : max (s v).level (remoteMinimum v left) = max (z v).level (remoteMinimum v right) :=
      by rw [floor, show (s v).level = (z v).level from (ih v).1]
    rw [actual_next,actual_next q]
    refine ⟨lev,fun j => ?_⟩
    by_cases eq : j=v
    · subst j; simpa only [machine,ite_true] using congrArg (·+1) lev
    · simpa only [machine,eq,ite_false] using heights j

theorem level_from_all {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) (old : ∀ j, (states k x m t j).level = t)
    (delivered : ∀ j, j ≠ v → m t j v = true) : (states k x m (t+1) v).level = t+1 := by
  apply Nat.le_antisymm (level_le_round hn k x m _ _)
  let s := states k x m t
  let tab := aggregate v (s v) (heard m t v s)
  have floor : t+1 ≤ remoteMinimum v tab := (floor_spec hn v tab _).mpr (fun j hj => by
    have received := aggregate_ge_heard s m t v j j ⟨hj,delivered j hj⟩
    have own : ((s j).table j).height = t+1 := (own_height n k x m t j).trans (congrArg (·+1) (old j))
    exact own ▸ received)
  rw [actual_next]
  exact Nat.le_trans floor (Nat.le_max_right ..)

theorem full_round_levels {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (r : Nat) (full : ∀ t < r, ∀ j v : Fin n, j ≠ v → m t j v = true) (v : Fin n) :
    (states k x m r v).level = r := by
  induction r generalizing v with
  | zero => rfl
  | succ t ih => exact level_from_all hn k x m t v (ih (fun u hu => full u (by omega))) (fun j hj => full t (by omega) j v hj)

theorem evidence_monotone {n} (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n) (t : Nat) (v j : Fin n) :
    ((states k x m t v).table j).height ≤ ((states k x m (t+1) v).table j).height := by
  by_cases eq : j=v
  · subst j
    rw [show ((states k x m t v).table v).height = _ from own_height n k x m t v,
        show ((states k x m (t+1) v).table v).height = _ from own_height n k x m (t+1) v]
    exact Nat.succ_le_succ (level_monotone_step n k x m t v)
  · rw [actual_next]
    simpa only [machine,eq,ite_false] using aggregate_ge_old v j (states k x m t v) (heard m t v (states k x m t))

private theorem remote_height_le_round {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v j : Fin n) (ne : j ≠ v) : ((states k x m t v).table j).height ≤ t := by
  cases t with
  | zero => simp [states,Omission.run,machine,ne]
  | succ t =>
    let s := states k x m t
    have old (u : Fin n) : ((s u).table j).height ≤ t+1 :=
      Nat.le_trans (table_height_upper k x m t u j) (Nat.succ_le_succ (level_le_round hn k x m t j))
    rw [actual_next]
    simpa only [machine,ne,ite_false] using
      aggregate_property (s := s) (mask := m) (t := t) (v := v) (j := j)
        (fun a => a.height ≤ t+1) (old v) (fun u _ => old u)

/-- A vertex hearing nothing in sending round t cannot have level t+1 afterwards. -/
theorem missed_round_bound {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) (silent : ∀ j, j ≠ v → m t j v = false) :
    (states k x m (t+1) v).level ≤ t := by
  let s := states k x m t
  let tab := aggregate v (s v) (heard m t v s)
  obtain ⟨j,ne⟩ := other_exists hn v
  have upper : (tab j).height ≤ t :=
    aggregate_property (s := s) (mask := m) (t := t) (v := v) (j := j)
      (fun a => a.height ≤ t) (remote_height_le_round hn k x m t v j ne)
      (fun u hu => False.elim (by have := silent u hu.1; have := hu.2; simp_all))
  have floor := (floor_spec hn v tab _).mp (Nat.le_refl _) j ne
  rw [actual_next]
  exact Nat.max_le.mpr ⟨level_le_round hn k x m t v, Nat.le_trans floor upper⟩

end DistributedAlgorithms.NetworkRandomCoordination

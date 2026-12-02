import DistributedAlgorithms.StoppingTree

namespace DistributedAlgorithms.StoppingTree
open StoppingConsensus
variable {n : Nat} {V : Type}

private theorem sweep {α σ β : Type} (step : σ → α → σ) (atKey : σ → β)
    (active : α → Prop) [DecidablePred active] (v : β) (xs : List α) (s : σ)
    (act : ∀ a ∈ xs, ∀ u, atKey (step u a) = if active a then v else atKey u) :
    atKey (xs.foldl step s) = if ∃ a ∈ xs, active a then v else atKey s := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih _ (by intro b hb; exact act b (List.mem_cons_of_mem _ hb))]
    rw [act a (by simp)]
    by_cases tail : ∃ b ∈ xs, active b
    · obtain ⟨b,hb,ha⟩ := tail
      rw [ite_eq_left ⟨b,hb,ha⟩, ite_eq_left ⟨b,List.mem_cons_of_mem _ hb,ha⟩]
    · by_cases head : active a <;> simp_all

private theorem bundle_effect (p : Fin n) (h : Nat) (src acc : Tree n V)
    (key : List (Fin n)) (z : Option V)
    (consistent : ∀ l ∈ paths n h, p ∉ l → key = l++[p] → src l = z) :
    install p (bundle h p src) acc key =
      if ∃ l ∈ paths n h, p ∉ l ∧ key = l++[p] then z else acc key := by
  classical
  unfold install
  let hit := fun r : List (Fin n) × Option V => key = r.1 ++ [p]
  rw [sweep _ (fun tr : Tree n V => tr key) hit z _ _ (by
    intro r hr u
    by_cases H : hit r
    · rcases List.mem_map.mp hr with ⟨l,hl,rfl⟩
      obtain ⟨mem,absent⟩ := List.mem_filter.mp hl
      have absent' : p ∉ l := by simpa using absent
      have value := consistent l mem absent' H
      simp_all [hit]
    · simp_all [hit])]
  congr 1
  apply propext
  constructor
  · rintro ⟨r,hr,H⟩
    rcases List.mem_map.mp hr with ⟨l,hl,rfl⟩
    obtain ⟨mem,absent⟩ := List.mem_filter.mp hl
    exact ⟨l,mem,by simpa using absent,H⟩
  · rintro ⟨l,hl,hn,H⟩
    exact ⟨(l,src l),List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,by simpa using hn⟩,rfl⟩,H⟩


private theorem update_layer (h : Nat) (q p : Fin n) (old : Fin n → Tree n V)
    (s : Schedule n) (g : PartialSends n) (l : List (Fin n)) :
    treeUpdate q (old q) (fun b => treePacket s g h b q (old b)) h (l++[p]) =
      if (p=q ∨ emitted s g h p q = true) ∧ l ∈ paths n h ∧ p ∉ l
      then old p l else old q (l++[p]) := by
  classical
  let admissible := l ∈ paths n h ∧ p ∉ l
  let active := fun b : Fin n => b=p ∧ (b=q ∨ emitted s g h b q = true) ∧ admissible
  unfold treeUpdate
  rw [sweep _ (fun tr : Tree n V => tr (l++[p])) active (old p l) _ _ (by
    intro b _ u
    have consistent (l' : List (Fin n)) (_ : l' ∈ paths n h) (_ : b ∉ l')
        (H : l ++ [p] = l' ++ [b]) : old b l' = old p l := by
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp H
      rfl
    have matchKey : (∃ l' ∈ paths n h, b ∉ l' ∧ l++[p]=l'++[b]) ↔ b=p ∧ admissible := by
      constructor
      · rintro ⟨l',mem,absent,H⟩
        obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp H
        exact ⟨rfl,mem,absent⟩
      · rintro ⟨rfl,mem,absent⟩
        exact ⟨l,mem,absent,rfl⟩
    have effect := bundle_effect b h (old b) u (l++[p]) (old p l) consistent
    simp only [matchKey] at effect
    by_cases self : b=q
    · subst q
      simpa [active] using effect
    · by_cases sent : emitted s g h b q = true
      · simpa [active,self,sent,treePacket] using effect
      · simp [active,self,sent,treePacket,install])]
  simp [active,admissible]

/-- A new label reads exactly the gated packet or live local copy. Otherwise the old slot is retained. -/
theorem lookup_received (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f h : Nat) (q p : Fin n) (l : List (Fin n)) :
    treeRun x s g f (h+1) q (l++[p]) =
    if h < f+1 ∧ live s (h+1) q = true ∧ (p=q ∨ emitted s g h p q = true)
        ∧ l ∈ paths n h ∧ p ∉ l then treeRun x s g f h p l
    else treeRun x s g f h q (l++[p]) := by
  by_cases H : h < f+1 ∧ live s (h+1) q = true
  · simp only [treeRun,H.1,H.2,true_and,↓reduceIte,update_layer]
  · have disabled : ¬(h < f+1 ∧ live s (h+1) q = true ∧ (p=q ∨ emitted s g h p q = true)
        ∧ l ∈ paths n h ∧ p ∉ l) := fun a => H ⟨a.1,a.2.1⟩
    simp [treeRun,H,disabled]


theorem path_extend {h : Nat} {l : List (Fin n)} {p : Fin n}
    (member : l ∈ paths n h) (fresh : p ∉ l) : l++[p] ∈ paths n (h+1) := by
  exact List.mem_flatMap.mpr ⟨l,member,List.mem_filterMap.mpr ⟨p,List.mem_finRange p,by simp [fresh]⟩⟩

theorem path_length {h : Nat} {l : List (Fin n)} (member : l ∈ paths n h) : l.length = h := by
  induction h generalizing l with
  | zero => simpa [paths] using congrArg List.length (show l=[] by simpa [paths] using member)
  | succ h ih =>
    obtain ⟨u,hu,more⟩ := List.mem_flatMap.mp member
    obtain ⟨b,_,hb⟩ := List.mem_filterMap.mp more
    split at hb
    · contradiction
    · obtain rfl := Option.some.inj hb
      simp [ih hu]

theorem path_simple {h : Nat} {l : List (Fin n)} (member : l ∈ paths n h) : l.Nodup := by
  induction h generalizing l with
  | zero => have eq : l=[] := by simpa [paths] using member
            simp [eq]
  | succ h ih =>
    obtain ⟨u,hu,more⟩ := List.mem_flatMap.mp member
    obtain ⟨b,_,hb⟩ := List.mem_filterMap.mp more
    split at hb
    · contradiction
    · obtain rfl := Option.some.inj hb
      apply List.nodup_append.mpr
      exact ⟨ih hu,by simp,by simpa using (fun a (ha : a ∈ u) (eq : a=b) => ‹b ∉ u› (eq ▸ ha))⟩

/-- Every distinct-name path of this depth occurs in the sender-independent level. -/
theorem path_mem_iff {h : Nat} {l : List (Fin n)} :
    l ∈ paths n h ↔ l.length = h ∧ l.Nodup := by
  refine ⟨fun m => ⟨path_length m,path_simple m⟩,?_⟩
  induction h generalizing l with
  | zero =>
    rintro ⟨len,_⟩
    simp [List.length_eq_zero_iff.mp len,paths]
  | succ h ih =>
    rintro ⟨len,nd⟩
    rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
    · simp at len
    · simp only [List.concat_eq_append,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at *
      obtain ⟨simple,_,cross⟩ := List.nodup_append.mp nd
      exact path_extend (ih ⟨len,simple⟩) (fun hp => cross p hp p (by simp) rfl)

/-- Distinct report positions are enumerated once, even if their payloads coincide. -/
theorem level_nodup (n h : Nat) : (paths n h).Nodup := by
  induction h with
  | zero => simp [paths]
  | succ h ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro l _
      apply List.Pairwise.filterMap _ _ (List.nodup_finRange n)
      intro p q ne a ha b hb eq
      split at ha <;> first | contradiction | skip
      split at hb <;> first | contradiction | skip
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      exact ne (List.append_singleton_inj.mp eq).2
    · apply List.Pairwise.imp _ ih
      intro l r ne a ha b hb eq
      obtain ⟨p,_,ap⟩ := List.mem_filterMap.mp ha
      obtain ⟨q,_,bq⟩ := List.mem_filterMap.mp hb
      split at ap <;> first | contradiction | skip
      split at bq <;> first | contradiction | skip
      obtain rfl := Option.some.inj ap
      obtain rfl := Option.some.inj bq
      exact ne (List.append_singleton_inj.mp eq).1

theorem lookup_root (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f t : Nat) (q : Fin n) :
    treeRun x s g f t q [] = some (x q) := by
  induction t with
  | zero => simp [treeRun]
  | succ h ih =>
    simp only [treeRun]
    split
    · unfold treeUpdate
      apply List.foldlRecOn (motive := fun tr : Tree n V => tr [] = some (x q)) _ _ ih
      intro acc ok p _
      have keep (src : Tree n V) : install p (bundle h p src) acc [] = some (x q) := by
        simpa [ok] using bundle_effect p h src acc [] none (by simp)
      by_cases self : p=q
      · simpa [self] using keep (treeRun x s g f h q)
      · by_cases sent : emitted s g h p q = true
        · simpa [self,treePacket,sent] using keep (treeRun x s g f h p)
        · simpa [self,treePacket,sent,install] using ok
    · exact ih

/-- Once its level has been installed a labelled slot never changes. -/
theorem lookup_retained (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f h : Nat) (q : Fin n) (l : List (Fin n)) (old : l.length ≤ h) :
    treeRun x s g f (h+1) q l = treeRun x s g f h q l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
  · simp [lookup_root]
  · simp only [List.concat_eq_append] at *
    rw [lookup_received]
    split
    · rename_i hit
      have := path_length hit.2.2.2.1
      simp at old
      omega
    · rfl

end DistributedAlgorithms.StoppingTree

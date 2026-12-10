import DistributedAlgorithms.IOA.AsyncGHSReportDebitIdentity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- An older label occurs before any copy of the newer label. -/
private def LabelBarrier (old new : Nat) (xs : List Nat) : Prop :=
  ∃ pre tail, xs = pre ++ old :: tail ∧ new ∉ pre

private theorem LabelBarrier.append {old new : Nat} {xs ys : List Nat}
    (barrier : LabelBarrier old new xs) : LabelBarrier old new (xs ++ ys) := by
  obtain ⟨pre,tail,shape,absent⟩ := barrier
  exact ⟨pre,tail ++ ys,by simp [shape,List.append_assoc],absent⟩

private theorem LabelBarrier.tail_of_head_ne {old new first : Nat} {tail : List Nat}
    (barrier : LabelBarrier old new (first :: tail)) (different : first ≠ old) :
    LabelBarrier old new tail := by
  obtain ⟨pre,post,eq,absent⟩ := barrier
  cases pre with
  | nil => exact (different (List.cons.inj eq).1).elim
  | cons e pre => exact ⟨pre,post,(List.cons.inj eq).2,
      fun mem => absent (List.mem_cons_of_mem _ mem)⟩

private theorem LabelBarrier.not_head {old new : Nat} {tail : List Nat}
    (barrier : LabelBarrier old new (new :: tail)) (different : new ≠ old) : False := by
  obtain ⟨pre,post,eq,absent⟩ := barrier
  cases pre with
  | nil => exact different (List.cons.inj eq).1
  | cons e pre =>
    exact absent ((List.cons.inj eq).1.symm ▸ List.mem_cons_self ..)

omit [DecidableEq Port] in
private theorem inbox_label_step
    (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port)) (i : Node) (n : Nat) :
    let old := inboxDeliveryLabels G r i n
    let next := inboxDeliveryLabels G r i (n+1)
    next = old ∨
      (∃ p m t, r.events.get? n = some (.receive p m,t) ∧ G.target p = i ∧ next = old ++ [n]) ∨
      (∃ t, r.events.get? n = some (.internal i (),t) ∧
        (next = old.tail ∨ next = old.tail ++ old.take 1)) := by
  cases event : r.events.get? n with
  | none => exact Or.inl (by simp [inboxDeliveryLabels,inboxOccurrences,event])
  | some hit =>
    obtain ⟨a,t⟩ := hit
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      exact Or.inl (by simp [inboxDeliveryLabels,inboxOccurrences,event])
    | stop j | send j _ =>
      exact Or.inl (by simp [inboxDeliveryLabels,inboxOccurrences,event])
    | receive p m =>
      by_cases owner : G.target p = i
      · exact Or.inr (Or.inl ⟨p,m,t,rfl,owner,by simp [inboxDeliveryLabels,inboxOccurrences,event,owner]⟩)
      · exact Or.inl (by simp [inboxDeliveryLabels,inboxOccurrences,event,owner])
    | internal j x =>
      cases x
      by_cases owner : j = i
      · subst j
        refine Or.inr (Or.inr ⟨t,rfl,?_⟩)
        by_cases kept : (t (.inl i)).inbox.length = (inboxOccurrences G r i n).length
        · exact Or.inr (by simp [inboxDeliveryLabels,inboxOccurrences,event,kept,List.map_tail,List.map_take])
        · exact Or.inl (by simp [inboxDeliveryLabels,inboxOccurrences,event,kept,List.map_tail])
      · exact Or.inl (by simp [inboxDeliveryLabels,inboxOccurrences,event,owner])

omit [DecidableEq Port] in
/-- An actual inbox delivery label either remains buffered or has
reached an earlier handler at the head of the same inbox. -/
theorem label_waits_or_serviced
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    {n k i old} (before : n ≤ k) (present : old ∈ inboxDeliveryLabels G r i n) :
    old ∈ inboxDeliveryLabels G r i k ∨
      ∃ j, n ≤ j ∧ j < k ∧ ∃ t tail,
        r.events.get? j = some (.internal i (),t) ∧ inboxDeliveryLabels G r i j = old :: tail := by
  induction before with
  | refl => exact Or.inl present
  | @step j earlier ih =>
    rcases ih with pending | ⟨a,start,finish,witness⟩
    · rcases inbox_label_step G r i j with same | ⟨e,m,t,event,owner,append⟩ | ⟨t,event,dropOrRotate⟩
      · exact Or.inl (same.symm ▸ pending)
      · exact Or.inl (append.symm ▸ List.mem_append_left _ pending)
      · cases shape : inboxDeliveryLabels G r i j with
        | nil => simp [shape] at pending
        | cons first tail =>
          rw [shape,List.mem_cons] at pending
          rcases pending with same | inTail
          · exact Or.inr ⟨j,earlier,Nat.lt_succ_self j,t,tail,event,by simpa only [same] using shape⟩
          · apply Or.inl
            rcases dropOrRotate with popped | rotated
            · rwa [popped,shape,List.tail_cons]
            · rw [rotated,shape,List.tail_cons]
              exact List.mem_append_left _ inTail
    · exact Or.inr ⟨a,start,finish.trans (Nat.lt_succ_self j),witness⟩

omit [DecidableEq Port] in
private theorem label_barrier_or_service
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    {a n i old new} (ordered : a ≤ n) (barrier : LabelBarrier old new (inboxDeliveryLabels G r i a)) :
    LabelBarrier old new (inboxDeliveryLabels G r i n) ∨
      ∃ j, a ≤ j ∧ j < n ∧ ∃ t tail,
        r.events.get? j = some (.internal i (),t) ∧ inboxDeliveryLabels G r i j = old :: tail := by
  induction ordered with
  | refl => exact Or.inl barrier
  | @step j earlier ih =>
    rcases ih with retained | ⟨k,start,finish,service⟩
    · rcases inbox_label_step G r i j with same | ⟨e,m,t,event,owner,append⟩ | ⟨t,event,dropOrRotate⟩
      · exact Or.inl (same.symm ▸ retained)
      · exact Or.inl (append.symm ▸ retained.append)
      · cases shape : inboxDeliveryLabels G r i j with
        | nil =>
          obtain ⟨pre,tail,clash,_⟩ := retained
          simp [shape] at clash
        | cons first tail =>
          by_cases hit : first = old
          · exact Or.inr ⟨j,earlier,Nat.lt_succ_self j,t,tail,event,by rwa [hit] at shape⟩
          · have after := (shape ▸ retained).tail_of_head_ne hit
            apply Or.inl
            rcases dropOrRotate with popped | rotated
            · rwa [popped,shape,List.tail_cons]
            · rw [rotated,shape,List.tail_cons]
              exact after.append
    · exact Or.inr ⟨k,start,finish.trans (Nat.lt_succ_self j),service⟩

omit [DecidableEq Port] in
/-- A label still in the inbox when a new one arrives must reach an
actual service before the new label can be observed at the head. This
also applies after earlier deferrals of the older label. -/
theorem pending_label_serviced_after_delivery
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    {d h n q other u i tail}
    (present : d ∈ inboxDeliveryLabels G r i h)
    (delivery : r.events.get? h = some (.receive q other,u)) (here : G.target q = i)
    (later : h < n)
    (head : inboxDeliveryLabels G r i n = h :: tail) :
    ∃ j, h < j ∧ j < n ∧ ∃ t rest,
      r.events.get? j = some (.internal i (),t) ∧ inboxDeliveryLabels G r i j = d :: rest := by
  have older := inbox_delivery_label_precedes_observation G present
  have noNew : h ∉ inboxDeliveryLabels G r i h := fun found =>
    (Nat.lt_irrefl h) (inbox_delivery_label_precedes_observation G found)
  obtain ⟨pre,rest,shape⟩ := List.append_of_mem present
  have barrier : LabelBarrier d h (inboxDeliveryLabels G r i h) :=
    ⟨pre,rest,shape,fun inPre => noNew (shape ▸ List.mem_append_left _ inPre)⟩
  have after : inboxDeliveryLabels G r i (h+1) = inboxDeliveryLabels G r i h ++ [h] := by
    simp [inboxDeliveryLabels,inboxOccurrences,delivery,here]
  rcases label_barrier_or_service G later (after.symm ▸ barrier.append) with
    retained | ⟨j,start,finish,witness⟩
  · exact ((head ▸ retained).not_head (Nat.ne_of_gt older)).elim
  · exact ⟨j,start,finish,witness⟩

omit [DecidableEq Port] in
/-- If an earlier physical delivery was followed by a second delivery
to the same inbox, the earlier label must reach a real service head
before the later label can be observed at the head. Local deferral
of either payload cannot bypass an unserviced older label. -/
theorem earlier_delivery_serviced_before_later_head
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    {d h n p q msg other t u i}
    (oldDelivery : r.events.get? d = some (.receive p msg,t))
    (newDelivery : r.events.get? h = some (.receive q other,u))
    (oldHere : G.target p = i) (newHere : G.target q = i)
    (before : d < h) (later : h < n)
    {tail} (head : inboxDeliveryLabels G r i n = h :: tail) :
    ∃ j, d < j ∧ j < n ∧ ∃ t rest,
      r.events.get? j = some (.internal i (),t) ∧ inboxDeliveryLabels G r i j = d :: rest := by
  have pending : d ∈ inboxDeliveryLabels G r i (d+1) := by
    simp [inboxDeliveryLabels,inboxOccurrences,oldDelivery,oldHere]
  rcases label_waits_or_serviced G before pending with present | ⟨j,after,finish,witness⟩
  · obtain ⟨j,after,finish,witness⟩ :=
      pending_label_serviced_after_delivery G present newDelivery newHere later head
    exact ⟨j,before.trans after,finish,witness⟩
  · exact ⟨j,after,finish.trans later,witness⟩

/-- A delivery arriving behind a named Initiate occurrence remains
pending at the later of its own delivery successor and the older
Initiate's service successor. An Initiate cannot be deferred. -/
theorem later_delivery_pending_after_initiate_head
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {d h j i p q l f mode m u labels}
    (before : d < h)
    (oldHead : inboxOccurrences G r i j = (d,p,.initiate l f mode) :: labels)
    (laterDelivery : r.events.get? h = some (.receive q m,u)) (here : G.target q = i) :
    h ∈ inboxDeliveryLabels G r i (max (h+1) (j+1)) := by
  have delivered : h ∈ inboxDeliveryLabels G r i (h+1) := by
    simp [inboxDeliveryLabels,inboxOccurrences,laterDelivery,here]
  rcases label_waits_or_serviced G (le_max_left (h+1) (j+1)) delivered with pending |
    ⟨n,after,finish,t,tail,event,head⟩
  · exact pending
  have atMost : n ≤ j := by omega
  have oldLabel : inboxDeliveryLabels G r i j = d :: labels.map Prod.fst := by
    simp [inboxDeliveryLabels,oldHead]
  rcases lt_or_eq_of_le atMost with earlier | equal
  · obtain ⟨arrived,v,oldDelivery,oldHere⟩ :=
      inbox_occurrence_label_is_delivery G (oldHead ▸ List.mem_cons_self ..)
    obtain ⟨k,_,prior,x,rest,service,front⟩ :=
      earlier_delivery_serviced_before_later_head G oldDelivery laterDelivery oldHere here before after head
    cases shape : inboxOccurrences G r i k with
    | nil => simp [inboxDeliveryLabels,shape] at front
    | cons entry all =>
      obtain ⟨label,port,packet⟩ := entry
      have same : label = d := by simpa [inboxDeliveryLabels,shape] using congrArg List.head? front
      subst label
      obtain ⟨_,z,delivered,_⟩ := inbox_occurrence_label_is_delivery G (shape ▸ List.mem_cons_self ..)
      have payload := (PointToPoint.Action.receive.inj
        (congrArg Prod.fst (Option.some.inj (delivered.symm.trans oldDelivery)))).2
      subst packet
      have absent := installed_initiate_label_cannot_recur run service shape (prior.trans earlier)
      exact (absent (by simp [oldLabel])).elim
  · subst n
    exact ((Nat.ne_of_lt before) (List.cons.inj (oldLabel.symm.trans head)).1).elim


end DistributedAlgorithms.GHS.Protocol


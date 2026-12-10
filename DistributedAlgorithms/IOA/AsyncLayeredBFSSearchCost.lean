import DistributedAlgorithms.IOA.AsyncLayeredBFSOutput

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem actual_search_send_depth (run : r.IsExecution (network G root))
    {e : Edge} {j h : Nat} {t : Config Node Edge}
    (hit : r.events.get? j = some (.send e (.search h),t)) :
    (node (r.stateAt j) (G.source e)).depth = some h := by
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ hit)
  change (node (r.stateAt j) (G.source e)).pending e = .search h :: tail at head
  exact actual_pending_search run j (G.source e) e h (by rw [head]; exact List.mem_cons_self)

/-- A directed port carries at most one actual search send across all
phases, since its source depth persists and fixes the only possible tag. -/
theorem search_send_once_per_port (run : r.IsExecution (network G root))
    {e : Edge} {a b h j : Nat} {s t : Config Node Edge}
    (first : r.events.get? a = some (.send e (.search h),s))
    (second : r.events.get? b = some (.send e (.search j),t)) : a = b := by
  have left := actual_search_send_depth run first
  have right := actual_search_send_depth run second
  have tag : h = j := by
    rcases le_total a b with earlier | later
    · exact Option.some.inj ((depth_persists run earlier left).symm.trans right)
    · exact Option.some.inj (left.symm.trans (depth_persists run later right))
  subst j
  exact probe_send_unique run .search first second

/-- At most one actual search is delivered on a directed port across
all phases. -/
theorem search_receive_once_per_port (run : r.IsExecution (network G root))
    {e : Edge} {a b h j : Nat} {s t : Config Node Edge}
    (first : r.events.get? a = some (.receive e (.search h),s))
    (second : r.events.get? b = some (.receive e (.search j),t)) : a = b := by
  obtain ⟨i,_,u,sendA,_⟩ := PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run first
  obtain ⟨k,_,v,sendB,_⟩ := PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run second
  have same := search_send_once_per_port run sendA sendB
  subst k
  have tags : h = j := by
    have left := actual_search_send_depth run sendA
    have right := actual_search_send_depth run sendB
    exact Option.some.inj (left.symm.trans right)
  subst j
  exact probe_receive_unique run .search first second

def isSearch : Frame → Bool
  | .search _ => true
  | _ => false

def isAnswer : Frame → Bool
  | .answer _ _ => true
  | _ => false

def sentOn (e : Edge) (accept : Frame → Bool) : Act Node Edge → Nat
  | .send d frame => if d = e ∧ accept frame = true then 1 else 0
  | _ => 0

def deliveredOn (e : Edge) (accept : Frame → Bool) : Act Node Edge → Nat
  | .receive d frame => if d = e ∧ accept frame = true then 1 else 0
  | _ => 0

def occurrences (r : Path (Config Node Edge) (Act Node Edge)) (count : Act Node Edge → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => occurrences r count k +
      match r.events.get? k with
      | none => 0
      | some (act,_) => count act

variable (r)
omit [DecidableEq Edge] [DecidableEq Node] in
private theorem count_at_most_one_of_unique (count : Act Node Edge → Nat)
    (individual : ∀ act, count act ≤ 1)
    (unique : ∀ {j k a b s t}, r.events.get? j = some (a,s) → r.events.get? k = some (b,t) →
      count a = 1 → count b = 1 → j = k)
    (n : Nat) : occurrences r count n ≤ 1 := by
  have earlier (n : Nat) (positive : 0 < occurrences r count n) :
      ∃ j < n, ∃ a s, r.events.get? j = some (a,s) ∧ count a = 1 := by
    induction n with
    | zero => simp [occurrences] at positive
    | succ k ih =>
      by_cases old : 0 < occurrences r count k
      · obtain ⟨j,prior,a,s,hit,one⟩ := ih old
        exact ⟨j,prior.trans (Nat.lt_succ_self k),a,s,hit,one⟩
      · cases hit : r.events.get? k with
        | none => simp [occurrences,hit,old] at positive
        | some event =>
          obtain ⟨a,s⟩ := event
          simp only [occurrences,hit] at positive
          have one : count a = 1 := by have bound := individual a; omega
          exact ⟨k,Nat.lt_succ_self k,a,s,hit,one⟩
  induction n with
  | zero => simp [occurrences]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [occurrences,hit] using ih
    | some event =>
      obtain ⟨a,s⟩ := event
      simp only [occurrences,hit]
      have bound := individual a
      by_cases one : count a = 1
      · by_contra! tooMany
        have old : 0 < occurrences r count k := by omega
        obtain ⟨j,prior,b,t,before,other⟩ := earlier k old
        exact (Nat.ne_of_lt prior) (unique before hit other one)
      · omega

variable {r}

omit [DecidableEq Node] in
private theorem search_send_marker {e : Edge} {a : Act Node Edge} (one : sentOn e isSearch a = 1) :
    ∃ h, a = .send e (.search h) := by
  cases a <;> simp [sentOn] at one
  case send d m =>
    cases m <;> simp [isSearch] at one
    case search h => exact ⟨h,one ▸ rfl⟩

omit [DecidableEq Node] in
private theorem search_receive_marker {e : Edge} {a : Act Node Edge} (one : deliveredOn e isSearch a = 1) :
    ∃ h, a = .receive e (.search h) := by
  cases a <;> simp [deliveredOn] at one
  case receive d m =>
    cases m <;> simp [isSearch] at one
    case search h => exact ⟨h,one ▸ rfl⟩

theorem search_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (sentOn e isSearch) k ≤ 1 := by
  apply count_at_most_one_of_unique r (sentOn e isSearch)
  · intro act
    cases act <;> simp [sentOn]
    split <;> decide
  · intro _ _ _ _ _ _ left right a b
    obtain ⟨_,rfl⟩ := search_send_marker a
    obtain ⟨_,rfl⟩ := search_send_marker b
    exact search_send_once_per_port run left right

theorem search_receive_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (deliveredOn e isSearch) k ≤ 1 := by
  apply count_at_most_one_of_unique r (deliveredOn e isSearch)
  · intro act
    cases act <;> simp [deliveredOn]
    split <;> decide
  · intro _ _ _ _ _ _ left right a b
    obtain ⟨_,rfl⟩ := search_receive_marker a
    obtain ⟨_,rfl⟩ := search_receive_marker b
    exact search_receive_once_per_port run left right

end DistributedAlgorithms.LayeredBFS

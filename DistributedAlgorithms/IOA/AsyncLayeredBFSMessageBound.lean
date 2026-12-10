import DistributedAlgorithms.IOA.AsyncLayeredBFSFinishCost

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def phaseNumber : Frame → Option Nat
  | .phase h => some h
  | _ => none

def returnNumber : Frame → Option Nat
  | .done h _ => some h
  | _ => none

private def tagged (number : Frame → Option Nat) (h : Nat) (m : Frame) : Bool :=
  decide (number m = some h)

omit [DecidableEq Node] in
private theorem bounded_tag_partition (number : Frame → Option Nat) (H : Nat) (e : Edge)
    (k : Nat)
    (bounded : ∀ j < k, ∀ m t, r.events.get? j = some (.send e m,t) → ∀ h, number m = some h → h ≤ H) :
    occurrences r (sentOn e fun m => (number m).isSome) k =
      ∑ h ∈ Finset.range (H+1), occurrences r (sentOn e (tagged number h)) k := by
  induction k with
  | zero => simp [occurrences]
  | succ k ih =>
    have prev := ih (fun j early => bounded j (early.trans (Nat.lt_succ_self k)))
    cases hit : r.events.get? k with
    | none => simpa [occurrences,hit] using prev
    | some event =>
      obtain ⟨a,t⟩ := event
      have step : sentOn e (fun m => (number m).isSome) a =
          ∑ h ∈ Finset.range (H+1), sentOn e (tagged number h) a := by
        cases a <;> simp only [sentOn,Finset.sum_const_zero]
        case send d m =>
          by_cases same : d = e
          · subst d
            by_cases absent : number m = none
            · simp [tagged,absent]
            · have someTag : ∃ h, number m = some h := by
                cases actual : number m with
                | none => exact (absent actual).elim
                | some h => exact ⟨h,rfl⟩
              obtain ⟨h,actual⟩ := someTag
              have inRange : h ∈ Finset.range (H+1) :=
                Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded k (Nat.lt_succ_self _) m t hit h actual))
              simp only [actual,Option.isSome_some,eq_self,true_and,ite_true,tagged,Option.some.injEq,decide_eq_true_eq]
              rw [Finset.sum_eq_single h]
              · simp
              · intro j _ ne
                simp [Ne.symm ne]
              · intro missing
                exact (missing inRange).elim
          · simp [same]
      simp only [occurrences,hit,prev,step,Finset.sum_add_distrib]

theorem phase_count_bound [Countable Edge] [Countable Node] (fair : r.IsFairExecution (tasks G root))
    {b H : Nat} (finish : RootFinishesAt r root b H) (e : Edge) (n : Nat) :
    occurrences r (sentOn e fun m => (phaseNumber m).isSome) n ≤ H+1 := by
  have bounded (j : Nat) (_ : j < n) (m : Frame) (t : Config Node Edge)
      (hit : r.events.get? j = some (.send e m,t)) (h : Nat) (label : phaseNumber m = some h) :
      h ≤ H := by
    have same : m = .phase h := by cases m <;> simp_all [phaseNumber]
    subst m
    obtain ⟨k,_,u,delivered,_⟩ :=
      PointToPoint.network_send_eventually_received (endpoints G root) (processTasks G root) r e fair hit
    obtain ⟨j,_,active⟩ := probe_received_has_active_source .phase fair.1 delivered
    have cap := terminal_phase_caps_all_stamps fair.1 finish j (G.source e)
    rw [active_stamp fair.1 active] at cap
    omega
  rw [bounded_tag_partition phaseNumber H e n bounded]
  have each (h : Nat) (_ : h ∈ Finset.range (H+1)) :
      occurrences r (sentOn e (tagged phaseNumber h)) n ≤ 1 := by
    have mark : tagged phaseNumber h = probeMark .phase h := by
      funext m
      cases m <;> simp [tagged,phaseNumber,probeMark]
    rw [mark]
    have same (j : Nat) :
        occurrences r (sentOn e (probeMark .phase h)) j = probeSpent .phase h e r j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        cases hit : r.events.get? j with
        | none => simp [occurrences,probeSpent,hit,ih]
        | some event =>
          obtain ⟨a,t⟩ := event
          simp only [occurrences,probeSpent,hit,ih]
          congr 1
    rw [same]
    have budget := actual_probe_budget fair.1 .phase h e n
    unfold probeCredit at budget
    split at budget <;> omega
  simpa using Finset.sum_le_sum each

theorem return_count_bound (run : r.IsExecution (network G root))
    {b H : Nat} (finish : RootFinishesAt r root b H) (e : Edge) (n : Nat) :
    occurrences r (sentOn e fun m => (returnNumber m).isSome) n ≤ H+1 := by
  have bounded (j : Nat) (_ : j < n) (m : Frame) (t : Config Node Edge)
      (hit : r.events.get? j = some (.send e m,t)) (h : Nat) (label : returnNumber m = some h) :
      h ≤ H := by
    have shape : ∃ f, m = .done h f := by cases m <;> simp_all [returnNumber]
    obtain ⟨f,rfl⟩ := shape
    obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ hit)
    change (node (r.stateAt j) (G.source e)).pending e = .done h f :: tail at head
    have loaded : reply .child h f ∈ (node (r.stateAt j) (G.source e)).pending e := by
      rw [head]
      exact List.mem_cons_self
    obtain ⟨p,_,_,_,_,origin⟩ := pending_reply_origin run .child loaded
    have cap := terminal_phase_caps_all_stamps run finish p (G.source e)
    rw [active_stamp run origin.2.1] at cap
    omega
  rw [bounded_tag_partition returnNumber H e n bounded]
  have each (h : Nat) (_ : h ∈ Finset.range (H+1)) :
      occurrences r (sentOn e (tagged returnNumber h)) n ≤ 1 := by
    have mark : tagged returnNumber h = returnTag h := by
      funext m
      cases m <;> simp [tagged,returnNumber,returnTag]
    rw [mark]
    exact return_send_count_le_one run e h n
  simpa using Finset.sum_le_sum each

variable [Fintype Edge]

omit [DecidableEq Node] in
private theorem count_only_on_support (accept : Frame → Bool) (support : Finset Edge) (n bound : Nat)
    (locations : ∀ j < n, ∀ e m t, r.events.get? j = some (.send e m,t) → accept m = true → e ∈ support)
    (perPort : ∀ e ∈ support, occurrences r (sentOn e accept) n ≤ bound) :
    occurrences r (countSent accept) n ≤ support.card * bound := by
  rw [sum_port_occurrences]
  have outside (e : Edge) (off : e ∉ support) : occurrences r (sentOn e accept) n = 0 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      have prev := ih (fun j early => locations j (early.trans (Nat.lt_succ_self k))) (fun e mem =>
        (Nat.le_add_right _ _).trans (perPort e mem))
      cases hit : r.events.get? k with
      | none => simpa [occurrences,hit] using prev
      | some event =>
        obtain ⟨a,t⟩ := event
        have zero : sentOn e accept a = 0 := by
          cases a <;> simp only [sentOn]
          case send d m =>
            by_contra! present
            have yes : d = e ∧ accept m = true := by by_contra off; simp [off] at present
            exact off (yes.1 ▸ locations k (Nat.lt_succ_self _) d m t hit yes.2)
        simp [occurrences,hit,prev,zero]
  rw [← Finset.sum_subset (s₁ := support) (s₂ := Finset.univ) (f := fun e => occurrences r (sentOn e accept) n)
    (Finset.subset_univ _) (fun e _ mem => outside e mem)]
  simpa [Nat.mul_comm] using Finset.sum_le_sum perPort

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem messages_partition (k : Nat) :
    occurrences r (countSent (fun _ => true)) k =
      occurrences r (countSent isExploration) k +
      occurrences r (countSent fun m => (phaseNumber m).isSome) k +
      occurrences r (countSent fun m => (returnNumber m).isSome) k +
      occurrences r (countSent isFinish) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [occurrences,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have balance : countSent (fun _ => true) a =
          countSent isExploration a + countSent (fun m => (phaseNumber m).isSome) a +
          countSent (fun m => (returnNumber m).isSome) a + countSent isFinish a := by
        cases a <;> simp [countSent]
        case send e frame => cases frame <;> rfl
      simp only [occurrences,hit,ih,balance]
      have shuffle (a b c d x y z w : Nat) :
          (a+b+c+d) + (x+y+z+w) = (a+x)+(b+y)+(c+z)+(d+w) := by omega
      exact shuffle _ _ _ _ _ _ _ _

variable [Fintype Node] [Countable Node] [Countable Edge]

/-- Prefix message bound for the actual layered BFS. The exploration part
costs at most two sends per directed port. Each final tree edge can contribute
one downward phase announcement, one upward return per phase, and one
downward finish notification. The final zero-based phase is eccentricity H. -/
theorem layered_bfs_message_bound
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {b H : Nat} (finish : RootFinishesAt r root b H) (k : Nat) :
    occurrences r (countSent (fun _ => true)) k ≤
      2 * Fintype.card Edge + (2 * (H+1) + 1) * (Fintype.card Node - 1) := by
  classical
  let tree := treePorts G (r.stateAt b)
  let reverseTree := tree.image G.reverse
  have downward (accept : Frame → Bool) (bound : Nat)
      (marked : ∀ m, accept m = true → flowsDown m = true)
      (perPort : ∀ e, occurrences r (sentOn e accept) k ≤ bound) :
      occurrences r (countSent accept) k ≤ tree.card * bound := by
    apply count_only_on_support accept tree k bound _ (fun e _ => perPort e)
    intro j _ e m t hit yes
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,downward_send_in_final_tree fair.1 live finish hit (marked m yes)⟩
  have phases := downward (fun m => (phaseNumber m).isSome) (H+1)
    (by intro m yes; cases m <;> simp_all [phaseNumber,flowsDown])
    (fun e => phase_count_bound fair finish e k)
  have fins := downward isFinish 1 (by intro m yes; cases m <;> simp_all [isFinish,flowsDown])
    (fun e => finish_send_count_le_one fair.1 e k)
  have returns : occurrences r (countSent fun m => (returnNumber m).isSome) k ≤ reverseTree.card * (H+1) := by
    apply count_only_on_support _ reverseTree k (H+1) _ (fun e _ => return_count_bound fair.1 finish e k)
    intro j _ e m t hit yes
    have shape : ∃ h f, m = .done h f := by cases m <;> simp_all [returnNumber]
    obtain ⟨h,f,rfl⟩ := shape
    have parent := upward_send_in_final_tree fair.1 live finish hit
    apply Finset.mem_image.mpr
    exact ⟨G.reverse e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,parent⟩,G.reverse_reverse e⟩
  have reversible : Function.Injective G.reverse := fun a b same => by
    have both := congrArg G.reverse same
    simpa only [G.reverse_reverse] using both
  have sizes : reverseTree.card = tree.card := Finset.card_image_of_injective _ reversible
  rw [sizes] at returns
  have treeBound := tree_ports_le_nonroot_count fair.1 b
  have exploration := exploration_messages_le_two_per_port fair.1 k
  rw [messages_partition]
  calc
    _ ≤ 2 * Fintype.card Edge + tree.card * (H+1) + tree.card * (H+1) + tree.card * 1 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add exploration phases) returns) fins
    _ = 2 * Fintype.card Edge + tree.card * (2 * (H+1) + 1) := by ring
    _ ≤ _ := Nat.add_le_add_left (by rw [Nat.mul_comm tree.card]; exact Nat.mul_le_mul_left _ treeBound) _

/-- The eccentricity-sensitive bound applies to every prefix of every
finite stop-free weakly fair run, using the actual terminal phase. -/
theorem fair_layered_bfs_messages
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      ∀ k, occurrences r (countSent (fun _ => true)) k ≤
        2 * Fintype.card Edge + (2 * (H+1) + 1) * (Fintype.card Node - 1) := by
  obtain ⟨b,H,finish⟩ := root_eventually_finishes fair live
  exact ⟨b,H,finish,terminal_phase_is_eccentricity fair.1 live finish,
    fun k => layered_bfs_message_bound fair live finish k⟩

end DistributedAlgorithms.LayeredBFS

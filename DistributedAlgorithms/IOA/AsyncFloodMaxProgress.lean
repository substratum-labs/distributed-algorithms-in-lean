import DistributedAlgorithms.IOA.AsyncFloodMaxHistory
import DistributedAlgorithms.IOA.AsyncFloodMaxCount

namespace DistributedAlgorithms.AsyncFloodMax

open IOA
open IOA.PointToPoint (Topology)
open scoped BigOperators

variable {Node Edge : Type} [Fintype Node] [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Topology Node Edge} {diameter : Nat} {uid : Node → Nat}
variable {s t : Config Node Edge} {a : Act Node Edge}

private def outbound (G : Topology Node Edge) (i : Node) : Finset Edge :=
  Finset.univ.filter fun e => G.source e = i

private def localWork (G : Topology Node Edge) (i : Node) (l : Local Edge) : Nat :=
  l.values.length + l.announced.toNat + (outbound G i).sum (fun e => l.sent e) +
    (inbound G i).sum (fun e => (l.incoming e).length)

private def progress (G : Topology Node Edge) (s : Config Node Edge) : Nat :=
  ∑ i, localWork G i (node s i)

private theorem sum_add_one {I : Type} [DecidableEq I] {domain : Finset I} {f g : I → Nat}
    {atIndex : I} (within : atIndex ∈ domain)
    (changed : f atIndex = g atIndex + 1)
    (other : ∀ j ∈ domain, j ≠ atIndex → f j = g j) :
    domain.sum f = domain.sum g+1 := by
  have point (j) (here : j ∈ domain) :
      f j = g j + if j = atIndex then 1 else 0 := by
    by_cases same : j = atIndex
    · subst j
      simpa using changed
    · simpa [same] using other j here same
  rw [Finset.sum_congr rfl point,Finset.sum_add_distrib]
  have one : domain.sum (fun j => if j = atIndex then (1 : Nat) else 0) = 1 := by
    rw [Finset.sum_eq_single atIndex]
    · simp
    · intro j _ different
      simp [different]
    · intro absent
      exact (absent within).elim
  rw [one]

private theorem local_work_step (move : Move G diameter uid s a t) (ok : HistoryOK G diameter uid s)
    (live : ∀ i, a ≠ .stop i) :
    localWork G (actingNode G a) (node t (actingNode G a)) =
      localWork G (actingNode G a) (node s (actingNode G a))+1 := by
  have taken := acting_step move
  cases a <;> simp only [actingNode,localStep] at taken ⊢
  case invoke _ x => exact x.elim
  case stop i => exact (live i rfl).elim
  case internal i c =>
    rw [taken.2.2.2.2]
    simp only [localWork,List.length_append,List.length_singleton]
    omega
  case respond i b =>
    rw [taken.2.2.2.2.2]
    have notYet := taken.2.2.1
    simp [localWork,notYet,Bool.toNat,Nat.add_assoc,Nat.add_comm]
  case send e m =>
    rw [taken.2.2.2.2.2]
    have enlarged : (outbound G (G.source e)).sum
        (Function.update (node s (G.source e)).sent e (m.round+1)) =
        (outbound G (G.source e)).sum (fun d => (node s (G.source e)).sent d)+1 := by
      apply sum_add_one (atIndex := e) (by simp [outbound])
      · rw [Function.update_self,taken.2.2.2.1]
      · intro d _ diff
        rw [Function.update_of_ne diff]
    simp only [localWork,enlarged]
    omega
  case receive e m =>
    rw [taken.2,store_of_running _ _ _ (ok.running (G.target e))]
    have enlarged : (inbound G (G.target e)).sum
        (fun d => (Function.update (node s (G.target e)).incoming e
          ((node s (G.target e)).incoming e++[m]) d).length) =
        (inbound G (G.target e)).sum (fun d => ((node s (G.target e)).incoming d).length)+1 := by
      apply sum_add_one (atIndex := e) (by simp [inbound])
      · simp
      · intro d _ diff
        rw [Function.update_of_ne diff]
    simp only [localWork,enlarged,Nat.add_assoc]

private theorem progress_step (move : Move G diameter uid s a t) (ok : HistoryOK G diameter uid s)
    (live : ∀ i, a ≠ .stop i) : progress G t = progress G s+1 := by
  unfold progress
  apply sum_add_one (atIndex := actingNode G a) (Finset.mem_univ _)
  · exact local_work_step move ok live
  · intro j _ different
    rw [other_node move different.symm]

private theorem progress_bounded {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (live : NoStops r) (k : Nat) :
    progress G (r.stateAt k) ≤
      Fintype.card Node * (diameter+2 + 2*(Fintype.card Edge*diameter)) := by
  have ok := history_ok run live k
  have cap := (send_cursor_accounting run k).2
  unfold progress
  apply Finset.sum_le_card_nsmul
  intro i _
  have valBound : (node (r.stateAt k) i).values.length ≤ diameter+1 := by
    obtain ⟨n,valid,value⟩ := ok.rounds i
    rw [value,prefix_length]
    omega
  have sentBound (e : Edge) (member : e ∈ outbound G i) :
      (node (r.stateAt k) i).sent e ≤ diameter := by
    have whereSent : G.source e = i := by simpa [outbound] using member
    subst i
    exact cap e
  have recvBound (e : Edge) (member : e ∈ inbound G i) :
      ((node (r.stateAt k) i).incoming e).length ≤ diameter := by
    have whereReceived : G.target e = i := by simpa [inbound] using member
    subst i
    have lengths := congrArg List.length (ok.sentShape e)
    simp only [List.length_append,prefix_length] at lengths
    have capped := cap e
    change (node (r.stateAt k) (G.source e)).sent e ≤ diameter at capped
    omega
  have cardOut : (outbound G i).card ≤ Fintype.card Edge := Finset.card_le_univ _
  have cardIn : (inbound G i).card ≤ Fintype.card Edge := Finset.card_le_univ _
  have sentTotal := (Finset.sum_le_card_nsmul _ _ _ sentBound).trans
    (Nat.mul_le_mul_right diameter cardOut)
  have recvTotal := (Finset.sum_le_card_nsmul _ _ _ recvBound).trans
    (Nat.mul_le_mul_right diameter cardIn)
  have outputBound : (node (r.stateAt k) i).announced.toNat ≤ 1 := by
    cases (node (r.stateAt k) i).announced <;> decide
  change (outbound G i).sum (fun e => (node (r.stateAt k) i).sent e) ≤ _ at sentTotal
  unfold localWork
  omega

/-- A stop-free execution makes only finitely many round advances, sends,
deliveries and reports. Each of its events increases an actual state count. -/
theorem eventually_no_events {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (live : NoStops r) :
    ∃ k, ∀ j ≥ k, r.events.get? j = none := by
  classical
  let total (k : Nat) := progress G (r.stateAt k)
  let attained (x : Nat) := ∃ k, total k = x
  have bound := progress_bounded run live
  obtain ⟨k,atMax⟩ := Nat.findGreatest_spec (P := attained) (bound 0) ⟨0,rfl⟩
  have step (j : Nat) : total (j+1) = total j + (r.events.get? j).isSome.toNat := by
    cases hit : r.events.get? j with
    | none => simp [total,Path.stateAt,hit]
    | some event =>
      obtain ⟨a,t⟩ := event
      unfold total
      rw [Path.poststate hit]
      have noStop (i : Node) (stop : a = .stop i) : False := live j i t (stop ▸ hit)
      exact progress_step (run.2 _ _ _ hit) (history_ok run live j) noStop
  have mono : Monotone total := monotone_nat_of_le_succ (fun j => by rw [step]; omega)
  refine ⟨k,fun j fits => ?_⟩
  by_contra! seen
  have maxBound : total (j+1) ≤ total k := by
    rw [atMax]
    exact Nat.le_findGreatest (P := attained) (bound (j+1)) ⟨_,rfl⟩
  have first := mono fits
  have grows := step j
  cases actual : r.events.get? j with
  | none => exact seen actual
  | some e => simp [actual] at grows; omega

omit [Fintype Node] [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem state_stays_after {r : Path (Config Node Edge) (Act Node Edge)} {k j : Nat}
    (cut : ∀ a ≥ k, r.events.get? a = none) (later : k ≤ j) :
    r.stateAt j = r.stateAt k := by
  induction later with
  | refl => rfl
  | @step a le prior => simp [Path.stateAt,cut a le,prior]

theorem eventually_quiescent {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G diameter uid)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.stateAt j = r.stateAt k) ∧
      ∀ task, ¬ (tasks G diameter uid).Enabled task (r.stateAt k) := by
  obtain ⟨k,cut⟩ := eventually_no_events fair.1 live
  refine ⟨k,fun _ later => state_stays_after cut later,?_⟩
  intro task enabled
  rcases fair.2 task with occurs | disabled
  · obtain ⟨j,later,a,t,hit,_⟩ := occurs k
    rw [cut j later] at hit
    contradiction
  · obtain ⟨j,later,off⟩ := disabled k
    rw [state_stays_after cut later] at off
    exact off enabled

end DistributedAlgorithms.AsyncFloodMax

import DistributedAlgorithms.IOA.AsyncLCRSafety
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find

/-! Message accounting for asynchronous LCR on actual FIFO executions. -/
namespace DistributedAlgorithms.AsyncLCR

open scoped BigOperators

def smallerCount {n : Nat} (uid : Fin n → Nat) (i : Fin n) : Nat :=
  (Finset.univ.filter (fun j => uid j < uid i)).card

theorem total_rank_budget {n : Nat} (uid : Fin n → Nat) (distinct : Function.Injective uid) :
    (∑ i, (smallerCount uid i + 1)) = n * (n + 1) / 2 := by
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => uid p.1 < uid p.2)
  have pairCount : pairs.card = n.choose 2 := by
    let : LinearOrder (Fin n) := LinearOrder.lift' uid distinct
    have h := Fintype.card_product_filter_lt (α := Fin n)
    rw [Fintype.card_fin] at h
    exact h
  have fiber (i : Fin n) :
      (pairs.filter (fun p => p.2 = i)).card = smallerCount uid i := by
    let put : Fin n ↪ Fin n × Fin n := ⟨fun j => (j,i), fun _ _ h => congrArg Prod.fst h⟩
    have image : pairs.filter (fun p => p.2 = i) =
        (Finset.univ.filter (fun j => uid j < uid i)).map put := by
      ext ⟨j,k⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨less, rfl⟩
        exact ⟨j, by simp [less], rfl⟩
      · rintro ⟨a, ha, eq⟩
        change (a,i) = (j,k) at eq
        have first : a = j := congrArg Prod.fst eq
        have second : i = k := congrArg Prod.snd eq
        subst j
        subst k
        exact ⟨ha, rfl⟩
    rw [image, Finset.card_map]
    rfl
  have sum : (∑ i, smallerCount uid i) = pairs.card := by
    simp_rw [← fiber]
    simpa using Finset.sum_card_fiberwise_eq_card_filter pairs Finset.univ Prod.snd
  rw [Finset.sum_add_distrib, sum, pairCount, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one]
  cases n with
  | zero => decide
  | succ k =>
    rw [Nat.choose_two_right]
    have expand : (k+1) * (k+1+1) = (k+1) * k + 2 * (k+1) := by
      rw [show k+1+1=k+2 by omega, Nat.mul_add, Nat.mul_comm (k+1) 2]
    rw [expand]
    simp only [Nat.add_sub_cancel]
    omega

open DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n]

theorem offset_injective (i : Fin n) {k l : Nat} (hk : k < n) (hl : l < n)
    (same : advance i k = advance i l) : k = l := by
  have impossible {a b : Nat} (h : a < b) (hb : b < n)
      (eq : advance i a = advance i b) : False := by
    apply before_lap_ne (advance i a) (k := b-a) (by omega) (by omega)
    rw [advance_add, show a + (b-a) = b by omega, ← eq]
  rcases Nat.lt_trichotomy k l with lt | eq | gt
  · exact (impossible lt hl same).elim
  · exact eq
  · exact (impossible gt hk same.symm).elim

noncomputable def tagOffset (uid : Fin n → Nat) (v : Nat) (i : Fin n) : Nat := by
  classical
  exact if h : TagPath uid v i then h.choose_spec.choose else 0

theorem tagOffset_eq {uid : Fin n → Nat} (distinct : Function.Injective uid)
    {v : Nat} {i origin : Fin n} {k : Nat}
    (bound : k < n) (value : uid origin = v) (atNode : advance origin k = i)
    (smaller : ∀ j, 0 < j → j ≤ k → uid (advance origin j) < v) :
    tagOffset uid v i = k := by
  classical
  unfold tagOffset
  split
  next found =>
    obtain ⟨inside, id, atFound, _⟩ := found.choose_spec.choose_spec
    have originEq := distinct (id.trans value.symm)
    have adjust := congrArg (fun o => advance o found.choose_spec.choose) originEq
    exact offset_injective origin inside bound (adjust.symm.trans (atFound.trans atNode.symm))
  next missing => exact (missing ⟨origin,k,bound,value,atNode,smaller⟩).elim

/-- A strict prefix of a tag's route uses distinct smaller identifiers. -/
theorem offset_le_smaller {uid : Fin n → Nat} {origin : Fin n} {k : Nat}
    (bound : k < n) (path : ∀ j, 0 < j → j ≤ k → uid (advance origin j) < uid origin) :
    k ≤ smallerCount uid origin := by
  let visit : Fin k ↪ Fin n :=
    ⟨fun i => advance origin (i.val+1), by
      intro a b eq
      have ha := a.isLt
      have hb := b.isLt
      have sameOffset := offset_injective origin (show a.val+1 < n by omega)
        (show b.val+1 < n by omega) eq
      exact Fin.ext (by omega)⟩
  have included : Finset.univ.map visit ⊆ Finset.univ.filter (fun i => uid i < uid origin) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    have within := j.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, path (j.val+1) (by omega) (by omega)⟩
  simpa [smallerCount] using Finset.card_le_card included

def lowerCount (uid : Fin n → Nat) (v : Nat) : Nat :=
  (Finset.univ.filter (fun i => uid i < v)).card

noncomputable def pendingFuel (uid : Fin n → Nat) (i : Fin n) (v : Nat) : Nat :=
  lowerCount uid v + 1 - tagOffset uid v i

noncomputable def wireFuel (uid : Fin n → Nat) (i : Fin n) (v : Nat) : Nat :=
  lowerCount uid v - tagOffset uid v i

theorem send_consumes_one {uid : Fin n → Nat} (distinct : Function.Injective uid)
    {i : Fin n} {v : Nat} (tag : TagPath uid v i) :
    pendingFuel uid i v = wireFuel uid i v + 1 := by
  obtain ⟨origin, k, inside, h, reaches, between⟩ := tag
  have rank := offset_le_smaller (uid := uid) (origin := origin) inside
    (fun j lo hi => h.symm ▸ between j lo hi)
  have offset := tagOffset_eq distinct inside h reaches between
  have count : smallerCount uid origin = lowerCount uid v := by
    unfold smallerCount lowerCount
    rw [h]
  rw [count] at rank
  simp only [pendingFuel, wireFuel, offset]
  omega

theorem forwarding_preserves_fuel {uid : Fin n → Nat} (distinct : Function.Injective uid)
    {i : Fin n} {v : Nat} (tag : TagPath uid v i) (larger : uid (advance i 1) < v) :
    pendingFuel uid (advance i 1) v = wireFuel uid i v := by
  obtain ⟨origin, k, inside, h, reaches, between⟩ := tag
  have next : advance origin (k + 1) = advance i 1 := by rw [← advance_add, reaches]
  have bound : k + 1 < n := by
    by_contra! wrong
    have lap : k + 1 = n := by omega
    rw [lap, advance_lap] at next
    rw [← next, h] at larger
    omega
  have onward (j : Nat) (positive : 0 < j) (before : j ≤ k+1) :
      uid (advance origin j) < v := by
    by_cases earlier : j ≤ k
    · exact between j positive earlier
    · rwa [show j=k+1 by omega, next]
  have there := tagOffset_eq distinct bound h next onward
  have here := tagOffset_eq distinct inside h reaches between
  simp only [pendingFuel, wireFuel, there, here]
  omega


open IOA

variable {uid : Fin n → Nat}

private noncomputable def nodeCredit (uid : Fin n → Nat) (s : Config n) (i : Fin n) : Nat :=
  ((node s i).pending.map (pendingFuel uid i)).sum

private noncomputable def linkCredit (uid : Fin n → Nat) (s : Config n) (i : Fin n) : Nat :=
  ((queue s i).map (wireFuel uid i)).sum

/-- Credits for every occurrence in every outbound and in-transit queue. -/
noncomputable def potential (uid : Fin n → Nat) (s : Config n) : Nat :=
  (∑ i, nodeCredit uid s i) + ∑ i, linkCredit uid s i

omit [NeZero n] in
private theorem sum_except (f g : Fin n → Nat) (i : Fin n)
    (agree : ∀ j, j ≠ i → f j = g j) :
    (∑ j, f j) + g i = (∑ j, g j) + f i := by
  have eq : ∑ j ∈ (Finset.univ.erase i), f j = ∑ j ∈ (Finset.univ.erase i), g j := by
    apply Finset.sum_congr rfl
    intro j mem
    exact agree j (Finset.mem_erase.mp mem).1
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i),
    ← Finset.sum_erase_add _ g (Finset.mem_univ i), eq]
  omega

private theorem initial_potential (distinct : Function.Injective uid) {s : Config n}
    (init : (network uid).initial s) : potential uid s = n * (n+1) / 2 := by
  have localCredit (i : Fin n) : nodeCredit uid s i = smallerCount uid i + 1 := by
    have start : node s i = ⟨[uid i], .searching⟩ := init (.inl i)
    have offset : tagOffset uid (uid i) i = 0 :=
      tagOffset_eq distinct (Nat.pos_of_ne_zero (NeZero.ne n)) rfl (advance_zero i) (by omega)
    simp [nodeCredit, start, pendingFuel, offset, lowerCount, smallerCount]
  have inFlight (i : Fin n) : linkCredit uid s i = 0 := by
    have empty : queue s i = [] := init (.inr i)
    simp [linkCredit, empty]
  simp [potential, localCredit, inFlight, total_rank_budget uid distinct]

private theorem send_potential (distinct : Function.Injective uid) {s t : Config n}
    {e : Fin n} {v : Nat} (safe : Safe uid s)
    (step : (network uid).step s (.send e v) t) :
    potential uid s = potential uid t + 1 := by
  have nodeSend := (send_node step).2.1
  have tag := safe.1 e |>.1 v (by rw [nodeSend]; exact List.mem_cons_self)
  have budget : nodeCredit uid s e = pendingFuel uid e v + nodeCredit uid t e := by
    simp [nodeCredit, nodeSend]
  have linkBudget : linkCredit uid t e = linkCredit uid s e + wireFuel uid e v := by
    simp [linkCredit, send_queue step, List.sum_append]
  have endpoints := sum_except (nodeCredit uid s) (nodeCredit uid t) e
    (fun j ne => by rw [nodeCredit, nodeCredit, other_node step ne])
  have links := sum_except (linkCredit uid s) (linkCredit uid t) e
    (fun j ne => by rw [linkCredit, linkCredit, other_queue step (by simp [messagesOn, Ne.symm ne])])
  have token := send_consumes_one distinct tag
  unfold potential
  omega

private theorem receive_potential (distinct : Function.Injective uid) {s t : Config n}
    {e : Fin n} {v : Nat} (safe : Safe uid s)
    (step : (network uid).step s (.receive e v) t) :
    potential uid t ≤ potential uid s := by
  have head := receive_queue step
  have tag := safe.2 e v (by rw [head]; exact List.mem_cons_self)
  have linkBudget : linkCredit uid s e = wireFuel uid e v + linkCredit uid t e := by
    simp [linkCredit, head]
  let i := advance e 1
  have budget : nodeCredit uid t i ≤ nodeCredit uid s i + wireFuel uid e v := by
    unfold nodeCredit
    have update : node t i = incoming (uid i) v (node s i) := receive_node step
    rw [update]
    unfold incoming
    split
    · omega
    split
    next larger =>
      have token : pendingFuel uid i v = wireFuel uid e v :=
        forwarding_preserves_fuel distinct tag larger
      simp [List.sum_append, token]
    split <;> simp
  have endpoints := sum_except (nodeCredit uid s) (nodeCredit uid t) i
    (fun j ne => by rw [nodeCredit, nodeCredit, other_node step ne])
  have links := sum_except (linkCredit uid s) (linkCredit uid t) e
    (fun j ne => by rw [linkCredit, linkCredit, other_queue step (by simp [messagesOn, Ne.symm ne])])
  unfold potential
  omega

private theorem respond_potential {s t : Config n} {i : Fin n}
    (step : (network uid).step s (.respond i ()) t) :
    potential uid t = potential uid s := by
  have endpoints (j : Fin n) : nodeCredit uid t j = nodeCredit uid s j := by
    by_cases eq : j = i
    · subst j
      simp [nodeCredit, (respond_node step).2]
    · rw [nodeCredit, nodeCredit, other_node step eq]
  have links (j : Fin n) : linkCredit uid t j = linkCredit uid s j := by
    rw [linkCredit, linkCredit, other_queue step rfl]
  simp [potential, endpoints, links]

private theorem stop_potential {s t : Config n} {i : Fin n}
    (step : (network uid).step s (.stop i) t) :
    potential uid t = potential uid s := by
  have endpoints (j : Fin n) : nodeCredit uid t j = nodeCredit uid s j := by
    by_cases eq : j = i
    · subst j
      simp [nodeCredit, stop_node step]
    · rw [nodeCredit, nodeCredit, other_node step eq]
  have links (j : Fin n) : linkCredit uid t j = linkCredit uid s j := by
    rw [linkCredit, linkCredit, other_queue step rfl]
  simp [potential, endpoints, links]

/-- One unit is charged for each actual send, and no other action increases
the total credit. Applies at every boundary of any initialized execution. -/
theorem sends_add_potential_le (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (k : Nat) :
    PointToPoint.sendCount r k + potential uid (r.stateAt k) ≤ n * (n+1) / 2 := by
  induction k with
  | zero =>
    change 0 + potential uid r.start ≤ n * (n+1) / 2
    rw [initial_potential distinct run.1, Nat.zero_add]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [PointToPoint.sendCount, Word.count_succ, Path.stateAt, hit] using ih
    | some event =>
      rcases event with ⟨action, t⟩
      have step := run.2 k action t hit
      have safe := (ring_safe distinct).stateAt run k
      rw [Path.poststate hit]
      cases action with
      | invoke _ x | internal _ x => exact x.elim
      | send e v =>
        rw [PointToPoint.sendCount_at_send hit]
        have credit := send_potential distinct safe step
        omega
      | receive e v =>
        have credit := receive_potential distinct safe step
        simp only [PointToPoint.sendCount, Word.count_succ, hit,
          Option.bind_some, Option.isSome_none, Bool.false_eq_true, ite_false,
          Nat.add_zero] at *
        omega
      | respond i u =>
        cases u
        have credit := respond_potential step
        simpa [PointToPoint.sendCount, Word.count_succ, hit, credit] using ih
      | stop i =>
        have credit := stop_potential step
        simpa [PointToPoint.sendCount, Word.count_succ, hit, credit] using ih

/-- The asynchronous send count is bounded by the same triangular expression
as in the synchronous analysis. No fairness or absence-of-stops premise is used. -/
theorem sends_le_triangular (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (k : Nat) :
    PointToPoint.sendCount r k ≤ n * (n+1) / 2 :=
  (Nat.le_add_right ..).trans (sends_add_potential_le distinct run k)

/-- The bound also rules out infinitely many send events in an infinite path. -/
theorem eventually_no_sends (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) :
    ∃ first, ∀ j ≥ first, ∀ i v s, r.events.get? j ≠ some (.send i v, s) := by
  classical
  let count := PointToPoint.sendCount r
  let reached := fun k => ∃ j, count j = k
  have bound (j : Nat) : count j ≤ n * (n+1) / 2 := sends_le_triangular distinct run j
  obtain ⟨first, highest⟩ := Nat.findGreatest_spec (P := reached) (bound 0) ⟨0, rfl⟩
  have largest (j : Nat) : count j ≤ count first := by
    rw [highest]
    exact Nat.le_findGreatest (P := reached) (bound j) ⟨j, rfl⟩
  refine ⟨first, ?_⟩
  intro j le i v s hit
  have mono : count first ≤ count j :=
    Word.rank_mono _ le
  have next : count (j+1) = count j + 1 := PointToPoint.sendCount_at_send hit
  have last := largest (j+1)
  omega

end DistributedAlgorithms.AsyncLCR

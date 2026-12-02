import DistributedAlgorithms.MutualExclusion.PetersonNP
import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring

/-! Lynch §10.5.2, Theorem 10.16. Boundaries, including the witnesses used
to synchronize the peers, are ordered by event index.

From any polling instruction a round of cost R = (n+2)ℓ either wins or
reads its own name from turn. If no win occurs by the claimed deadline,
turn must therefore keep naming the requester while there is still time
for another round. Each peer then reaches a low flag or a pending turn
write within D = R + T + c + ℓ. The maximum of those witness indices
starts a scan. A high read forces the peer's pending turn write within ℓ.
Including the initial writes and the service after advancing gives
2ℓ + (D + R + ℓ + R) + T = 2T + c + (3n+10)ℓ. -/
namespace DistributedAlgorithms.MutualExclusion.PetersonNP

open IOA
open scoped NNReal

variable {m : Nat} {U : Collection (signature m)}
private abbrev Run (U : Collection (signature m)) := Path (Config U) (Label (signature m))
variable {P : TaskPartition (closed (machine m) U)} {r : Run U}
    {time : Nat → ℝ≥0} {ℓ c : Duration}

private abbrev pc (r : Run U) (s : Nat) := localPC (r.stateAt s)
private abbrev owner (r : Run U) (s : Nat) := turns (r.stateAt s)
private abbrev flag (r : Run U) (s : Nat) := flags (r.stateAt s)

private theorem grant_of_entry (run : r.IsExecution (closed (machine m) U)) {s i}
    (old : At r s i ≠ .critical) (held : At r (s+1) i = .critical) :
    ReplyAt r s i .grant := by
  cases e : r.events.get? s with
  | none => exact (old (by simpa [At,Path.stateAt,e] using held)).elim
  | some ev =>
    obtain ⟨⟨a,op⟩,t⟩ := ev
    have st := run.2 _ _ _ e
    rw [At,Path.poststate e] at held
    by_cases eq : i = a
    · subst a
      have cy := (reachable_cyclic (reachable_at run s) st).1
      cases op with
      | port d b => cases d with
        | input => cases b <;> cases cy.2.symm.trans held
        | output => cases b with
          | grant => exact ⟨t,e⟩
          | done => cases cy.2.symm.trans held
      | _ => exact (old (cy.symm.trans held)).elim
    · exact (old ((congrArg U.region (st.2.2 i eq)).symm.trans held)).elim

private theorem current_grant (run : r.IsExecution (closed (machine m) U)) {s i}
    (held : At r s i = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∀ k, g < k → k < s → ¬ RequestAt r k i .release := by
  induction s with
  | zero => cases (U.remainder (run.1.2 i)).symm.trans held
  | succ s ih =>
    by_cases old : At r s i = .critical
    · obtain ⟨g,gs,h,stay⟩ := ih old
      refine ⟨g, by omega, h, ?_⟩
      intro k lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact stay k lo lt
      · rintro ⟨t,e⟩
        rw [At,Path.poststate e] at held
        cases ((U.sends (run.2 _ _ _ e).2.1).2).symm.trans held
    · exact ⟨s,by omega,grant_of_entry run old held,fun _ lo hi => by omega⟩

/-- The prefix grant opening a current residence and its own first-return deadline. -/
theorem current_residence_deadline (run : r.IsExecution (closed (machine m) U))
    (returns : TimedReturns r time c) {s i}
    (held : localPC (r.stateAt s) i = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∃ j ≥ s,
      FirstFrom (fun k => RequestAt r k i .release) (g+1) j ∧
      time (j+1) ≤ time (g+1) + c.val := by
  have reg := ((reachable_invariant (reachable_at run s)).aligned i).2.1
  obtain ⟨g,gs,hit,stay⟩ := current_grant run (reg.trans (congrArg PC.region held))
  obtain ⟨j,first,due⟩ := returns g i hit
  exact ⟨g,gs,hit,j,le_of_not_gt (fun lt => stay j first.1 lt first.2.1),first,due⟩

private theorem projected (run : r.IsExecution (closed (machine m) U)) (s : Nat) :
    ∃ a, Move a (owner r s) (flag r s) (pc r s a) (pc r (s+1) a) (owner r (s+1)) ∧
      ∀ j, j ≠ a → pc r (s+1) j = pc r s j := by
  cases e : r.events.get? s with
  | none => simp only [pc,owner,Path.stateAt,e]; exact ⟨0,.idle _,fun _ _ => trivial⟩
  | some ev =>
    obtain ⟨⟨a,op⟩,t⟩ := ev
    have st := run.2 _ _ _ e
    simp only [pc,owner,Path.poststate e]
    exact ⟨a,(simulate_step (reachable_invariant (reachable_at run s)).aligned st).1,
      fun j ne => congrArg Local.pc (st.1.2 j ne)⟩

private theorem access_changes {i : Id m} {x} (a : Access i x) {p : PC m}
    (ready : a.ready p) (v : x.Value) : (a.result p v).1 ≠ p := by
  cases a with
  | setFlag => obtain ⟨k,rfl⟩ := ready; simp [Access.result]
  | reset => subst p; simp [Access.result]
  | setTurn k => subst p; simp [Access.result]
  | checkTurn k => subst p; simp [Access.result,advance]; split_ifs <;> simp
  | checkFlag j =>
    obtain ⟨k,S,rfl,_,fresh⟩ := ready
    by_cases low : v.val ≤ k.val
    · by_cases full : insert j S = Finset.univ
      · by_cases next : k.val < m <;> simp [Access.result,PC.level,PC.seen,low,full,advance,next]
      · simp [Access.result,PC.level,PC.seen,low,full,fresh]
    · simp [Access.result,PC.level,low]

private theorem owned_changes (run : r.IsExecution (closed (machine m) U)) {s i}
    (hit : r.EventAt (Owned i) s) : pc r (s+1) i ≠ pc r s i := by
  obtain ⟨⟨a,op⟩,t,e,eq,h⟩ := hit
  change a = i at eq
  subst a
  have st := run.2 _ _ _ e
  simp only [pc,Path.poststate e]
  cases op with
  | internal a => exact nomatch a
  | user => cases h
  | port d b => cases d with
    | input => cases h
    | output =>
      have cy := (reachable_cyclic (reachable_at run s) st).1
      have before := ((reachable_invariant (reachable_at run s)).aligned i).2.1
      have after := ((simulate_step (reachable_invariant (reachable_at run s)).aligned st).2 i).2.1
      intro same
      have bad := cy.1.symm.trans (before.trans ((congrArg PC.region same.symm).trans
        (after.symm.trans cy.2)))
      cases b <;> cases bad
  | access x a =>
    obtain ⟨ready,out,_⟩ := st.1.1
    change (t.1.proc i,t.1.heap x) = a.perform _ _ at out
    change Register m at x
    change Access i x at a
    change a.ready (localPC (r.stateAt s) i) at ready
    rw [((reachable_invariant (reachable_at run s)).aligned i).2.2] at out
    have post := (Prod.mk.inj (out.trans (a.perform_encode _ ready _))).1
    have decode := (congrArg Local.pc post).trans (PC.decode_encode _)
    exact fun eq => access_changes a ready _ (decode.symm.trans eq)

/-- Take the first change of the active instruction. Other actors may change
the heap before this read, so its guard is evaluated at boundary j. -/
private theorem next_change (run : r.IsExecution (closed (machine m) U))
    (steps : ProcessTiming P r time ℓ) {s i p} (start : pc r s i = p) (on : Active p.region) :
    ∃ j ≥ s, (∀ l, s ≤ l → l ≤ j → pc r l i = p) ∧ pc r (j+1) i ≠ p ∧
      Move i (owner r j) (flag r j) p (pc r (j+1) i) (owner r (j+1)) ∧
      time (j+1) ≤ time s + ℓ.val := by
  classical
  have reg := ((reachable_invariant (reachable_at run s)).aligned i).2.1
  have active : Active (At r s i) := by
    change Active (regionAt U _ _)
    rw [reg.trans (congrArg PC.region start)]
    exact on
  obtain ⟨b,sb,hit,due⟩ := steps.2 s i active
  have change := owned_changes run hit
  have ex : ∃ k, s ≤ k ∧ pc r k i ≠ p := by
    by_cases h : pc r b i = p
    · exact ⟨b+1,by omega,fun eq => change (eq.trans h.symm)⟩
    · exact ⟨b,sb,h⟩
  have spec := Nat.find_spec ex
  have first (j) (h : j < Nat.find ex) := Nat.find_min ex h
  have strict : s < Nat.find ex := lt_of_le_of_ne spec.1 (fun eq => spec.2 (eq ▸ start))
  have bound : Nat.find ex ≤ b+1 := by
    by_contra! bad
    exact change ((of_not_not (fun h => first _ bad ⟨by omega,h⟩)).trans
      (of_not_not (fun h => first _ (by omega) ⟨sb,h⟩)).symm)
  generalize idx : Nat.find ex = v at *
  cases v with
  | zero => omega
  | succ j =>
    have pre : pc r j i = p := by_contra fun h => first _ (by omega) ⟨by omega,h⟩
    obtain ⟨a,mv,frame⟩ := projected run j
    have eq : i = a := by_contra fun ne => spec.2 ((frame i ne).trans pre)
    subst a
    exact ⟨j,by omega,fun l lo hi => by_contra fun ne => first l (by omega) ⟨lo,ne⟩,
      spec.2,pre ▸ mv,(steps.1.mono bound).trans due⟩

private structure Schedule (P : TaskPartition (closed (machine m) U)) (r : Run U)
    (time : Nat → ℝ≥0) (ℓ c : Duration) : Prop where
  run : r.IsExecution (closed (machine m) U)
  steps : ProcessTiming P r time ℓ
  returns : TimedReturns r time c

private abbrev Within (time : Nat → ℝ≥0) (s : Nat) (B : ℝ≥0) (target : Nat → Prop) :=
  ∃ u ≥ s, target u ∧ time u ≤ time s + B

private def Poll (q : Level m) (p : PC m) := (∃ S, p = .checkFlag q S) ∨ p = .checkTurn q
private abbrev WonAt (r : Run U) (i : Id m) (q : Level m) (u : Nat) := pc r u i = advance q
private abbrev HighRead (r : Run U) (i : Id m) (q : Level m) (s u : Nat) :=
  ∃ b ≥ s, u = b+1 ∧ pc r u i = .checkTurn q ∧ ∃ j ≠ i, q.val < (flag r b j).val
private abbrev N (m : Nat) : ℝ≥0 := (m : ℝ≥0) + 2

private theorem flag_read {i : Id m} {q : Level m} {S o f p v}
    (mv : Move i o f (.checkFlag q S) p v) (diff : p ≠ .checkFlag q S) :
    p = advance q ∨ (p = .checkTurn q ∧ ∃ j ∉ S, q.val < (f j).val) ∨
    ∃ j ∉ S, p = .checkFlag q (insert j S) := by
  cases mv with
  | idle => exact (diff rfl).elim
  | last => exact .inl rfl
  | busy _ _ j fresh high => exact .inr (.inl ⟨rfl,_,fresh,high⟩)
  | more _ _ j fresh _ _ => exact .inr (.inr ⟨_,fresh,rfl⟩)

private theorem scan_aux (H : Schedule P r time ℓ c) (fuel : Nat) {s i q S}
    (start : pc r s i = .checkFlag q S) (enough : m+2 - S.card < fuel) :
    Within time s (fuel * ℓ.val) (fun u => WonAt r i q u ∨ HighRead r i q s u) := by
  induction fuel generalizing s S with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨b,sb,_,diff,mv,due⟩ := next_change H.run H.steps start (.inl rfl)
    have one : time (b+1) ≤ time s + (fuel+1 : Nat) * ℓ.val := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]; exact le_trans due (by
        simp)
    rcases flag_read mv diff with won | ⟨turn,j,fresh,high⟩ | ⟨j,fresh,post⟩
    · exact ⟨b+1,by omega,.inl won,one⟩
    · have ok := (reachable_invariant (reachable_at H.run s)).scan i
      change ScanOK i (pc r s i) at ok
      rw [start] at ok
      exact ⟨b+1,by omega,.inr ⟨b,sb,rfl,turn,j,fun eq => fresh (eq ▸ ok.1),high⟩,one⟩
    · have card : (insert j S).card ≤ m+2 := by simpa using (insert j S).card_le_univ
      rw [Finset.card_insert_of_notMem fresh] at card
      obtain ⟨u,bu,hit,finish⟩ := ih post (by rw [Finset.card_insert_of_notMem fresh]; omega)
      refine ⟨u,by omega,?_,?_⟩
      · rcases hit with won | ⟨b',bb',rest⟩
        · exact .inl won
        · exact .inr ⟨b',by omega,rest⟩
      · rify [← NNReal.coe_le_coe] at due finish ⊢; linarith only [due,finish]

private theorem scan (H : Schedule P r time ℓ c) {s i q S}
    (start : pc r s i = .checkFlag q S) :
    Within time s ((N m+1)*ℓ.val) (fun u => WonAt r i q u ∨ HighRead r i q s u) := by
  simpa only [N,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using scan_aux H (m+2+1) start (by omega)

private theorem turn_read {i : Id m} {q : Level m} {p o f v}
    (mv : Move i o f (.checkTurn q) p v) (diff : p ≠ .checkTurn q) :
    p = advance q ∨ (o q = i ∧ p = .checkFlag q {i}) := by
  cases mv with
  | idle => exact (diff rfl).elim
  | pass => exact .inl rfl
  | retry _ mine => exact .inr ⟨mine,rfl⟩

/-- One polling round either wins or reads its own name from turn. -/
private theorem round_end (H : Schedule P r time ℓ c) {s i q} (start : Poll q (pc r s i)) :
    Within time s ((N m+2)*ℓ.val) (fun u => WonAt r i q u ∨ owner r u q = i) := by
  have check {b} (sb : s ≤ b) (atTurn : pc r b i = .checkTurn q)
      (bound : time b ≤ time s + (N m+1)*ℓ.val) :
      Within time s ((N m+2)*ℓ.val) (fun u => WonAt r i q u ∨ owner r u q = i) := by
    obtain ⟨j,bj,_,diff,mv,due⟩ := next_change H.run H.steps atTurn (.inl rfl)
    have endDue : time (j+1) ≤ time s + (N m+2)*ℓ.val := by
      rify [← NNReal.coe_le_coe] at due bound ⊢
      linarith only [due,bound]
    rcases turn_read mv diff with win | ⟨mine,_⟩
    · exact ⟨j+1,by omega,.inl win,endDue⟩
    · exact ⟨j,by omega,.inr mine,(H.steps.1.mono (Nat.le_succ j)).trans endDue⟩
  rcases start with ⟨S,atScan⟩ | atTurn
  · obtain ⟨u,su,win | ⟨_,_,_,atTurn,_⟩,due⟩ := scan H atScan
    · exact ⟨u,su,.inl win,due.trans (by gcongr; norm_num)⟩
    · exact check su atTurn due
  · exact check le_rfl atTurn (by simp)

private theorem polling_move {i : Id m} {q : Level m} {p w o f v}
    (mv : Move i o f p w v) (h : Poll q p) :
    (Poll q w ∨ w = advance q) ∧ v q = o q := by
  rcases h with ⟨S,rfl⟩ | rfl <;> cases mv <;> constructor
  all_goals first | rfl | exact .inr rfl | exact .inl (.inr rfl) | exact .inl (.inl ⟨_,rfl⟩)

private theorem other_write {i j : Id m} {q : Level m} {o f p w v}
    (mv : Move j o f p w v) (ne : j ≠ i) (old : o q ≠ i) : v q ≠ i := by
  cases mv <;> try exact old
  rename_i k
  by_cases eq : q = k <;> simp [Function.update,eq,ne,old]

private theorem polling_interval (H : Schedule P r time ℓ c) {s u i q}
    (start : Poll q (pc r s i)) (su : s ≤ u)
    (miss : ∀ b, s ≤ b → b ≤ u → ¬ WonAt r i q b) :
    Poll q (pc r u i) ∧ (owner r s q ≠ i → owner r u q ≠ i) := by
  induction su with
  | refl => exact ⟨start,id⟩
  | @step b sb ih =>
    obtain ⟨wait,favor⟩ := ih (fun k lo hi => miss k lo (by omega))
    obtain ⟨a,mv,frame⟩ := projected H.run b
    by_cases eq : a = i
    · subst a
      obtain ⟨post,turn⟩ := polling_move mv wait
      exact ⟨post.resolve_right (miss (b+1) (Nat.le_succ_of_le sb) le_rfl),turn ▸ favor⟩
    · exact ⟨(frame i (Ne.symm eq)) ▸ wait,fun h => other_write mv eq (favor h)⟩

private theorem favorable (H : Schedule P r time ℓ c) {s i q}
    (wait : Poll q (pc r s i)) (other : owner r s q ≠ i) :
    Within time s ((N m+2)*ℓ.val) (WonAt r i q) := by
  obtain ⟨u,su,win | mine,due⟩ := round_end H wait
  · exact ⟨u,su,win,due⟩
  · by_contra no
    exact (polling_interval H wait su (fun b sb bu hit =>
      no ⟨b,sb,hit,(H.steps.1.mono bu).trans due⟩)).2 other mine

/-- Once a peer is low, it can only be high again across this level in
the split set-flag/set-turn gap, until its next turn write. -/
private def LowOrGap (q : Level m) (p : PC m) := p.flag.val ≤ q.val ∨ p = .setTurn q

private theorem low_move {i j : Id m} {q : Level m} {p w o f v}
    (mv : Move j o f p w v) (ne : j ≠ i) (mine : v q = i) (low : LowOrGap q p) :
    LowOrGap q w := by
  cases mv with
  | idle => exact low
  | raise k =>
    by_cases eq : k = q
    · exact .inr (congrArg PC.setTurn eq)
    · have h : k.val ≠ q.val := fun e => eq (Fin.ext e)
      have le : k.val ≤ q.val := low.resolve_right (by simp)
      exact .inl (by change k.val+1 ≤ q.val; omega)
  | claim k =>
    rcases low with small | eq
    · exact .inl small
    · cases eq; simp [Function.update] at mine; exact (ne mine).elim
  | last | pass =>
    left; rw [advance_flag]; exact low.resolve_right (by simp)
  | request | done | reset => exact .inl (Nat.zero_le _)
  | _ => exact .inl (low.resolve_right (by simp))

private theorem low_interval (H : Schedule P r time ℓ c) {s u i j q}
    (ne : j ≠ i) (start : LowOrGap q (pc r s j)) (su : s ≤ u)
    (mine : ∀ b, s < b → b ≤ u → owner r b q = i) : LowOrGap q (pc r u j) := by
  induction su with
  | refl => exact start
  | @step b sb ih =>
    have lo := ih (fun k sk kb => mine k sk (by omega))
    obtain ⟨a,mv,frame⟩ := projected H.run b
    by_cases eq : j = a
    · subst a; exact low_move mv ne (mine (b+1) (Nat.lt_succ_of_le sb) le_rfl) lo
    · exact (frame j eq) ▸ lo

private theorem claim_due (H : Schedule P r time ℓ c) {s i q} (gap : pc r s i = .setTurn q) :
    Within time s ℓ.val (fun u => Poll q (pc r u i) ∧ owner r u q = i) := by
  obtain ⟨b,sb,_,diff,mv,due⟩ := next_change H.run H.steps gap (.inl rfl)
  have claim {p o f v} (mv : Move i o f (.setTurn q) p v) (diff : p ≠ .setTurn q) :
      Poll q p ∧ v q = i := by
    cases mv with
    | idle => exact (diff rfl).elim
    | claim => exact ⟨.inl ⟨_,rfl⟩,Function.update_self ..⟩
  exact ⟨b+1,by omega,claim mv diff,due⟩

private theorem reset_next {i : Id m} {p o f v} (mv : Move i o f .reset p v)
    (diff : p ≠ .reset) : p = .leaveExit := by
  cases mv with | idle => exact (diff rfl).elim | reset => rfl

private theorem reset_due (H : Schedule P r time ℓ c) {s i} (reset : pc r s i = .reset) :
    Within time s ℓ.val (fun u => pc r u i = .leaveExit) := by
  obtain ⟨b,sb,_,diff,mv,due⟩ := next_change H.run H.steps reset (.inr rfl)
  exact ⟨b+1,by omega,reset_next mv diff,due⟩

private theorem leave_due (H : Schedule P r time ℓ c) {s i} (leave : pc r s i = .leaveTry) :
    Within time s ℓ.val (fun u => pc r u i = .critical) := by
  obtain ⟨b,sb,_,diff,mv,due⟩ := next_change H.run H.steps leave (.inl rfl)
  have post {p o f v} (mv : Move i o f .leaveTry p v) (diff : p ≠ .leaveTry) : p = .critical := by
    cases mv with | idle => exact (diff rfl).elim | grant => rfl
  exact ⟨b+1,by omega,post mv diff,due⟩

private theorem release_post (run : r.IsExecution (closed (machine m) U)) {j i}
    (rel : RequestAt r j i .release) : pc r (j+1) i = .reset := by
  obtain ⟨t,e⟩ := rel
  rw [pc,Path.poststate e]
  have post := (run.2 _ _ _ e).1.1.1
  change (t.1.proc i : Local m) = _ at post
  simp [localPC,post,Local.pc]

private theorem holder_drain (H : Schedule P r time ℓ c) {s i} (held : pc r s i = .critical) :
    Within time s (c.val+ℓ.val) (fun u => pc r u i = .leaveExit) := by
  obtain ⟨g,gs,_,j,sj,⟨_,⟨t,e⟩,_⟩,due⟩ := current_residence_deadline H.run H.returns held
  have reset := release_post H.run (show RequestAt r j i .release from ⟨t,e⟩)
  obtain ⟨u,ju,lo,finish⟩ := reset_due H reset
  have prior := H.steps.1.mono gs
  refine ⟨u,by omega,lo,?_⟩
  exact finish.trans (by rw [← add_assoc]; gcongr; exact due.trans (by gcongr))

private def Above (k : Nat) (p : PC m) := p = .leaveTry ∨ (p.region = .trying ∧ k ≤ p.level.val)

private theorem advanced (q : Level m) : Above (q.val+1) (advance q) := by
  unfold advance; split
  · exact .inr ⟨rfl,le_rfl⟩
  · exact .inl rfl

private theorem peer_cases (q : Level m) (p : PC m) :
    LowOrGap q p ∨ Poll q p ∨ Above (q.val+1) p ∨ p = .critical ∨ p = .reset := by
  cases p with
  | rem | leaveExit => exact .inl (.inl (Nat.zero_le _))
  | critical => exact .inr (.inr (.inr (.inl rfl)))
  | reset => exact .inr (.inr (.inr (.inr rfl)))
  | leaveTry => exact .inr (.inr (.inl (.inl rfl)))
  | setFlag k =>
    by_cases h : k.val ≤ q.val
    · exact .inl (.inl h)
    · exact .inr (.inr (.inl (.inr ⟨rfl,by change _ ≤ k.val; omega⟩)))
  | setTurn k | checkFlag k S | checkTurn k =>
    rcases lt_trichotomy k q with lt | rfl | gt
    · exact .inl (.inl (show k.val+1 ≤ q.val from lt))
    · first | exact .inl (.inr rfl) | exact .inr (.inl (.inl ⟨_,rfl⟩)) | exact .inr (.inl (.inr rfl))
    · exact .inr (.inr (.inl (.inr ⟨rfl,show q.val+1 ≤ k.val from gt⟩)))

private abbrev RoundCost (m : Nat) (ℓ : Duration) := (N m+2)*ℓ.val

/-- Allow one initial turn read before a fresh scan. A high flag witness
refers to the pre-state of the actual read, even for a partial scan. -/
private theorem clean_round (H : Schedule P r time ℓ c) {s i q} (wait : Poll q (pc r s i)) :
    Within time s (RoundCost m ℓ) (fun u => WonAt r i q u ∨ HighRead r i q s u) := by
  rcases wait with ⟨S,sc⟩ | turn
  · obtain ⟨u,su,hit,due⟩ := scan H sc
    exact ⟨u,su,hit,due.trans (by unfold RoundCost; gcongr; norm_num)⟩
  · obtain ⟨b,sb,_,diff,mv,due⟩ := next_change H.run H.steps turn (.inl rfl)
    rcases turn_read mv diff with won | ⟨_,sc⟩
    · exact ⟨b+1,by omega,.inl won,due.trans (by
        unfold RoundCost; gcongr; exact le_mul_of_one_le_left' ((by norm_num : (1:ℝ≥0) ≤ 2).trans le_add_self))⟩
    · obtain ⟨u,bu,hit,finish⟩ := scan H sc
      refine ⟨u,by omega,?_,?_⟩
      · rcases hit with won | ⟨v,bv,rest⟩
        · exact .inl won
        · exact .inr ⟨v,by omega,rest⟩
      · unfold RoundCost
        rify [← NNReal.coe_le_coe] at due finish ⊢
        linarith only [due,finish]

private abbrev ServiceAbove (r : Run U) (time : Nat → ℝ≥0) (k : Nat) (T : ℝ≥0) :=
  ∀ s i, Above k (pc r s i) → Within time s T (fun u => pc r u i = .critical)

/-- Drain one peer under the hypothesis that turn keeps naming the requester.
The induction hypothesis applies at the observed higher-level instruction,
including one reached in the prefix. A prefix holder uses its actual grant. -/
private theorem drain_peer (H : Schedule P r time ℓ c) {s i j q T} (ne : j ≠ i)
    (higher : ServiceAbove r time (q.val+1) T)
    (mine : ∀ u ≥ s, time u ≤ time s + RoundCost m ℓ → owner r u q = i) :
    Within time s (RoundCost m ℓ + T + c.val + ℓ.val) (fun u => LowOrGap q (pc r u j)) := by
  let R := RoundCost m ℓ
  have drain {v} (sv : s ≤ v) (early : time v ≤ time s + R + T) (held : pc r v j = .critical) :
      Within time s (R + T + c.val + ℓ.val) (fun u => LowOrGap q (pc r u j)) := by
    obtain ⟨u,vu,clear,finish⟩ := holder_drain H held
    refine ⟨u,sv.trans vu,?_,finish.trans ?_⟩
    · change LowOrGap q (pc r u j)
      rw [clear]; exact .inl (Nat.zero_le _)
    · simpa only [add_assoc] using add_le_add_left early (c.val+ℓ.val)
  have fromAbove {v} (sv : s ≤ v) (early : time v ≤ time s + R) (above : Above (q.val+1) (pc r v j)) :
      Within time s (R + T + c.val + ℓ.val) (fun u => LowOrGap q (pc r u j)) := by
    obtain ⟨u,vu,held,finish⟩ := higher v j above
    exact drain (sv.trans vu) (finish.trans (by gcongr)) held
  rcases peer_cases q (pc r s j) with low | wait | above | held | reset
  · exact ⟨s,le_rfl,low,by simp⟩
  · obtain ⟨u,su,won | own,due⟩ := round_end H wait
    · exact fromAbove su due (won ▸ advanced q)
    · exact (ne (own.symm.trans (mine u su due))).elim
  · exact fromAbove le_rfl (by simp) above
  · exact drain le_rfl (by simp [add_assoc]) held
  · obtain ⟨u,su,clear,due⟩ := reset_due H reset
    refine ⟨u,su,?_,due.trans ?_⟩
    · change LowOrGap q (pc r u j)
      rw [clear]; exact .inl (Nat.zero_le _)
    · rw [← add_assoc]; gcongr; simp

/-- Synchronize at the largest of the peers' concrete drain indices. A new
high flag after this index either lies in the set-turn gap or has already
overwritten turn. Both cases give the requester a favorable round. -/
private theorem win_level (H : Schedule P r time ℓ c) {s i q T}
    (wait : Poll q (pc r s i)) (higher : ServiceAbove r time (q.val+1) T) :
    Within time s (((RoundCost m ℓ + T + c.val + ℓ.val) + RoundCost m ℓ + ℓ.val) +
      RoundCost m ℓ) (WonAt r i q) := by
  classical
  let R := RoundCost m ℓ
  let D := R + T + c.val + ℓ.val
  let E := D + R + ℓ.val
  change Within time s (E+R) _
  by_contra no
  have poll {u} (su : s ≤ u) (due : time u ≤ time s + E) : Poll q (pc r u i) :=
    (polling_interval H wait su (fun b sb bu hit => no ⟨b,sb,hit,
      (H.steps.1.mono bu).trans (due.trans (by simp [← add_assoc]))⟩)).1
  have mine (u) (su : s ≤ u) (due : time u ≤ time s + E) : owner r u q = i := by
    by_contra other
    obtain ⟨v,uv,won,finish⟩ := favorable H (poll su due) other
    exact no ⟨v,su.trans uv,won,finish.trans (by rw [← add_assoc]; gcongr)⟩
  have dE : D ≤ E := by simp [E,add_assoc]
  have rD : R ≤ D := by simp [D,add_assoc]
  have peer (j : Id m) : Within time s D (fun u => j ≠ i → LowOrGap q (pc r u j)) := by
    by_cases eq : j = i
    · exact ⟨s,le_rfl,fun ne => (ne eq).elim,by simp⟩
    · obtain ⟨u,su,lo,due⟩ := drain_peer H eq higher (fun v sv early =>
        mine v sv (early.trans (add_le_add_right (rD.trans dE) _)))
      exact ⟨u,su,fun _ => lo,due⟩
  choose cut after cleared deadline using peer
  obtain ⟨a,_,last⟩ := Finset.exists_max_image Finset.univ cut ⟨i,Finset.mem_univ i⟩
  let b := cut a
  have sb : s ≤ b := after a
  have db : time b ≤ time s + D := deadline a
  obtain ⟨u,bu,won | ⟨v,bv,post,_,j,ne,high⟩,du⟩ :=
    clean_round H (poll sb (db.trans (add_le_add_right dE _)))
  · exact no ⟨u,sb.trans bu,won,du.trans (by
      change time b + R ≤ time s + (E+R); rw [← add_assoc]; gcongr; exact db.trans (by gcongr))⟩
  · have vu : v ≤ u := by omega
    have dv : time v ≤ time s + D + R :=
      (H.steps.1.mono vu).trans (du.trans (add_le_add_left db _))
    have gap := low_interval H ne (cleared j ne) ((last j (Finset.mem_univ j)).trans bv)
      (fun k lo hi => mine k ((after j).trans (by omega))
        ((H.steps.1.mono hi).trans (dv.trans (by simp [E,← add_assoc]))))
    have reg := ((reachable_invariant (reachable_at H.run v)).aligned j).1
    have pending := gap.resolve_left (fun small => (Nat.not_lt_of_ge small) (reg ▸ high))
    obtain ⟨w,vw,⟨_,other⟩,dw⟩ := claim_due H pending
    exact ne (other.symm.trans (mine w (sb.trans (bv.trans vw))
      (dw.trans (by change _ ≤ time s + (D+R+ℓ.val); simp only [← add_assoc]; gcongr))))

private theorem prepare (H : Schedule P r time ℓ c) {s i q}
    (start : pc r s i = .setFlag q ∨ pc r s i = .setTurn q ∨ Poll q (pc r s i)) :
    Within time s (2*ℓ.val) (fun u => Poll q (pc r u i)) := by
  have claim {b} (sb : s ≤ b) (early : time b ≤ time s + ℓ.val) (gap : pc r b i = .setTurn q) :
      Within time s (2*ℓ.val) (fun u => Poll q (pc r u i)) := by
    obtain ⟨u,bu,⟨wait,_⟩,finish⟩ := claim_due H gap
    exact ⟨u,sb.trans bu,wait,finish.trans (by simpa [two_mul,add_assoc] using (add_le_add_left early ℓ.val))⟩
  rcases start with raise | gap | wait
  · obtain ⟨b,sb,_,diff,mv,due⟩ := next_change H.run H.steps raise (.inl rfl)
    have post {p o f v} (mv : Move i o f (.setFlag q) p v) (diff : p ≠ .setFlag q) :
        p = .setTurn q := by cases mv with | idle => exact (diff rfl).elim | raise => rfl
    exact claim (by omega) due (post mv diff)
  · exact claim le_rfl (by simp) gap
  · exact ⟨s,le_rfl,wait,by simp⟩

private theorem at_level {q : Level m} {p : PC m} (atLeast : Above q.val p)
    (here : ¬ Above (q.val+1) p) :
    p = .setFlag q ∨ p = .setTurn q ∨ Poll q p := by
  rcases atLeast with leave | ⟨trying,le⟩
  · exact (here (.inl leave)).elim
  have lev : p.level = q := Fin.ext (by
    have h : ¬ q.val+1 ≤ p.level.val := fun up => here (.inr ⟨trying,up⟩)
    omega)
  cases p <;> simp_all [PC.region,PC.level,Poll,Above]

private def budget (m : Nat) (ℓ c : Duration) : Nat → ℝ≥0
  | 0 => ℓ.val
  | d+1 => 2 * budget m ℓ c d + c.val + (3*N m+10)*ℓ.val

private theorem budget_step (m d : Nat) (ℓ c : Duration) :
    budget m ℓ c d ≤ budget m ℓ c (d+1) := by
  simp [budget,two_mul,add_assoc]

/-- Descend from the last grant instruction. The induction hypothesis is
uniform over all trying instructions at higher levels, so it applies to a
peer partway through a scan at the original request. -/
private theorem service (H : Schedule P r time ℓ c) (d k : Nat) (levels : d+k=m+1) :
    ServiceAbove r time k (budget m ℓ c d) := by
  induction d generalizing k with
  | zero =>
    intro s i h
    rcases h with leave | ⟨_,hi⟩
    · exact leave_due H leave
    · have := (pc r s i).level.isLt; omega
  | succ d ih =>
    intro s i atLeast
    have higher := ih (k+1) (by omega)
    by_cases up : Above (k+1) (pc r s i)
    · obtain ⟨u,su,hit,due⟩ := higher s i up
      exact ⟨u,su,hit,due.trans (add_le_add_right (budget_step ..) _)⟩
    · let q : Level m := ⟨k,by omega⟩
      obtain ⟨b,sb,wait,prep⟩ := prepare H (at_level (q := q) atLeast up)
      obtain ⟨w,bw,won,win⟩ := win_level H wait higher
      obtain ⟨u,wu,held,finish⟩ := higher w i (won ▸ advanced q)
      refine ⟨u,sb.trans (bw.trans wu),held,?_⟩
      let T := budget m ℓ c d
      change time u ≤ time s + (2*T+c.val+(3*N m+10)*ℓ.val)
      change time u ≤ time w + T at finish
      change time w ≤ time b + (((RoundCost m ℓ+T+c.val+ℓ.val)+RoundCost m ℓ+ℓ.val)+RoundCost m ℓ) at win
      have account := finish.trans (add_le_add_left (win.trans (add_le_add_left prep _)) T)
      apply account.trans
      unfold RoundCost
      exact le_of_eq (by ring)

/-- The affine recurrence in closed form, written with its constant added
to both sides to avoid truncated subtraction. -/
private theorem budget_closed (m d : Nat) (ℓ c : Duration) :
    budget m ℓ c d + (c.val+(3*N m+10)*ℓ.val) =
      2^d * (c.val+(3*N m+11)*ℓ.val) := by
  induction d with
  | zero => simp [budget]; ring
  | succ d ih =>
    rw [budget,pow_succ, mul_right_comm, ← ih]
    ring

theorem grant_in_interval (run : r.IsExecution (closed (machine m) U)) {s u i}
    (su : s ≤ u) (outside : At r s i ≠ .critical) (held : At r u i = .critical) :
    ∃ g ≥ s, g < u ∧ ReplyAt r g i .grant := by
  induction su with
  | refl => exact (outside held).elim
  | @step b sb ih =>
    by_cases prior : At r b i = .critical
    · obtain ⟨g,sg,gb,hit⟩ := ih prior
      exact ⟨g,sg,by omega,hit⟩
    · exact ⟨b,sb,Nat.lt_succ_self _,grant_of_entry run prior held⟩

/-- Lynch §10.5.2, Theorem 10.16. With n = m+2 processes, every first grant
is due within 2^(n−1) c + 2^(n−1) (3n+11) ℓ of its own request. -/
theorem theorem_10_16 (ℓ c : Duration) :
    TryingTimeBound P ℓ c (2^(m+1) * (c.val + (3*(m+2 : ℝ≥0)+11)*ℓ.val)) := by
  classical
  intro r fair time steps returns k i entry
  obtain ⟨t,e⟩ := entry
  have trying : At r (k+1) i = .trying := by
    rw [At,Path.poststate e]
    exact (U.sends (fair.1.2 _ _ _ e).2.1).2
  have align (s) : At r s i = (pc r s i).region :=
    ((reachable_invariant (reachable_at fair.1 s)).aligned i).2.1
  have start : Above 0 (pc r (k+1) i) :=
    .inr ⟨(align _).symm.trans trying,Nat.zero_le _⟩
  obtain ⟨u,ku,held,due⟩ := service ⟨fair.1,steps,returns⟩ (m+1) 0 (by omega) (k+1) i start
  obtain ⟨g,kg,gu,out⟩ := grant_in_interval fair.1 ku (by rw [trying]; decide)
    ((align u).trans (congrArg PC.region held))
  have seen : ∃ j, k+1 ≤ j ∧ ReplyAt r j i .grant := ⟨g,kg,out⟩
  refine ⟨Nat.find seen,⟨(Nat.find_spec seen).1,(Nat.find_spec seen).2,
    fun j lo lt hit => Nat.find_min seen lt ⟨lo,hit⟩⟩,?_⟩
  have first := Nat.find_min' seen ⟨kg,out⟩
  apply (steps.1.mono (show Nat.find seen + 1 ≤ u by omega)).trans
  apply due.trans
  apply add_le_add_right _ _
  exact le_self_add.trans (budget_closed m (m+1) ℓ c).le

private theorem done_pre (run : r.IsExecution (closed (machine m) U)) {j i}
    (out : ReplyAt r j i .done) : pc r j i = .leaveExit := by
  obtain ⟨t,e⟩ := out
  have src := (run.2 _ _ _ e).1.1.1.1
  unfold pc localPC Local.pc
  rw [src]

/-- Identify the real event behind a change of instruction in the exit region. -/
private theorem exit_change (run : r.IsExecution (closed (machine m) U)) {j i}
    (exiting : (pc r j i).region = .exit) (diff : pc r (j+1) i ≠ pc r j i) :
    (pc r j i = .reset ∧ ∃ t, r.events.get? j = some (⟨i,.access _ Access.reset⟩,t)) ∨
      ReplyAt r j i .done := by
  cases e : r.events.get? j with
  | none => exact (diff (by simp [pc,Path.stateAt,e])).elim
  | some ev =>
    obtain ⟨⟨a,op⟩,t⟩ := ev
    have st := run.2 _ _ _ e
    rw [pc,Path.poststate e] at diff
    by_cases eq : i = a
    · subst a
      have reg := ((reachable_invariant (reachable_at run j)).aligned i).2.1.trans exiting
      have cy := (reachable_cyclic (reachable_at run j) st).1
      cases op with
      | internal a => exact nomatch a
      | user => exact (diff (congrArg Local.pc st.1.1.1)).elim
      | port d b => cases d with
        | input => cases b <;> cases reg.symm.trans cy.1
        | output => cases b with
          | grant => cases reg.symm.trans cy.1
          | done => exact .inr ⟨_,e⟩
      | access x a =>
        have ready : a.ready (pc r j i) := st.1.1.1
        cases a with
        | reset => exact .inl ⟨ready,_,rfl⟩
        | setTurn | checkTurn => rw [ready] at exiting; contradiction
        | setFlag => obtain ⟨k,h⟩ := ready; rw [h] at exiting; contradiction
        | checkFlag => obtain ⟨k,S,h,_⟩ := ready; rw [h] at exiting; contradiction
    · exact (diff (congrArg Local.pc (st.1.2 i eq))).elim

/-- From this release the process writes zero, then emits its matching done.
Each of the two controlled steps uses one process delay, regardless of peers. -/
theorem exit_steps (run : r.IsExecution (closed (machine m) U))
    (steps : ProcessTiming P r time ℓ) {k i} (rel : RequestAt r k i .release) :
    ∃ a ≥ k+1, (∃ t, r.events.get? a = some (⟨i,.access _ Access.reset⟩,t)) ∧
      time (a+1) ≤ time (k+1) + ℓ.val ∧ ∃ b > a,
      FirstFrom (fun j => ReplyAt r j i .done) (k+1) b ∧ time (b+1) ≤ time (a+1) + ℓ.val := by
  obtain ⟨a,ka,before,diff,mv,due⟩ := next_change run steps (release_post run rel) (.inr rfl)
  have pre := before a ka le_rfl
  have event := exit_change run (pre ▸ rfl) (fun eq => diff (eq.trans pre))
  have reset := event.resolve_right (by intro out; cases pre.symm.trans (done_pre run out))
  obtain ⟨b,ab,after,diff',_,due'⟩ := next_change run steps (reset_next mv diff) (.inr rfl)
  have leave := after b ab le_rfl
  have event' := exit_change run (leave ▸ rfl) (fun eq => diff' (eq.trans leave))
  have out := event'.resolve_left (by intro h; cases leave.symm.trans h.1)
  refine ⟨a,ka,reset.2,due,b,ab,⟨by omega,out,?_⟩,due'⟩
  intro j kj jb earlier
  by_cases ja : j ≤ a
  · cases (before j kj ja).symm.trans (done_pre run earlier)
  · have changed := owned_changes run (show r.EventAt (Owned i) j from
        ⟨_,earlier.choose,earlier.choose_spec,rfl,rfl⟩)
    exact changed ((after (j+1) (by omega) jb).trans (after j (by omega) jb.le).symm)

theorem exit_time_bound (ℓ : Duration) : ExitTimeBound P ℓ (2 * ℓ.val) := by
  intro r fair time steps k i rel
  obtain ⟨a,_,_,due,b,_,first,last⟩ := exit_steps fair.1 steps rel
  exact ⟨b,first,last.trans (by rw [two_mul,← add_assoc]; gcongr)⟩

end DistributedAlgorithms.MutualExclusion.PetersonNP

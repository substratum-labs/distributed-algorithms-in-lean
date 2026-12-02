import DistributedAlgorithms.AuthenticatedBroadcast
import DistributedAlgorithms.StoppingAgreement
namespace DistributedAlgorithms.AuthenticatedBroadcast
variable {n : Nat} {V : Type} [DecidableEq V]

private theorem accepted_iff (e : Execution n V) (k : Nat) (q : Fin n) (c : Certificate n V) :
    c ∈ (run e (k+1) q).accepted ↔
      (∃ p, c ∈ sent e (k+1) p ∨ c ∈ faultyInbox e (k+1) p q) ∧
      e.verify c = true ∧ accept e.session e.origin (k+1) c = true := by
  simp [run,received,List.mem_flatMap,sent]

private theorem valid_of_accepted (e : Execution n V) (k : Nat) (q : Fin n) (c : Certificate n V)
    (mem : c ∈ (run e k q).accepted) : accept e.session e.origin k c = true := by
  cases k with
  | zero => simp [run] at mem
  | succ k => exact ((accepted_iff _ _ _ _).mp mem).2.2

omit [DecidableEq V] in
private theorem form_iff (e : Execution n V) (k : Nat) (c : Certificate n V) :
    accept e.session e.origin k c = true ↔
      c.session=e.session ∧ c.origin=e.origin ∧ c.signers.length=k ∧
      c.signers.head?=some e.origin ∧ c.signers.Nodup := by
  simp [accept,wellFormed,and_assoc]; grind

private theorem sent_shape (e : Execution n V) (k : Nat) (p : Fin n) (c : Certificate n V)
    (mem : c ∈ sent e k p) : accept e.session e.origin k c = true := by
  cases k with
  | zero => simp [sent] at mem
  | succ k =>
    unfold sent at mem
    split at mem <;> try contradiction
    dsimp only at mem
    cases k with
    | zero =>
      simp only [phaseOut,ite_true] at mem
      split at mem <;> try contradiction
      obtain rfl := List.mem_singleton.mp mem
      simp [accept,wellFormed,initial]
    | succ k =>
      simp [phaseOut,outbox] at mem
      obtain ⟨prev,⟨accepted,fresh⟩,rfl⟩ := mem
      have old := (form_iff _ _ _).mp (valid_of_accepted e _ p prev accepted)
      have nodup : (prev.signers++[p]).Nodup := by
        apply List.nodup_append.mpr
        exact ⟨old.2.2.2.2,by simp,by
          intro x hx y hy eq
          have ep : y=p := by simpa using hy
          have hf : p ∉ prev.signers := by simpa using fresh
          exact hf ((eq.trans ep) ▸ hx)⟩
      apply (form_iff _ _ _).mpr
      simp [relay,old.1,old.2.1,old.2.2.1,List.head?_append,old.2.2.2.1,nodup]

private theorem remember_iff (e : Execution n V) (k : Nat) (q : Fin n) (v : V) :
    v ∈ (run e (k+1) q).values ↔ v ∈ (run e k q).values ∨
    ∃ c ∈ (run e (k+1) q).accepted, c.value=v := by
  simp [run,remember]

private theorem persists_to (e : Execution n V) (i j : Nat) (q : Fin n) (v : V)
    (le : i≤j) (mem : v ∈ (run e i q).values) : v ∈ (run e j q).values := by
  induction le with
  | refl => exact mem
  | step _ ih => exact retains _ _ _ _ ih

private theorem broadcast_reaches (e : Execution n V) (keys : HonestOutputsVerify e)
    (k : Nat) (p q : Fin n) (c : Certificate n V) (mem : c ∈ sent e k p) :
    c.value ∈ (run e k q).values := by
  cases k with
  | zero => simp [sent] at mem
  | succ k =>
    apply (remember_iff _ _ _ _).mpr (.inr ⟨c,?_,rfl⟩)
    exact (accepted_iff _ _ _ _).mpr ⟨⟨p,.inl mem⟩,keys _ _ _ mem,sent_shape _ _ _ _ mem⟩

def faulty (e : Execution n V) := (List.finRange n).filter fun p => !(e.good p)

omit [DecidableEq V] in
private theorem has_good (e : Execution n V) (c : Certificate n V) (nd : c.signers.Nodup)
    (large : (faulty e).length < c.signers.length) : ∃ p ∈ c.signers, e.good p=true := by
  apply Classical.byContradiction
  intro none
  have sub : c.signers ⊆ faulty e := by
    intro p m
    have H : e.good p=false := by cases hp : e.good p <;> simp_all
    simp [faulty,H]
  have := nd.length_le_of_subset sub
  omega

/-- A real receipt reaches all honest nodes by the deadline, either through an
    honest signed prefix or through the observing node’s next broadcast. -/
theorem catch_up (e : Execution n V) (auth : Authentic e) (keys : HonestOutputsVerify e)
    (budget : (faulty e).length ≤ e.f) (k : Nat) (q r : Fin n) (good : e.good q=true)
    (c : Certificate n V) (seen : c ∈ (run e (k+1) q).accepted) (time : k+1≤e.f+1) :
    c.value ∈ (run e (e.f+1) r).values := by
  obtain ⟨⟨p,port⟩,verified,valid⟩ := (accepted_iff _ _ _ _).mp seen
  obtain ⟨session,origin,length,_,distinct⟩ := (form_iff _ _ _).mp valid
  rcases port with localSend | byz
  · exact persists_to _ _ _ _ _ time (broadcast_reaches _ keys _ _ _ _ localSend)
  · by_cases signed : ∃ u ∈ c.signers, e.good u=true
    · obtain ⟨u,member,honest⟩ := signed
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp member
      have idx : c.signers[i]?=some u := (List.getElem?_eq_getElem hi).trans (congrArg some eq)
      have formed : wellFormed c = true := by simp only [accept,Bool.and_eq_true] at valid; exact valid.2
      obtain ⟨j,le,issued⟩ := auth _ _ _ _ byz verified formed session origin (i+1) u (by omega) (by omega) (by simpa using idx) honest
      exact persists_to _ _ _ _ _ (Nat.le_trans le time) (broadcast_reaches e keys j u r {c with signers := c.signers.take (i+1)} issued)
    · have fresh : q ∉ c.signers := fun h => signed ⟨q,h,good⟩
      have next : k+2 ≤ e.f+1 := by
        apply Classical.byContradiction
        intro h
        exact signed (has_good e c distinct (by omega))
      have issued : relay q c ∈ sent e (k+2) q := by
        simp [sent,good,next,phaseOut,outbox]
        exact ⟨c,⟨seen,fresh⟩,rfl⟩
      exact persists_to _ _ _ _ _ next (broadcast_reaches e keys (k+2) q r (relay q c) issued)

/-- At the deadline honest observers have identical sets of accepted values. -/
theorem sets_agree (e : Execution n V) (auth : Authentic e) (keys : HonestOutputsVerify e)
    (budget : (faulty e).length ≤ e.f) (q r : Fin n) (hq : e.good q=true) (hr : e.good r=true)
    (v : V) : v ∈ (run e (e.f+1) q).values ↔ v ∈ (run e (e.f+1) r).values := by
  have sound (p u : Fin n) (good : e.good p=true) (k : Nat) (time : k≤e.f+1)
      (m : v ∈ (run e k p).values) : v ∈ (run e (e.f+1) u).values := by
    induction k with
    | zero => simp [run] at m
    | succ k ih =>
      rcases (remember_iff _ _ _ _).mp m with retained | ⟨c,seen,rfl⟩
      · exact ih (by omega) retained
      · exact catch_up _ auth keys budget k p u good c seen time
  exact ⟨sound q r hq _ (by omega),sound r q hr _ (by omega)⟩

/-- Honest origin signatures bind the value and the instance at the first position. -/
private theorem origin_reports (e : Execution n V) (auth : Authentic e)
    (honest : e.good e.origin=true) (k : Nat) (q : Fin n) (c : Certificate n V)
    (seen : c ∈ (run e k q).accepted) : c.value = e.input e.origin := by
  induction k generalizing q c with
  | zero => simp [run] at seen
  | succ k ih =>
    obtain ⟨⟨p,port⟩,verified,valid⟩ := (accepted_iff _ _ _ _).mp seen
    have initial_value (b : Fin n) (z : Certificate n V) (m : z ∈ sent e 1 b) :
        z.value = e.input e.origin := by
      unfold sent at m
      split at m <;> try contradiction
      simp only [phaseOut,ite_true] at m
      split at m <;> try contradiction
      obtain rfl := List.mem_singleton.mp m
      rfl
    rcases port with actual | byz
    · cases k with
      | zero => exact initial_value p c actual
      | succ k =>
        unfold sent at actual
        split at actual <;> try contradiction
        simp [phaseOut,outbox] at actual
        obtain ⟨prev,⟨old,_⟩,rfl⟩ := actual
        exact ih p prev old
    · obtain ⟨session,origin,len,head,_⟩ := (form_iff _ _ _).mp valid
      have formed : wellFormed c=true := by simp only [accept,Bool.and_eq_true] at valid; exact valid.2
      obtain ⟨j,_,issued⟩ := auth _ _ _ _ byz verified formed session origin 1 e.origin (by decide)
        (by omega) (by cases hs : c.signers <;> simp_all) honest
      have shape := sent_shape _ _ _ _ issued
      have length := accepted_length _ _ _ _ shape
      have round : j=1 := by simpa [List.take_one,head,eq_comm] using length
      rw [round] at issued
      exact initial_value e.origin {c with signers := c.signers.take 1} issued

def decision (e : Execution n V) (d : V) (q : Fin n) : V :=
  StoppingConsensus.decideValue d (run e (e.f+1) q).values

theorem decision_agrees (e : Execution n V) (auth : Authentic e) (keys : HonestOutputsVerify e)
    (budget : (faulty e).length ≤ e.f) (d : V) (q r : Fin n) (hq : e.good q=true) (hr : e.good r=true) :
    decision e d q = decision e d r :=
  StoppingConsensus.decideValue_ext d (sets_agree e auth keys budget q r hq hr)

theorem honest_origin (e : Execution n V) (auth : Authentic e) (keys : HonestOutputsVerify e)
    (honest : e.good e.origin=true) (d : V) (q : Fin n) : decision e d q = e.input e.origin := by
  have initialSend : initial e.session e.origin (e.input e.origin) ∈ sent e 1 e.origin := by
    simp [sent,honest,phaseOut]
  have delivered := broadcast_reaches _ keys 1 e.origin q _ initialSend
  have has := persists_to e 1 (e.f+1) q (e.input e.origin) (by omega) delivered
  have unique (k : Nat) (v : V) (mem : v ∈ (run e k q).values) : v=e.input e.origin := by
    induction k with
    | zero => simp [run] at mem
    | succ k ih =>
      rcases (remember_iff _ _ _ _).mp mem with earlier | ⟨c,seen,rfl⟩
      · exact ih earlier
      · exact origin_reports _ auth honest _ _ _ seen
  have ext (v : V) : v ∈ (run e (e.f+1) q).values ↔ v ∈ [e.input e.origin] := by
    simpa only [List.mem_singleton] using (show _ ↔ v=e.input e.origin from ⟨unique _ v,fun eq => eq ▸ has⟩)
  exact (StoppingConsensus.decideValue_ext d ext).trans (by simp [StoppingConsensus.decideValue])

/-- Read the deadline state at any later observation boundary. -/
def observe (e : Execution n V) (d : V) (t : Nat) (q : Fin n) : Option V :=
  if e.f+1 ≤ t then some (decision e d q) else none

theorem termination (e : Execution n V) (d : V) (q : Fin n) :
    ∃ v, ∀ t ≥ e.f+1, observe e d t q = some v :=
  ⟨decision e d q,fun _ h => by simp [observe,h]⟩

end DistributedAlgorithms.AuthenticatedBroadcast

import DistributedAlgorithms.IOA.AsyncHSLiveness
import DistributedAlgorithms.IOA.AsyncHSReplyEvidence
import DistributedAlgorithms.IOA.TaskDeadlines

/-! Task-deadline timing primitives and linear total-launch bound for
asynchronous Hirschberg–Sinclair (§15.1.2). -/
namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Side Packet)
open scoped NNReal

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}
variable {r : Path (Config n) (Act n)} {time : Nat → ℝ≥0}
variable {bound : (tasks uid).Task → Option Duration}

/-- Per-directed-port local send task in `tasks uid`. -/
def hsSendTask (uid : Fin n → Nat) (e : Edge n) : (tasks uid).Task :=
  ⟨.inl e.1,.send e.2⟩

/-- Per-node phase-advance internal task in `tasks uid`. -/
def hsAdvanceTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task :=
  ⟨.inl i,.advancePhase⟩

/-- Per-node leader-announcement output task in `tasks uid`. -/
def hsAnnounceTask (uid : Fin n → Nat) (i : Fin n) : (tasks uid).Task :=
  ⟨.inl i,.announce⟩

/-- Per-directed-edge FIFO wire delivery task in `tasks uid`. -/
def hsDeliveryTask (uid : Fin n → Nat) (e : Edge n) : (tasks uid).Task :=
  ⟨.inr e,()⟩

private theorem hs_send_member_iff (e : Edge n) (a : Act n) :
    (tasks uid).member (hsSendTask uid e) a ↔ ∃ m, a = .send e m := by
  constructor
  · intro member
    change (processTasks uid e.1).member (.send e.2) a at member
    cases a with
    | send f m =>
      obtain ⟨j,side⟩ := f
      obtain ⟨rfl,hSide⟩ := member
      cases hSide
      exact ⟨m,rfl⟩
    | invoke _ x => exact x.elim
    | internal _ _ | respond _ _ => exact nomatch member.2
    | receive _ _ | stop _ => cases member
  · rintro ⟨m,rfl⟩
    change (processTasks uid e.1).member (.send e.2) (.send e m)
    exact ⟨rfl,rfl⟩

private theorem hs_advance_member_iff (i : Fin n) (a : Act n) :
    (tasks uid).member (hsAdvanceTask uid i) a ↔ a = .internal i () := by
  constructor
  · intro member
    change (processTasks uid i).member .advancePhase a at member
    cases a with
    | internal j x =>
      cases x
      obtain ⟨rfl,_⟩ := member
      rfl
    | invoke _ x => exact x.elim
    | send _ _ | respond _ _ => exact nomatch member.2
    | receive _ _ | stop _ => cases member
  · rintro rfl
    change (processTasks uid i).member .advancePhase (.internal i ())
    exact ⟨rfl,rfl⟩

private theorem hs_announce_member_iff (i : Fin n) (a : Act n) :
    (tasks uid).member (hsAnnounceTask uid i) a ↔ a = .respond i () := by
  constructor
  · intro member
    change (processTasks uid i).member .announce a at member
    cases a with
    | respond j x =>
      cases x
      obtain ⟨rfl,_⟩ := member
      rfl
    | invoke _ x => exact x.elim
    | send _ _ | internal _ _ => exact nomatch member.2
    | receive _ _ | stop _ => cases member
  · rintro rfl
    change (processTasks uid i).member .announce (.respond i ())
    exact ⟨rfl,rfl⟩

private theorem hs_send_enabled {s : Config n} {e : Edge n} {m : Packet} {tail}
    (running : (node s e.1).stopped = false)
    (head : (node s e.1).pending e.2 = m :: tail) :
    (tasks uid).Enabled (hsSendTask uid e) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid))
    s (.inl e.1) (.send e.2)).2
  exact ⟨.send e m,{node s e.1 with pending := Function.update (node s e.1).pending e.2 tail},
    ⟨rfl,rfl⟩,rfl,running,tail,head,rfl⟩

private theorem hs_announce_enabled {s : Config n} {i : Fin n}
    (running : (node s i).stopped = false)
    (elected : (node s i).search.elected = true)
    (unreported : (node s i).reported = false) :
    (tasks uid).Enabled (hsAnnounceTask uid i) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid))
    s (.inl i) .announce).2
  exact ⟨.respond i (),{node s i with reported := true},⟨rfl,rfl⟩,rfl,running,elected,unreported,rfl⟩

private theorem hs_pending_prefix_step {s t : Config n} {a : Act n} {e : Edge n}
    (step : (network uid).step s a t) (other : ∀ m, a ≠ .send e m) :
    ∃ extra, (node t e.1).pending e.2 = (node s e.1).pending e.2 ++ extra := by
  have part := node_step step e.1
  unfold Participates at part
  split at part
  · exact ⟨[],by rw [part]; simp⟩
  · cases a with
    | invoke _ x => exact x.elim
    | stop _ =>
      obtain ⟨_,hPost⟩ := part
      rw [hPost]
      exact ⟨[],by simp⟩
    | respond _ _ =>
      obtain ⟨_,_,_,_,hPost⟩ := part
      rw [hPost]
      exact ⟨[],by simp⟩
    | internal _ _ =>
      obtain ⟨_,_,_,hPost⟩ := part
      rw [hPost]
      exact ⟨_,rfl⟩
    | receive _ _ =>
      obtain ⟨_,hPost⟩ := part
      rw [hPost]
      unfold incoming
      split
      · exact ⟨[],by simp⟩
      · exact ⟨_,rfl⟩
    | send f m =>
      obtain ⟨j,side⟩ := f
      obtain ⟨rfl,_,_,_,hPost⟩ := part
      have neSide : side ≠ e.2 := by
        intro hEq
        exact other m (by cases e; subst hEq; rfl)
      rw [hPost]
      exact ⟨[],by simp [Function.update,neSide.symm]⟩

private theorem hs_pending_prefix_until_send (run : r.IsExecution (network uid))
    {e : Edge n} {first last : Nat} (ordered : first ≤ last)
    (quiet : ∀ j, first ≤ j → j < last → ¬ ∃ m t, r.events.get? j = some (.send e m,t)) :
    ∃ extra, (node (r.stateAt last) e.1).pending e.2 =
      (node (r.stateAt first) e.1).pending e.2 ++ extra := by
  induction ordered with
  | refl => exact ⟨[],by simp⟩
  | @step j before ih =>
    obtain ⟨extra,hEq⟩ := ih (fun k fk kj => quiet k fk (Nat.lt_succ_of_lt kj))
    cases ev : r.events.get? j with
    | none => exact ⟨extra,by simpa only [Path.stateAt,ev] using hEq⟩
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have notSend : ∀ m, a ≠ .send e m := fun m eq =>
        quiet j before (Nat.lt_succ_self j) ⟨m,t,eq ▸ ev⟩
      obtain ⟨extra',hStep⟩ := hs_pending_prefix_step (run.2 j a t ev) notSend
      refine ⟨extra ++ extra',?_⟩
      simp only [Path.stateAt,ev]
      rw [hStep,hEq,List.append_assoc]

/-- Under an admissible clock with send cap `ell` on `hsSendTask uid e`,
the head packet `m` of `(node (r.stateAt k) e.1).pending e.2` is physically
sent at some `j ≥ k` with `time (j+1) ≤ time k + ell.val`, leaving
`tail ++ extra` in the local port queue. -/
theorem hs_send_head_deadline (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    {k : Nat} {e : Edge n} {m : Packet} {tail} {ell : Duration}
    (cap : bound (hsSendTask uid e) = some ell)
    (live : ∀ h ≥ k, (node (r.stateAt h) e.1).stopped = false)
    (head : (node (r.stateAt k) e.1).pending e.2 = m :: tail) :
    ∃ j ≥ k, ∃ t extra, r.events.get? j = some (.send e m,t) ∧
      time (j+1) ≤ time k + ell.val ∧
      (node (r.stateAt (j+1)) e.1).pending e.2 = tail ++ extra := by
  obtain ⟨j,kj,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (hs_send_enabled (live k le_rfl) head)
  have noEarlier : ∀ h, k ≤ h → h < j → ¬ ∃ msg u, r.events.get? h = some (.send e msg,u) := by
    rintro h kh hj ⟨msg,u,ev⟩
    exact first h kh hj ⟨.send e msg,u,ev,Or.inl ((hs_send_member_iff e _).2 ⟨msg,rfl⟩)⟩
  obtain ⟨extra,hPref⟩ := hs_pending_prefix_until_send run kj noEarlier
  rw [head] at hPref
  have belongs : (tasks uid).member (hsSendTask uid e) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra notSend
      have other : ∀ msg, a ≠ .send e msg := fun msg eq =>
        notSend ((hs_send_member_iff e a).2 ⟨msg,eq⟩)
      obtain ⟨extra',hStep⟩ := hs_pending_prefix_step (run.2 j a t hit) other
      rw [hPref] at hStep
      have livePost : (node t e.1).stopped = false := by
        have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
        rw [← hPost]
        exact live (j+1) (kj.trans (Nat.le_succ j))
      exact disabled (hs_send_enabled livePost (by simpa [List.cons_append] using hStep))
  obtain ⟨msg,rfl⟩ := (hs_send_member_iff e a).1 belongs
  have hStep := send_node (run.2 j (.send e msg) t hit)
  obtain ⟨_,rest,headJ,postJ⟩ := hStep
  rw [hPref] at headJ
  have parts := List.cons.inj headJ
  have eqM : msg = m := parts.1.symm
  subst eqM
  have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
  refine ⟨j,kj,t,extra,hit,due,?_⟩
  rw [hPost,postJ]
  simpa [Function.update] using parts.2.symm

private theorem hs_elected_unreported_step {s t : Config n} {a : Act n} {i : Fin n}
    (step : (network uid).step s a t) (neAnn : a ≠ .respond i ())
    (elS : (node s i).search.elected = true) (unS : (node s i).reported = false) :
    (node t i).search.elected = true ∧ (node t i).reported = false := by
  have part := node_step step i
  unfold Participates at part
  split at part
  · exact ⟨by rw [part]; exact elS, by rw [part]; exact unS⟩
  · cases a with
    | invoke _ x => exact x.elim
    | stop _ => obtain ⟨_,hPost⟩ := part; rw [hPost]; exact ⟨elS,unS⟩
    | send _ _ => obtain ⟨_,_,_,_,hPost⟩ := part; rw [hPost]; exact ⟨elS,unS⟩
    | internal _ _ =>
      obtain ⟨_,_,isR,_⟩ := part
      exact (by simp [ready,elS] at isR)
    | respond l x =>
      cases x
      obtain ⟨rfl,_⟩ := part
      exact (neAnn rfl).elim
    | receive _ msg =>
      obtain ⟨_,hPost⟩ := part
      rw [hPost]
      unfold incoming
      split
      · exact ⟨elS,unS⟩
      · refine ⟨?_,unS⟩
        cases msg with
        | out _ _ _ _ =>
          dsimp [HS.receive]
          split <;> simp_all
          split <;> simp_all
          split <;> simp_all
        | reply _ _ side =>
          dsimp [HS.receive]
          split <;> simp_all
          split <;> simp_all
          cases side <;> rfl

/-- Under an admissible clock with announce cap `ell` on `hsAnnounceTask uid i`,
an elected, unreported, live node `i` announces `.respond i ()` at some
`j ≥ k` with `time (j+1) ≤ time k + ell.val`. -/
theorem hs_announce_deadline (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    {k : Nat} {i : Fin n} {ell : Duration}
    (cap : bound (hsAnnounceTask uid i) = some ell)
    (live : ∀ h ≥ k, (node (r.stateAt h) i).stopped = false)
    (elected : (node (r.stateAt k) i).search.elected = true)
    (unreported : (node (r.stateAt k) i).reported = false) :
    ∃ j ≥ k, ∃ t, r.events.get? j = some (.respond i (),t) ∧
      time (j+1) ≤ time k + ell.val := by
  obtain ⟨j,kj,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (hs_announce_enabled (live k le_rfl) elected unreported)
  have noEarlier : ∀ h, k ≤ h → h < j → ¬ ∃ u, r.events.get? h = some (.respond i (),u) := by
    rintro h kh hj ⟨u,ev⟩
    exact first h kh hj ⟨.respond i (),u,ev,Or.inl ((hs_announce_member_iff i _).2 rfl)⟩
  have persists : ∀ h, k ≤ h → h ≤ j →
      (node (r.stateAt h) i).search.elected = true ∧ (node (r.stateAt h) i).reported = false := by
    intro h kh hj
    induction kh with
    | refl => exact ⟨elected,unreported⟩
    | @step m km ih =>
      obtain ⟨elM,unM⟩ := ih (Nat.le_of_succ_le hj)
      cases ev : r.events.get? m with
      | none => exact ⟨by simpa only [Path.stateAt,ev] using elM, by simpa only [Path.stateAt,ev] using unM⟩
      | some pair =>
        obtain ⟨act,u⟩ := pair
        have neAnn : act ≠ .respond i () := fun eq =>
          noEarlier m km (Nat.lt_of_succ_le hj) ⟨u,eq ▸ ev⟩
        simpa only [Path.stateAt,ev] using
          hs_elected_unreported_step (run.2 m act u ev) neAnn elM unM
  have belongs : (tasks uid).member (hsAnnounceTask uid i) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra notAnn
      have neAnn : a ≠ .respond i () := fun eq => notAnn ((hs_announce_member_iff i a).2 eq)
      obtain ⟨elJ,unJ⟩ := persists j kj le_rfl
      have postInv := hs_elected_unreported_step (run.2 j a t hit) neAnn elJ unJ
      have livePost : (node t i).stopped = false := by
        have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
        rw [← hPost]
        exact live (j+1) (kj.trans (Nat.le_succ j))
      exact disabled (hs_announce_enabled livePost postInv.1 postInv.2)
  have eqAnn : a = .respond i () := (hs_announce_member_iff i a).1 belongs
  subst eqAnn
  exact ⟨j,kj,t,hit,due⟩

/-- Geometric-series total successor-phase launch bound for §15.1.2:
using `successors_card_bound` (`(successors r k cut).card * (2^k + 1) ≤ n`),
the total number of successor-phase launches across all phases `0 .. m - 1`
is at most `2 * n` (for every `m` and every prefix `cut`). -/
theorem hs_total_successor_launches_le_twice_n
    (distinct : Function.Injective uid)
    (run : r.IsExecution (network uid)) (cut : Nat) :
    ∀ m : Nat,
      (Finset.range m).sum (fun k => (successors r k cut).card) ≤ 2 * n := by
  intro m
  have geom : ∀ m : Nat,
      2 ^ m * (Finset.range m).sum (fun k => (successors r k cut).card) + 2 * n ≤
        2 ^ (m + 1) * n := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
        rw [Finset.sum_range_succ,mul_add]
        have hCard : (successors r m' cut).card * (2 ^ m' + 1) ≤ n :=
          successors_card_bound distinct run m' cut
        have hStep : 2 ^ m' * (successors r m' cut).card ≤ n := by
          have : 2 ^ m' ≤ 2 ^ m' + 1 := Nat.le_succ _
          exact (Nat.mul_le_mul_right _ this).trans (by rw [mul_comm]; exact hCard)
        have hPow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ,mul_comm]
        have hPow2 : 2 ^ (m' + 1 + 1) = 2 * 2 ^ (m' + 1) := by rw [pow_succ,mul_comm]
        have h1 : 2 * (2 ^ m' * (Finset.range m').sum (fun k => (successors r k cut).card) + 2 * n) ≤
            2 * (2 ^ (m' + 1) * n) := Nat.mul_le_mul_left 2 ih
        have h2 : 2 ^ (m' + 1) * (successors r m' cut).card ≤ 2 * n := by
          rw [hPow,mul_assoc]
          exact Nat.mul_le_mul_left 2 hStep
        rw [hPow2]
        have hEq : 2 ^ (m' + 1) * (Finset.range m').sum (fun k => (successors r k cut).card) =
            2 * (2 ^ m' * (Finset.range m').sum (fun k => (successors r k cut).card)) := by
          rw [hPow,mul_assoc]
        linarith
  have hG := geom m
  have hPow : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
  have hLe : 2 ^ m * (Finset.range m).sum (fun k => (successors r k cut).card) ≤ 2 ^ m * (2 * n) := by
    have : 2 ^ (m + 1) * n = 2 ^ m * (2 * n) := by rw [hPow,mul_assoc]
    linarith
  exact Nat.le_of_mul_le_mul_left hLe (Nat.two_pow_pos m)


end DistributedAlgorithms.AsyncHS


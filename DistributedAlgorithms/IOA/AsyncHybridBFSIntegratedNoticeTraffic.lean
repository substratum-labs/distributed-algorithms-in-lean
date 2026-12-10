import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedRegistrationCost

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def countsRegistrationSend : Act Node Edge → Bool
  | .send _ (.work (.register _)) => true
  | _ => false

def countsSearchReceive : Act Node Edge → Bool
  | .receive _ (.work (.search _)) => true
  | _ => false

def registrationPendingCount (s : LocalState Edge) : Nat :=
  ∑ e, (s.registrationPending e).length

private theorem pending_update_spends (s : LocalState Edge) (e : Edge)
    (flag : Bool) (tail : List Bool) (head : s.registrationPending e = flag :: tail) :
    registrationPendingCount
        {s with registrationPending := Function.update s.registrationPending e tail} + 1 =
      registrationPendingCount s := by
  change (∑ d : Edge, (Function.update s.registrationPending e tail d).length) + 1 = _
  unfold registrationPendingCount
  let rest := (Finset.univ : Finset Edge).erase e
  have first : ∑ d ∈ rest, (Function.update s.registrationPending e tail d).length =
      ∑ d ∈ rest, (s.registrationPending d).length := by
    apply Finset.sum_congr rfl
    intro d inRest
    rw [Function.update_of_ne (Finset.mem_erase.mp inRest).1]
  have updateTotal := Finset.sum_erase_add (s := (Finset.univ : Finset Edge))
    (f := fun d => (Function.update s.registrationPending e tail d).length) (Finset.mem_univ e)
  have previousTotal := Finset.sum_erase_add (s := (Finset.univ : Finset Edge))
    (f := fun d => (s.registrationPending d).length) (Finset.mem_univ e)
  change (∑ d ∈ rest, (Function.update s.registrationPending e tail d).length) + _ = _ at updateTotal
  rw [first, Function.update_self] at updateTotal
  rw [head, List.length_cons] at previousTotal
  change (∑ d ∈ rest, (s.registrationPending d).length) + _ = _ at previousTotal
  omega

private theorem engagement_keeps_pending_count (i : Node) (e : Edge) (s : LocalState Edge) :
    registrationPendingCount (engageOrAck G root i e s) = registrationPendingCount s := by
  unfold engageOrAck
  split <;> rfl

omit [DecidableEq Edge] in
private theorem activate_keeps_pending_count (i : Node) (s : LocalState Edge) :
    registrationPendingCount (activate G b old i s) = registrationPendingCount s := by
  unfold activate
  split <;> rfl

private theorem receive_pending_budget (i : Node) (e : Edge) (s : LocalState Edge) (job : Job) :
    registrationPendingCount (receiveWork G root b old parents i e job s) ≤
      registrationPendingCount s + (if countsSearchReceive (Node := Node) (.receive e (.work job)) then 2 else 0) := by
  unfold receiveWork
  split
  · omega
  · rw [engagement_keeps_pending_count]
    cases job with
    | register => exact le_rfl
    | wake tag =>
      change registrationPendingCount (if tag = b.base ∧ parents i = some e then activate G b old i s else s) ≤
        registrationPendingCount s
      split
      · rw [activate_keeps_pending_count]
      · exact le_rfl
    | search payload =>
      exact change_parent_notice_budget (G := G) i
        (DelayedSeed.acceptSearch G i b e payload s.search).work.parent
        ⟨s.search.work.parent,s.children,s.registrationPending⟩

private theorem local_notice_budget {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) :
    registrationPendingCount t + (if countsRegistrationSend a then 1 else 0) ≤
      registrationPendingCount s + (if countsSearchReceive a then 2 else 0) := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop => obtain ⟨_,rfl⟩ := move; exact le_rfl
  | respond _ result =>
    cases result
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    exact le_rfl
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      simp only [countsRegistrationSend,countsSearchReceive,Bool.false_eq_true,ite_false,Nat.add_zero,
        activate_keeps_pending_count, le_refl]
    | release => obtain ⟨_,_,_,_,_,_,rfl⟩ := move; exact le_rfl
  | send e frame =>
    cases frame with
    | acknowledgment => obtain ⟨_,_,_,rfl⟩ := move; exact le_rfl
    | work job =>
      cases job with
      | wake | search => obtain ⟨_,_,_,_,_,rfl⟩ := move; exact le_rfl
      | register flag =>
        obtain ⟨_,_,_,tail,head,rfl⟩ := move
        exact (pending_update_spends s e flag tail head).le
  | receive e frame =>
    cases frame with
    | acknowledgment => obtain ⟨_,rfl⟩ := move; exact le_rfl
    | work job =>
      obtain ⟨_,rfl⟩ := move
      simpa only [countsRegistrationSend,Bool.false_eq_true,ite_false,Nat.add_zero] using
        receive_pending_budget i e s job

variable [Fintype Node]

def networkRegistrationPending (s : Config Node Edge) : Nat :=
  ∑ i, registrationPendingCount (node s i)

private theorem notice_step {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root b old parents).step s a t) :
    networkRegistrationPending t + (if countsRegistrationSend a then 1 else 0) ≤
      networkRegistrationPending s + (if countsSearchReceive a then 2 else 0) := by
  let i := actor G a
  let rest := (Finset.univ : Finset Node).erase i
  have same : ∑ j ∈ rest, registrationPendingCount (node t j) =
      ∑ j ∈ rest, registrationPendingCount (node s j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [other_endpoint step (Finset.mem_erase.mp hj).1.symm]
  have splitBefore : (∑ j ∈ rest, registrationPendingCount (node s j)) +
      registrationPendingCount (node s i) = networkRegistrationPending s :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have splitAfter : (∑ j ∈ rest, registrationPendingCount (node t j)) +
      registrationPendingCount (node t i) = networkRegistrationPending t :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have charged := local_notice_budget (actor_step step)
  change registrationPendingCount (node t i) + _ ≤ registrationPendingCount (node s i) + _ at charged
  omega

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge] in
def registrationSendCount (r : Path (Config Node Edge) (Act Node Edge)) (n : Nat) : Nat :=
  Word.rank (fun k => (r.events.get? k).elim false (fun event => countsRegistrationSend event.1)) n

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge] in
def searchReceiveCount (r : Path (Config Node Edge) (Act Node Edge)) (n : Nat) : Nat :=
  Word.rank (fun k => (r.events.get? k).elim false (fun event => countsSearchReceive event.1)) n

/-- Each registration send consumed a notice generated after a physical search
receive. The balance includes notices still waiting at endpoints. -/
theorem actual_notice_balance {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) :
    networkRegistrationPending (r.stateAt n) + registrationSendCount r n ≤
      2 * searchReceiveCount r n := by
  induction n with
  | zero =>
    have empty (i : Node) : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
    simp [networkRegistrationPending, registrationPendingCount, empty, makeInitial,
      registrationSendCount, searchReceiveCount, Word.rank]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [registrationSendCount,searchReceiveCount,Word.rank,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have charged := notice_step (run.2 _ _ _ hit)
      rw [Path.poststate hit]
      simp only [registrationSendCount,searchReceiveCount,Word.rank,hit,Option.elim_some] at ih ⊢
      cases registered : countsRegistrationSend a <;> cases searched : countsSearchReceive a <;>
        simp [registered,searched] at charged ⊢ <;> omega


end DistributedAlgorithms.HybridBFS.Integrated


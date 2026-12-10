import DistributedAlgorithms.IOA.AsyncGHSConnectLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

private theorem emit_connect_membership {s : State Port} {p e : Port} {m : Packet} {l : Nat}
    (queued : (e, Packet.connect l) ∈ (emit s p m).outbox) :
    (e, Packet.connect l) ∈ s.outbox ∨ (p = e ∧ m = .connect l) := by
  rcases List.mem_append.mp queued with old | new
  · exact Or.inl old
  · exact Or.inr (Prod.mk.inj (List.mem_singleton.mp new).symm)

private theorem emit_no_connect {s : State Port} {p e : Port} {m : Packet} {l : Nat}
    (distinct : m ≠ .connect l) (queued : (e, Packet.connect l) ∈ (emit s p m).outbox) :
    (e, Packet.connect l) ∈ s.outbox := by
  rcases emit_connect_membership queued with old | ⟨_,new⟩
  · exact old
  · exact (distinct new).elim

private theorem relay_no_connect {s : State Port} {e : Port} {l : Nat}
    (queued : (e, Packet.connect l) ∈ (relayReport s).outbox) :
    (e, Packet.connect l) ∈ s.outbox := by
  unfold relayReport at queued
  split at queued
  · split at queued
    · exact queued
    · exact emit_no_connect (by simp) queued
  · exact queued

private theorem probe_no_connect {ports : List Port} {w : Port → Nat} {s : State Port}
    {e : Port} {l : Nat} (queued : (e, Packet.connect l) ∈ (probe ports w s).outbox) :
    (e, Packet.connect l) ∈ s.outbox := by
  unfold probe at queued
  split at queued
  · exact relay_no_connect (s := {s with testing := none}) queued
  · exact emit_no_connect (by simp) queued

private theorem update_no_connect {s : State Port} {p e : Port} {v : Option Nat} {l : Nat}
    (queued : (e, Packet.connect l) ∈ (updateBest s p v).outbox) :
    (e, Packet.connect l) ∈ s.outbox := by
  unfold updateBest at queued
  split at queued <;> exact queued

variable [DecidableEq Port]

def WakeConnect (ports : List Port) (w : Port → Nat) (s : State Port) (e : Port) (l : Nat) : Prop :=
  s.phase = .asleep ∧ least w ports = some e ∧ l = 0

private theorem wake_connect_generation {ports : List Port} {w : Port → Nat} {s : State Port}
    {e : Port} {l : Nat} (queued : (e, Packet.connect l) ∈ (wake ports w s).outbox) :
    (e, Packet.connect l) ∈ s.outbox ∨ WakeConnect ports w s e l := by
  unfold wake at queued
  split at queued
  · rename_i asleep
    split at queued
    · exact Or.inl queued
    · rename_i p leastPort
      rcases emit_connect_membership queued with old | ⟨rfl,tag⟩
      · exact Or.inl old
      · exact Or.inr ⟨asleep, leastPort, (Packet.connect.inj tag).symm⟩
  · exact Or.inl queued

def FollowConnect (s : State Port) (e : Port) (l : Nat) : Prop :=
  s.bestHop = some e ∧ s.status e ≠ .branch ∧ l = s.level

private theorem follow_connect_generation {s : State Port} {e : Port} {l : Nat}
    (queued : (e, Packet.connect l) ∈ (followBest s).outbox) :
    (e, Packet.connect l) ∈ s.outbox ∨ FollowConnect s e l := by
  unfold followBest at queued
  split at queued
  · exact Or.inl queued
  · rename_i p best
    split at queued
    · exact Or.inl (emit_no_connect (by simp) queued)
    · rename_i unmarked
      rcases emit_connect_membership queued with old | ⟨rfl,tag⟩
      · exact Or.inl old
      · exact Or.inr ⟨best,unmarked,(Packet.connect.inj tag).symm⟩

private theorem reject_no_connect {s : State Port} {p e : Port} {l : Nat}
    (queued : (e, Packet.connect l) ∈ (rejectBasic s p).outbox) :
    (e, Packet.connect l) ∈ s.outbox := by
  unfold rejectBasic at queued
  split at queued <;> exact queued

private theorem initiate_no_connect {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {l f k : Nat} {mode : Mode}
    (queued : (e, Packet.connect k) ∈ (receiveInitiate ports w s p l f mode).outbox) :
    (e, Packet.connect k) ∈ s.outbox := by
  have broadcast {children : List Port}
      (pending : (e, Packet.connect k) ∈
        s.outbox ++ children.map (fun d => (d, Packet.initiate l f mode))) :
      (e, Packet.connect k) ∈ s.outbox := by
    rcases List.mem_append.mp pending with old | forwarded
    · exact old
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp forwarded
      cases congrArg Prod.snd eq
  unfold receiveInitiate at queued
  dsimp only at queued
  split at queued
  · exact broadcast (probe_no_connect queued)
  · exact broadcast queued

/-- A newly staged Connect from an internal handler is either the wake
selection or follows a stored best hop. -/
inductive InternalConnectCause (ports : List Port) (w : Port → Nat) (s : State Port)
    (e : Port) (l : Nat) : Port → Packet → Prop
  | wakingConnect {p k} (wake : WakeConnect ports w s e l) :
      InternalConnectCause ports w s e l p (.connect k)
  | wakingTest {p k f} (wake : WakeConnect ports w s e l) :
      InternalConnectCause ports w s e l p (.test k f)
  | changeRoot {p} (route : FollowConnect s e l) :
      InternalConnectCause ports w s e l p .changeRoot
  | parentReport {p v} (route : FollowConnect s e l) (parent : s.parent = some p)
      (phase : s.phase ≠ .searching) (improvement : improves s.bestWeight v = true) :
      InternalConnectCause ports w s e l p (.report v)

theorem dispatch_connect_generation {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {m : Packet} {l : Nat}
    (queued : (e, Packet.connect l) ∈ (dispatch ports w s p m).outbox) :
    (e, Packet.connect l) ∈ s.outbox ∨ InternalConnectCause ports w s e l p m := by
  cases m with
  | connect k =>
    have woken : (e, Packet.connect l) ∈ (wake ports w s).outbox := by
      change (e, Packet.connect l) ∈ (receiveConnect ports w s p k).outbox at queued
      unfold receiveConnect at queued
      dsimp only at queued
      split at queued
      · split at queued
        · exact queued
        · split at queued <;> exact emit_no_connect (by simp) queued
      · split at queued
        · exact queued
        · exact emit_no_connect (by simp) queued
    exact (wake_connect_generation woken).imp_right InternalConnectCause.wakingConnect
  | initiate => exact Or.inl (initiate_no_connect queued)
  | test k f =>
    have woken : (e, Packet.connect l) ∈ (wake ports w s).outbox := by
      change (e, Packet.connect l) ∈ (receiveTest ports w s p k f).outbox at queued
      unfold receiveTest at queued
      dsimp only at queued
      split at queued
      · exact queued
      · split at queued
        · exact emit_no_connect (by simp) queued
        · split at queued
          · exact reject_no_connect (probe_no_connect queued)
          · exact reject_no_connect (emit_no_connect (by simp) queued)
    exact (wake_connect_generation woken).imp_right InternalConnectCause.wakingTest
  | accept =>
    exact Or.inl (update_no_connect (s := {s with testing := none}) (relay_no_connect queued))
  | reject => exact Or.inl (reject_no_connect (probe_no_connect queued))
  | report v =>
    change (e, Packet.connect l) ∈ (receiveReport s p v).outbox at queued
    unfold receiveReport at queued
    split at queued
    · exact Or.inl (update_no_connect (s := {s with reportsDue := s.reportsDue - 1})
        (relay_no_connect queued))
    · rename_i parent
      split at queued
      · exact Or.inl queued
      · rename_i phase
        split at queued
        · rename_i improvement
          exact (follow_connect_generation queued).imp_right fun route =>
            .parentReport route (Classical.not_not.mp parent) phase improvement
        · split at queued <;> exact Or.inl queued
  | changeRoot =>
    exact (follow_connect_generation queued).imp_right InternalConnectCause.changeRoot

variable {G : Links Node Port}

theorem local_connect_generation {i : Node} {s t : State Port} {a : Action Node Port}
    {e : Port} {l : Nat} (step : localStep G i s a t)
    (old : (e, Packet.connect l) ∉ s.outbox) (new : (e, Packet.connect l) ∈ t.outbox) :
    (a = .invoke i () ∧ WakeConnect (G.incident i) G.weight s e l) ∨
      ∃ p packet tail, a = .internal i () ∧ s.inbox = (p,packet) :: tail ∧
        InternalConnectCause (G.incident i) G.weight {s with inbox := tail} e l p packet := by
  cases a with
  | respond _ x => exact x.elim
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact (old new).elim
  | send =>
    obtain ⟨_,_,_,head,rfl⟩ := step
    exact (old (head ▸ List.mem_cons_of_mem _ new)).elim
  | invoke j x =>
    cases x
    obtain ⟨rfl,rfl⟩ := step
    unfold wakeInput at new
    split at new
    · exact (old new).elim
    · rcases wake_connect_generation new with previous | generated
      · exact (old previous).elim
      · exact Or.inl ⟨rfl,generated⟩
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,packet⟩ := entry
      simp only [handle,head] at new
      rcases dispatch_connect_generation new with previous | generated
      · exact (old previous).elim
      · exact Or.inr ⟨p,packet,tail,rfl,rfl,generated⟩

variable [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}

theorem actual_connect_generation (run : r.IsExecution (network G))
    {j i a t e l} (event : r.events.get? j = some (a,t))
    (old : (e, Packet.connect l) ∉ (r.stateAt j (.inl i)).outbox)
    (new : (e, Packet.connect l) ∈ (t (.inl i)).outbox) :
    let s := r.stateAt j (.inl i)
    (a = .invoke i () ∧ WakeConnect (G.incident i) G.weight s e l) ∨
      ∃ p packet tail, a = .internal i () ∧ s.inbox = (p,packet) :: tail ∧
        InternalConnectCause (G.incident i) G.weight {s with inbox := tail} e l p packet := by
  have part : Participates (process G i) (r.stateAt j (.inl i)) a (t (.inl i)) :=
    (run.2 j a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (old (part ▸ new)).elim
  · exact local_connect_generation part old new

omit [DecidableEq Node] in
private theorem wake_keeps_probe_slot (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).testing = s.testing := by
  unfold wake
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Node] in
private theorem follow_keeps_probe_slot (s : State Port) : (followBest s).testing = s.testing := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

omit [DecidableEq Node] in
private theorem connect_keeps_probe_slot (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) :
    (receiveConnect ports w s p l).testing = s.testing := by
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact wake_keeps_probe_slot _ _ _
    · split <;> exact wake_keeps_probe_slot _ _ _
  · split <;> exact wake_keeps_probe_slot _ _ _

def LiveConnectRoute (r : Path (Config Node Port) (Action Node Port))
    (j : Nat) (i : Node) (e : Port) (l : Nat) : Prop :=
  let s := r.stateAt j (.inl i)
  s.testing = some e ∧ s.status e = .basic ∧ s.bestHop = some e ∧ s.level = l ∧
    ∃ p packet tail, s.inbox = (p,packet) :: tail ∧
      (packet = .changeRoot ∨ ∃ v, packet = .report v ∧ s.parent = some p ∧
        s.phase ≠ .searching ∧ improves s.bestWeight v = true)

private theorem live_connect_generation (run : r.IsExecution (network G))
    {j i a t e l} (event : r.events.get? j = some (a,t))
    (old : (e, Packet.connect l) ∉ (r.stateAt j (.inl i)).outbox)
    (new : (e, Packet.connect l) ∈ (t (.inl i)).outbox)
    (live : (t (.inl i)).testing = some e) :
    a = .internal i () ∧ LiveConnectRoute r j i e l := by
  let s := r.stateAt j (.inl i)
  have notWaking (sleep : s.phase = .asleep) (unchanged : (t (.inl i)).testing = s.testing) :
      False := by
    have noCore := sleeping_core_invariant.stateAt run j i sleep
    have empty := coreless_slot_empty run j i noCore
    have now := unchanged.trans empty
    rw [live] at now
    cases now
  have onRoute (route : FollowConnect s e l) (unchanged : (t (.inl i)).testing = s.testing) :
      s.testing = some e ∧ s.status e = .basic ∧ s.bestHop = some e ∧ s.level = l := by
    have slot := unchanged.symm.trans live
    have notRejected := active_port_unrejected_invariant.stateAt run j i e slot
    have basic : s.status e = .basic := by
      cases h : s.status e
      · rfl
      · exact (route.2.1 h).elim
      · exact (notRejected h).elim
    exact ⟨slot,basic,route.1,route.2.2.symm⟩
  rcases actual_connect_generation run event old new with
    ⟨rfl, woke⟩ | ⟨p, packet, tail, rfl, head, cause⟩
  · exact (notWaking woke.1 (network_testing_unchanged (run.2 _ _ _ event)
      (by intro equality; cases equality))).elim
  · have effect := service_head_effect run.2 event head
    cases cause with
    | wakingConnect woke =>
      exact (notWaking woke.1 ((congrArg State.testing effect).trans
        (connect_keeps_probe_slot _ _ _ _ _))).elim
    | wakingTest woke =>
      have noCore := sleeping_core_invariant.stateAt run j i woke.1
      have after := coreless_receiver_defers_test run event head noCore
      exact (notWaking woke.1 ((congrArg State.testing after).trans
        (wake_keeps_probe_slot _ _ _))).elim
    | changeRoot route =>
      obtain ⟨slot,basic,best,level⟩ := onRoute route
        ((congrArg State.testing effect).trans (follow_keeps_probe_slot _))
      exact ⟨rfl,slot,basic,best,level,p,.changeRoot,tail,head,Or.inl rfl⟩
    | parentReport route parent phase improvement =>
      have after : (t (.inl i)).testing = s.testing := by
        rw [effect]
        change (receiveReport {s with inbox := tail} p _).testing = _
        unfold receiveReport
        dsimp only
        rw [ite_eq_right (not_not_intro parent), ite_eq_right phase, ite_eq_left improvement]
        exact follow_keeps_probe_slot _
      obtain ⟨slot,basic,best,level⟩ := onRoute route after
      exact ⟨rfl,slot,basic,best,level,p,_,tail,head,Or.inr ⟨_,rfl,parent,phase,improvement⟩⟩

/-- A Connect sent with a live probe on its own port was generated by
following a best hop while that same probe was already active on a Basic port. -/
theorem sent_connect_with_live_slot_has_route (run : r.IsExecution (network G))
    {n e l t} (sent : r.events.get? n = some (.send e (.connect l),t))
    (live : (r.stateAt n (.inl (G.source e))).testing = some e) :
    ∃ j < n, ∃ u, r.events.get? j = some (.internal (G.source e) (),u) ∧
      LiveConnectRoute r j (G.source e) e l := by
  obtain ⟨j, earlier, a, u, event, old, window⟩ := sent_connect_has_staging_snapshot run sent
  have next : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have new := next ▸ (window (j+1) (Nat.lt_succ_self j) earlier).1
  have liveAtStage := (window n earlier le_rfl).2.2.2.symm.trans live
  obtain ⟨rfl, route⟩ := live_connect_generation run event old new liveAtStage
  exact ⟨j,earlier,u,event,route⟩

/-- In the absorption case of a live Branch promotion, a reverse probe
that remains active at observation requires a concrete earlier best-hop
decision on the remote Basic port while that same probe was live. -/
theorem opposing_live_slots_require_best_hop (run : r.IsExecution (network G))
    {n i p} (promotion : LiveBranchPromotion r n i p)
    (opposite : (r.stateAt n (.inl (G.target p))).testing = some (G.reverse p)) :
    (∃ j < promotion.index, ∃ k < j, ∃ l t u,
      r.events.get? j = some (.send (G.reverse p) (.connect l),t) ∧
      r.events.get? k = some (.internal (G.target p) (),u) ∧
      l < (r.stateAt promotion.index (.inl i)).level ∧
      LiveConnectRoute r k (G.target p) (G.reverse p) l) ∨
    (∃ q packet tail, (r.stateAt promotion.index (.inl i)).bestHop = some p ∧
      (r.stateAt promotion.index (.inl i)).inbox = (q,packet) :: tail ∧
      (packet = .changeRoot ∨ ∃ v, packet = .report v ∧
        (r.stateAt promotion.index (.inl i)).parent = some q ∧
        (r.stateAt promotion.index (.inl i)).phase ≠ .searching ∧
        improves (r.stateAt promotion.index (.inl i)).bestWeight v = true)) := by
  rcases live_promotion_reverse_slot_trace run promotion opposite with
    ⟨j, earlier, l, t, sent, _, lower, window⟩ | ⟨best,q,packet,tail,head,trigger⟩
  · have live := window j le_rfl (earlier.trans promotion.prior).le
    have atSource : (r.stateAt j (.inl (G.source (G.reverse p)))).testing = some (G.reverse p) := by
      rw [G.source_reverse]
      exact live
    obtain ⟨k, generatedEarlier, u, generated, route⟩ :=
      sent_connect_with_live_slot_has_route run sent atSource
    rw [G.source_reverse] at generated route
    exact Or.inl ⟨j,earlier,k,generatedEarlier,l,t,u,sent,generated,lower,route⟩
  · exact Or.inr ⟨q,packet,tail,best,head,trigger⟩

/-- A live test and the saved best hop point to the same Basic port. -/
def BasicBestHopConflict (s : State Port) (p : Port) : Prop :=
  s.testing = some p ∧ s.status p = .basic ∧ s.bestHop = some p

/-- Both ways of promoting a Branch port while opposite tests remain live
require an earlier collision of the saved best hop and a live Basic slot. -/
theorem opposing_branch_slots_require_basic_best_hop (run : r.IsExecution (network G))
    {n i p} (promotion : LiveBranchPromotion r n i p)
    (opposite : (r.stateAt n (.inl (G.target p))).testing = some (G.reverse p)) :
    (∃ j < n, BasicBestHopConflict (r.stateAt j (.inl (G.target p))) (G.reverse p)) ∨
    BasicBestHopConflict (r.stateAt promotion.index (.inl i)) p := by
  rcases opposing_live_slots_require_best_hop run promotion opposite with
    ⟨j, earlier, k, generatedEarlier, l, t, u, sent, generated, lower, route⟩ |
    ⟨q, packet, tail, best, head, trigger⟩
  · exact Or.inl ⟨k,generatedEarlier.trans (earlier.trans promotion.prior),
      route.1,route.2.1,route.2.2.1⟩
  · have slot := promotion.liveThrough promotion.index le_rfl promotion.prior.le
    have notRejected := active_port_unrejected_invariant.stateAt run promotion.index i p slot
    have basic : (r.stateAt promotion.index (.inl i)).status p = .basic := by
      cases status : (r.stateAt promotion.index (.inl i)).status p
      · rfl
      · exact (promotion.beforeBranch status).elim
      · exact (notRejected status).elim
    exact Or.inr ⟨slot,basic,best⟩

/-- Excluding an earlier Basic best-hop collision suffices for mutual
exclusion of opposite probes on a currently Branch edge. -/
theorem branch_excludes_opposite_slot_of_no_earlier_conflict (run : r.IsExecution (network G))
    {n i p} (slot : (r.stateAt n (.inl i)).testing = some p)
    (branch : (r.stateAt n (.inl i)).status p = .branch)
    (noConflict : ∀ j < n, ∀ x e, ¬ BasicBestHopConflict (r.stateAt j (.inl x)) e) :
    (r.stateAt n (.inl (G.target p))).testing ≠ some (G.reverse p) := by
  intro opposite
  obtain ⟨promotion⟩ := active_branch_has_live_promotion run n i p slot branch
  rcases opposing_branch_slots_require_basic_best_hop run promotion opposite with
    ⟨j, earlier, remote⟩ | localConflict
  · exact noConflict j earlier _ _ remote
  · exact noConflict promotion.index promotion.prior _ _ localConflict


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncHSReplyEvidence
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log

/-! Send accounting for asynchronous Hirschberg–Sinclair. -/
namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Side Packet directedOffset directedOffset_forward directedOffset_backward)
open scoped BigOperators

local instance : Fintype Side :=
  ⟨{.left, .right}, by intro d; cases d <;> simp⟩

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

private theorem new_reply_distance (distinct : Function.Injective uid)
    {e : Edge n} {id k : Nat} {dir : Side} (path : ProbeAt uid e (.out id k dir 0))
    (greater : uid (topology.target e) < id) :
    replyDistance uid id (topology.target e) dir = 2^k := by
  obtain ⟨side,origin,d,identity,proper,position,budget,_⟩ := path
  have target : topology.target e = directedOffset origin dir (d+1) := by
    change HS.route e.1 e.2 = _
    rw [side,position,directedOffset_forward _ _ _ proper]
  have within : d+1 < n := by
    by_contra! full
    have lap : d+1 = n := by omega
    have returns : directedOffset origin dir n = origin := by
      cases dir <;> simp [directedOffset]
    rw [target,lap,returns,identity] at greater
    omega
  rw [replyDistance_eq distinct within identity target.symm]
  omega

private theorem forwarded_reply_distance (distinct : Function.Injective uid)
    {e : Edge n} {id k : Nat} {dir : Side} (path : ReplyAt uid e (.reply id k dir)) :
    replyDistance uid id (topology.target e) dir = replyDistance uid id e.1 dir - 1 := by
  obtain ⟨side,origin,d,identity,positive,withinRadius,position,upper,_⟩ := path
  have proper : d < n := lt_of_le_of_lt withinRadius upper
  have target : topology.target e = directedOffset origin dir (d-1) := by
    change HS.route e.1 e.2 = _
    rw [side,position,show d = (d-1)+1 by omega]
    exact directedOffset_backward _ _ _ (by omega)
  rw [replyDistance_eq distinct proper identity position.symm,
    replyDistance_eq distinct (by omega) identity target.symm]

private noncomputable def outFuel (uid : Fin n → Nat) (i : Fin n) (out : HS.Outbox) : Nat :=
  (out.map fun (d,p) => pendingFuel uid (i,d) p).sum

/-- A delivery either consumes its packet or leaves at most the credit it
removed from the link in the endpoint's queue. -/
private theorem receive_emitted_fuel {e : Edge n} {s : HS.Local} {p : Packet}
    (distinct : Function.Injective uid) (outbound : ProbeAt uid e p) (returning : ReplyAt uid e p) :
    outFuel uid (topology.target e) (HS.receive (uid (topology.target e)) s p).2 ≤ channelFuel uid e p := by
  cases p with
  | out id k dir remaining =>
    simp only [HS.receive]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    split
    · rename_i different notSmaller boundary
      subst remaining
      simp [outFuel,pendingFuel,channelFuel,new_reply_distance distinct outbound (by omega)]
    · rename_i notEmpty
      simp only [outFuel,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        pendingFuel,channelFuel]
      omega
  | reply id k dir =>
    simp only [HS.receive]
    split
    · split
      · cases dir <;> exact Nat.zero_le _
      · exact Nat.zero_le _
    · simp [outFuel,pendingFuel,channelFuel,forwarded_reply_distance distinct returning]

private noncomputable def portFuel (uid : Fin n → Nat) (s : Local) (e : Edge n) : Nat :=
  ((s.pending e.2).map (pendingFuel uid e)).sum

private noncomputable def endpointFuel (uid : Fin n → Nat) (s : Config n) (i : Fin n) : Nat :=
  portFuel uid (node s i) (i,.left) + portFuel uid (node s i) (i,.right)

private noncomputable def linkFuel (uid : Fin n → Nat) (s : Config n) (e : Edge n) : Nat :=
  ((queue s e).map (channelFuel uid e)).sum

/-- Remaining credit over every waiting packet, both local and in transit. -/
noncomputable def potential (uid : Fin n → Nat) (s : Config n) : Nat :=
  (∑ i, endpointFuel uid s i) + ∑ e, linkFuel uid s e

private theorem outFuel_split (i : Fin n) (out : HS.Outbox) :
    (((appendOut (fun _ => []) out .left).map (pendingFuel uid (i,.left))).sum +
      ((appendOut (fun _ => []) out .right).map (pendingFuel uid (i,.right))).sum) =
        outFuel uid i out := by
  induction out with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨d,p⟩ := hd
    cases d <;> simp [appendOut,outFuel,List.filterMap] at ih ⊢ <;> omega

private theorem endpoint_append {s t : Config n} {i : Fin n} {out : HS.Outbox}
    (update : (node t i).pending = appendOut (node s i).pending out) :
    endpointFuel uid t i = endpointFuel uid s i + outFuel uid i out := by
  have credit := outFuel_split (uid := uid) i out
  unfold endpointFuel portFuel
  rw [update]
  simp only [appendOut,List.nil_append,List.map_append,List.sum_append] at credit ⊢
  omega

private theorem sum_except {α : Type} [Fintype α] [DecidableEq α] (f g : α → Nat) (i : α)
    (agree : ∀ j, j ≠ i → f j = g j) :
    (∑ j, f j) + g i = (∑ j, g j) + f i := by
  have eq : ∑ j ∈ (Finset.univ.erase i), f j = ∑ j ∈ (Finset.univ.erase i), g j := by
    apply Finset.sum_congr rfl
    intro j mem
    exact agree j (Finset.mem_erase.mp mem).1
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i),
    ← Finset.sum_erase_add _ g (Finset.mem_univ i),eq]
  omega

private theorem send_potential (distinct : Function.Injective uid) {s t : Config n}
    {i : Fin n} {d : Side} {p : Packet} (safe : RepliesValid uid s)
    (move : (network uid).step s (.send (i,d) p) t) : potential uid s = potential uid t + 1 := by
  obtain ⟨_,rest,head,update⟩ := send_node move
  have credit : endpointFuel uid s i = endpointFuel uid t i + pendingFuel uid (i,d) p := by
    have pending : (node t i).pending = Function.update (node s i).pending d rest := by
      rw [update]
    unfold endpointFuel portFuel
    rw [pending]
    cases d <;> simp [head] <;> omega
  have actual : p ∈ (node s i).pending d := by simp [head]
  have packet := sending_spends_one distinct (safe.1 i d p actual)
  have link : linkFuel uid t (i,d) = linkFuel uid s (i,d) + channelFuel uid (i,d) p := by
    simp [linkFuel,send_queue move,List.sum_append]
  have endpoints := sum_except (endpointFuel uid s) (endpointFuel uid t) i
    (fun j ne => by simp only [endpointFuel,portFuel,other_node move ne])
  have links := sum_except (linkFuel uid s) (linkFuel uid t) (i,d)
    (fun e ne => by rw [linkFuel,linkFuel,other_queue move (by simp [messagesOn,Ne.symm ne])])
  unfold potential
  omega

private theorem receive_potential (distinct : Function.Injective uid) {s t : Config n}
    {e : Edge n} {p : Packet} (probe : Invariant uid s) (replySafe : RepliesValid uid s)
    (move : (network uid).step s (.receive e p) t) : potential uid t ≤ potential uid s := by
  have head := receive_queue move
  have present : p ∈ queue s e := by simp [head]
  have link : linkFuel uid s e = channelFuel uid e p + linkFuel uid t e := by simp [linkFuel,head]
  let i := topology.target e
  have endpoint : endpointFuel uid t i ≤ endpointFuel uid s i + channelFuel uid e p := by
    by_cases stopped : (node s i).stopped = true
    · have unchanged : node t i = node s i := by simp [i,receive_node move,incoming,stopped]
      simp [endpointFuel,portFuel,unchanged]
    · have emitted : (node t i).pending = appendOut (node s i).pending
          (HS.receive (uid i) (node s i).search p).2 := by
        rw [show node t i = incoming (uid i) (node s i) p from receive_node move]
        simp [incoming,stopped]
      rw [endpoint_append emitted]
      exact Nat.add_le_add_left
        (receive_emitted_fuel distinct (probe.2.1 e p present) (replySafe.2 e p present)) _
  have endpoints := sum_except (endpointFuel uid s) (endpointFuel uid t) i
    (fun j ne => by simp only [endpointFuel,portFuel,other_node move ne])
  have links := sum_except (linkFuel uid s) (linkFuel uid t) e
    (fun d ne => by rw [linkFuel,linkFuel,other_queue move (by simp [messagesOn,Ne.symm ne])])
  unfold potential
  omega

private theorem outFuel_probes (i : Fin n) (phase : Nat) :
    outFuel uid i (HS.probes (uid i) phase) = 4 * 2^phase := by
  have pos := Nat.two_pow_pos phase
  simp only [outFuel, HS.probes, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, pendingFuel]
  omega

private theorem initial_potential {s : Config n} (init : (network uid).initial s) :
    potential uid s = 4*n := by
  have nodes (i : Fin n) : endpointFuel uid s i = 4 := by
    have pending : (node s i).pending = appendOut (fun _ => []) (HS.probes (uid i) 0) := by
      rw [initial_node init]
      rfl
    unfold endpointFuel portFuel
    rw [pending]
    rw [outFuel_split, outFuel_probes]
    rfl
  have links (e : Edge n) : linkFuel uid s e = 0 := by simp [linkFuel,initial_queue init]
  simp [potential,nodes,links,Nat.mul_comm]

private theorem advance_potential {s t : Config n} {i : Fin n}
    (move : (network uid).step s (.internal i ()) t) :
    potential uid t = potential uid s + 8 * 2^(node s i).search.phase := by
  obtain ⟨_, ⟨leftAck,rightAck,unelected⟩, phaseChange⟩ := advance_node move
  have update : (node t i).pending = appendOut (node s i).pending
      (HS.probes (uid i) ((node s i).search.phase+1)) := by
    rw [phaseChange]
    simp [nextPhase,HS.finish,leftAck,rightAck,unelected]
  have endpoint := endpoint_append (uid := uid) update
  rw [outFuel_probes, pow_succ] at endpoint
  have endpoints := sum_except (endpointFuel uid s) (endpointFuel uid t) i
    (fun j ne => by simp only [endpointFuel,portFuel,other_node move ne])
  have links (e : Edge n) : linkFuel uid t e = linkFuel uid s e := by
    rw [linkFuel,linkFuel,other_queue move rfl]
  simp only [potential,links]
  omega

private theorem no_queue_change {s t : Config n} {a : Act n}
    (move : (network uid).step s a t)
    (ports : ∀ i, (node t i).pending = (node s i).pending)
    (quiet : ∀ e, messagesOn e a = false) :
    potential uid t = potential uid s := by
  have endpoints (i : Fin n) : endpointFuel uid t i = endpointFuel uid s i := by
    simp only [endpointFuel,portFuel,ports]
  have links (e : Edge n) : linkFuel uid t e = linkFuel uid s e := by
    rw [linkFuel,linkFuel,other_queue move (quiet e)]
  simp [potential,endpoints,links]

private theorem respond_potential {s t : Config n} {i : Fin n}
    (move : (network uid).step s (.respond i ()) t) : potential uid t = potential uid s := by
  apply no_queue_change move _ (fun _ => rfl)
  intro j
  by_cases same : j = i
  · subst j
    rw [(respond_node move).2.2.2]
  · rw [other_node move same]

private theorem stop_potential {s t : Config n} {i : Fin n}
    (move : (network uid).step s (.stop i) t) : potential uid t = potential uid s := by
  apply no_queue_change move _ (fun _ => rfl)
  intro j
  by_cases same : j = i
  · subst j
    rw [stop_node move]
  · rw [other_node move same]

omit [NeZero n] in
private theorem successors_init (r : Path (Config n) (Act n)) (k : Nat) :
    successors r k 0 = ∅ := by
  classical
  ext i
  simp [successors]

omit [NeZero n] in
private theorem successor_push {r : Path (Config n) (Act n)} {q cut : Nat}
    (quiet : ∀ i t, r.events.get? cut ≠ some (.internal i (),t)) :
    successors r q (cut+1) = successors r q cut := by
  classical
  ext i
  simp only [successors,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,less,t,occurred,phase⟩
    have prior : j < cut := by
      by_contra! notBefore
      obtain rfl : j = cut := by omega
      exact quiet i t occurred
    exact ⟨j,prior,t,occurred,phase⟩
  · rintro ⟨j,less,t,occurred,phase⟩
    exact ⟨j,by omega,t,occurred,phase⟩

omit [NeZero n] in
private theorem successor_advance {r : Path (Config n) (Act n)} {q cut : Nat}
    {i : Fin n} {t : Config n} (hit : r.events.get? cut = some (.internal i (),t)) :
    successors r q (cut+1) =
      if q = (node (r.stateAt cut) i).search.phase then insert i (successors r q cut)
      else successors r q cut := by
  classical
  ext j
  split
  next eq =>
    simp only [Finset.mem_insert,successors,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,before,u,action,phase⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with lt | rfl
      · exact Or.inr ⟨a,lt,u,action,phase⟩
      · rw [hit] at action
        cases action
        exact Or.inl rfl
    · rintro (rfl | ⟨a,before,u,action,phase⟩)
      · exact ⟨cut,by omega,t,hit,eq.symm⟩
      · exact ⟨a,by omega,u,action,phase⟩
  next ne =>
    simp only [successors,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,before,u,action,phase⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with lt | rfl
      · exact ⟨a,lt,u,action,phase⟩
      · rw [hit] at action
        cases action
        exact (ne phase.symm).elim
    · rintro ⟨a,before,u,action,phase⟩
      exact ⟨a,by omega,u,action,phase⟩

omit [NeZero n] in
private theorem budget_unchanged {r : Path (Config n) (Act n)} {m cut : Nat}
    (quiet : ∀ i t, r.events.get? cut ≠ some (.internal i (),t)) :
    launchBudget r m (cut+1) = launchBudget r m cut := by
  unfold launchBudget
  simp_rw [successor_push quiet]

private theorem budget_advance (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {m cut : Nat} {i : Fin n} {t : Config n} (coverage : n ≤ 2^m)
    (hit : r.events.get? cut = some (.internal i (),t)) :
    launchBudget r m (cut+1) = launchBudget r m cut + 8*2^(node (r.stateAt cut) i).search.phase := by
  classical
  let phase := (node (r.stateAt cut) i).search.phase
  have bound : phase < m := advance_exponent_lt distinct run coverage hit
  have fresh : i ∉ successors r phase cut := by
    intro member
    simp only [successors,Finset.mem_filter,Finset.mem_univ,true_and] at member
    obtain ⟨j,before,s,earlier,previous⟩ := member
    have same := successor_launch_once run earlier hit previous
    omega
  have increments (q : Nat) :
      (successors r q (cut+1)).card * (8*2^q) =
        (successors r q cut).card * (8*2^q) + if q = phase then 8*2^phase else 0 := by
    rw [successor_advance hit]
    by_cases eq : q = phase
    · subst q
      simp [phase,Finset.card_insert_of_notMem fresh, Nat.add_mul]
    · have test : q ≠ (node (r.stateAt cut) i).search.phase := eq
      simp [test,eq]
  simp only [launchBudget]
  simp_rw [increments]
  rw [Finset.sum_add_distrib, Nat.add_assoc]
  congr 2
  change (∑ q ∈ Finset.range m, if q = phase then 8*2^phase else 0) = 8*2^phase
  let allowance (q : Nat) := if q = phase then 8*2^phase else 0
  change (∑ q ∈ Finset.range m, allowance q) = 8*2^phase
  rw [← Finset.sum_erase_add _ allowance (Finset.mem_range.mpr bound)]
  have zero : (∑ q ∈ (Finset.range m).erase phase, allowance q) = 0 := by
    apply Finset.sum_eq_zero
    intro q member
    simp [allowance,(Finset.mem_erase.mp member).1]
  simp [zero,allowance]

/-- The global count plus the remaining packet credit is bounded by the
actual launches in an arbitrary initialized execution prefix. -/
theorem sends_add_potential_le (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {m : Nat} (coverage : n ≤ 2^m) (k : Nat) :
    PointToPoint.sendCount r k + potential uid (r.stateAt k) ≤ launchBudget r m k := by
  induction k with
  | zero =>
    change 0 + potential uid r.start ≤ launchBudget r m 0
    simp [initial_potential run.1,launchBudget,successors_init]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have stationary := budget_unchanged (r := r) (m := m) (cut := k) (by simp [hit])
      simpa [PointToPoint.sendCount,Word.count_succ,Path.stateAt,hit,stationary] using ih
    | some event =>
      obtain ⟨action,t⟩ := event
      have move := run.2 k action t hit
      rw [Path.poststate hit]
      cases action with
      | invoke _ x => exact x.elim
      | send e p =>
        obtain ⟨i,d⟩ := e
        have credit := send_potential distinct ((reply_invariant distinct).stateAt run k) move
        have budget := budget_unchanged (r := r) (m := m) (cut := k) (by simp [hit])
        rw [PointToPoint.sendCount_at_send hit,budget]
        omega
      | receive e p =>
        have credit := receive_potential distinct ((network_invariant distinct).stateAt run k)
          ((reply_invariant distinct).stateAt run k) move
        have budget := budget_unchanged (r := r) (m := m) (cut := k) (by simp [hit])
        simp only [PointToPoint.sendCount,Word.count_succ,hit,Option.bind_some,
          Option.isSome_none,Bool.false_eq_true,ite_false,Nat.add_zero,budget] at *
        omega
      | stop i =>
        have budget := budget_unchanged (r := r) (m := m) (cut := k) (by simp [hit])
        simpa [PointToPoint.sendCount,Word.count_succ,hit,stop_potential move,budget] using ih
      | respond i u =>
        cases u
        have budget := budget_unchanged (r := r) (m := m) (cut := k) (by simp [hit])
        simpa [PointToPoint.sendCount,Word.count_succ,hit,respond_potential move,budget] using ih
      | internal i u =>
        cases u
        have budget := budget_advance distinct run coverage hit
        have credit := advance_potential move
        simp only [PointToPoint.sendCount,Word.count_succ,hit,Option.bind_some,Option.isSome_none,
          Bool.false_eq_true,ite_false,Nat.add_zero,budget,credit] at *
        omega

/-- At most O(n log n) actual sends occur, including prefixes of unfair
executions and executions in which processes stop. -/
theorem sends_le_logarithmic (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (k : Nat) :
    PointToPoint.sendCount r k ≤ 4*n + 8*n*Nat.clog 2 n := by
  exact (Nat.le_add_right ..).trans ((sends_add_potential_le distinct run
    (Nat.le_pow_clog (by decide) n) k).trans
      (launchBudget_le distinct run (Nat.clog 2 n) k))

end DistributedAlgorithms.AsyncHS

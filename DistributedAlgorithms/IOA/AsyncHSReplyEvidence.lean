import DistributedAlgorithms.IOA.AsyncHSLiveness
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Provenance for the positive replies used to qualify later probe phases. -/
namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Side Packet directedOffset directedOffset_backward directedOffset_forward directedOffset_ne)

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

def Dominates (uid : Fin n → Nat) (i : Fin n) (dir : Side) (radius : Nat) : Prop :=
  radius < n ∧ ∀ j, 0 < j → j ≤ radius → uid (directedOffset i dir j) < uid i

/-- A positive reply certifies the complete outward prefix it retraces. -/
def ReplyAt (uid : Fin n → Nat) (e : Edge n) : Packet → Prop
  | .out .. => True
  | .reply id phase dir =>
      e.2 = dir.reverse ∧
        ∃ origin : Fin n, ∃ d : Nat, uid origin = id ∧ 0 < d ∧ d ≤ 2^phase ∧
          e.1 = directedOffset origin dir d ∧ Dominates uid origin dir (2^phase)

private theorem append_out_spec {before : Side → List Packet} {out : HS.Outbox}
    {p : Packet} {d : Side} (mem : p ∈ appendOut before out d) :
    p ∈ before d ∨ (d,p) ∈ out := by
  simp only [appendOut, List.mem_append, List.mem_filterMap] at mem
  rcases mem with old | ⟨⟨port,q⟩,member,found⟩
  · exact Or.inl old
  · split at found <;> simp_all

private theorem return_created {e : Edge n} {id phase : Nat} {dir : Side}
    (path : ProbeAt uid e (.out id phase dir 0)) (larger : uid (topology.target e) < id) :
    ReplyAt uid (topology.target e,dir.reverse) (.reply id phase dir) := by
  obtain ⟨orient,origin,d,owner,proper,position,budget,traversed⟩ := path
  have next : topology.target e = directedOffset origin dir (d+1) := by
    change HS.route e.1 e.2 = _
    rw [orient,position,directedOffset_forward _ _ _ proper]
  have strict : d+1 < n := by
    by_contra! reach
    have lap : d+1 = n := by omega
    have full : directedOffset origin dir n = origin := by
      cases dir <;> simp [directedOffset]
    rw [next,lap,full,owner] at larger
    exact (Nat.lt_irrefl _) larger
  refine ⟨rfl,origin,d+1,owner,by omega,by omega,next,by omega,?_⟩
  intro j pos within
  by_cases last : j = d+1
  · rw [← owner] at larger
    rw [last,← next]
    exact larger
  · rw [owner]
    exact traversed j pos (by omega)

private theorem return_forwarded {e : Edge n} {id phase : Nat} {dir : Side}
    (path : ReplyAt uid e (.reply id phase dir)) (other : id ≠ uid (topology.target e)) :
    ReplyAt uid (topology.target e,dir.reverse) (.reply id phase dir) := by
  obtain ⟨orient,origin,d,owner,pos,cap,position,dominates⟩ := path
  have prev : topology.target e = directedOffset origin dir (d-1) := by
    change HS.route e.1 e.2 = _
    rw [orient, position, show d = (d-1)+1 by omega]
    exact directedOffset_backward _ _ _ (by have := dominates.1; omega)
  have away : 0 < d-1 := by
    by_contra! arrive
    have zero : d-1 = 0 := by omega
    exact other (by rw [prev,zero,HS.directedOffset_zero,owner])
  exact ⟨rfl,origin,d-1,owner,away,by omega,prev,dominates⟩

private theorem emit_reply {e : Edge n} {s : HS.Local} {q p : Packet} {dir : Side}
    (outbound : ProbeAt uid e q) (returning : ReplyAt uid e q)
    (emitted : (dir,p) ∈ (HS.receive (uid (topology.target e)) s q).2) :
    ReplyAt uid (topology.target e,dir) p := by
  cases p with
  | out => trivial
  | reply id phase side =>
    cases q with
    | reply incomingId incomingPhase incomingDir =>
      simp only [HS.receive] at emitted
      split at emitted
      · split at emitted
        · cases incomingDir <;> simp_all
        · simp at emitted
      · rename_i other
        simp only [List.mem_singleton,Prod.mk.injEq,Packet.reply.injEq] at emitted
        obtain ⟨port,ident,k,d⟩ := emitted
        subst dir id phase side
        exact return_forwarded returning other
    | out incomingId incomingPhase incomingDir remaining =>
      simp only [HS.receive] at emitted
      split at emitted
      · simp at emitted
      split at emitted
      · simp at emitted
      split at emitted
      · rename_i other notSmaller zero
        simp only [List.mem_singleton,Prod.mk.injEq,Packet.reply.injEq] at emitted
        obtain ⟨port,ident,k,d⟩ := emitted
        subst remaining dir id phase side
        exact return_created outbound (by omega)
      · simp at emitted

def RepliesValid (uid : Fin n → Nat) (s : Config n) : Prop :=
  (∀ i d p, p ∈ (node s i).pending d → ReplyAt uid (i,d) p) ∧
  ∀ e p, p ∈ queue s e → ReplyAt uid e p

private theorem probe_list_has_no_reply {own phase : Nat} {e : Edge n} {p : Packet}
    (mem : (e.2,p) ∈ HS.probes own phase) :
    ReplyAt uid e p := by
  cases p with
  | out => trivial
  | reply => simp [HS.probes] at mem

private theorem replies_valid_local {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (i : Fin n) (probe : Invariant uid s)
    (replies : RepliesValid uid s) (d : Side) (p : Packet)
    (mem : p ∈ (node t i).pending d) : ReplyAt uid (i,d) p := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node step other] at mem
    exact replies.1 i d p mem
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | send e q =>
      obtain ⟨i,port⟩ := e
      obtain ⟨_,rest,head,changed⟩ := send_node step
      change p ∈ (node t i).pending d at mem
      rw [changed] at mem
      change p ∈ Function.update (node s i).pending port rest d at mem
      apply replies.1 i d p
      by_cases same : d = port
      · subst d
        rw [Function.update_self] at mem
        rw [head]
        exact List.mem_cons_of_mem _ mem
      · rwa [Function.update_of_ne same] at mem
    | receive e q =>
      have inQueue : q ∈ queue s e := by simp [receive_queue step]
      change p ∈ (node t (topology.target e)).pending d at mem
      rw [receive_node step] at mem
      unfold incoming at mem
      split at mem
      · exact replies.1 _ d p mem
      · rcases append_out_spec mem with old | new
        · exact replies.1 _ d p old
        · exact emit_reply (probe.2.1 e q inQueue) (replies.2 e q inQueue) new
    | internal i u =>
      cases u
      obtain ⟨_, ⟨ackL,ackR,elected⟩, changed⟩ := advance_node step
      change p ∈ (node t i).pending d at mem
      rw [changed] at mem
      simp only [nextPhase,HS.finish,ackL,ackR,elected,Bool.not_false,Bool.and_self,ite_true] at mem
      rcases append_out_spec mem with old | new
      · exact replies.1 i d p old
      · exact probe_list_has_no_reply new
    | respond i u =>
      cases u
      change p ∈ (node t i).pending d at mem
      rw [(respond_node step).2.2.2] at mem
      exact replies.1 i d p mem
    | stop i =>
      change p ∈ (node t i).pending d at mem
      rw [stop_node step] at mem
      exact replies.1 i d p mem

private theorem replies_valid_queue {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (replies : RepliesValid uid s) (e : Edge n) (p : Packet)
    (mem : p ∈ queue t e) : ReplyAt uid e p := by
  by_cases quiet : messagesOn e a = false
  · rw [other_queue step quiet] at mem
    exact replies.2 e p mem
  · cases a <;> simp [messagesOn] at quiet
    case send edge q =>
      subst edge
      rw [send_queue step,List.mem_append,List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact replies.2 e p old
      · obtain ⟨i,d⟩ := e
        obtain ⟨_,_,head,_⟩ := send_node step
        exact replies.1 i d p (by simp [head])
    case receive edge q =>
      subst edge
      exact replies.2 e p (by
        rw [receive_queue step]
        exact List.mem_cons_of_mem _ mem)

theorem reply_invariant (distinct : Function.Injective uid) :
    (network uid).IsInvariant (RepliesValid uid) := by
  apply Automaton.isInvariant_of_step
  · intro s start
    refine ⟨?_,?_⟩
    · intro i d p mem
      rw [initial_node start] at mem
      change p ∈ appendOut (fun _ => []) (HS.probes (uid i) 0) d at mem
      rcases append_out_spec mem with empty | own
      · simp at empty
      · exact probe_list_has_no_reply own
    · intro e p mem
      rw [initial_queue start] at mem
      simp at mem
  · intro s a t reachable replySafe move
    have probe := network_invariant distinct s reachable
    exact ⟨fun i d p => replies_valid_local move i probe replySafe d p,
      replies_valid_queue move replySafe⟩

/-- The flags for the current phase record witnessed successful outward
comparisons. The current phase also retains the preceding phase's evidence. -/
def Qualified (uid : Fin n → Nat) (i : Fin n) (s : HS.Local) : Prop :=
  (s.leftAck = true → Dominates uid i .left (2^s.phase)) ∧
  (s.rightAck = true → Dominates uid i .right (2^s.phase)) ∧
  ∀ k, s.phase = k+1 →
    Dominates uid i .left (2^k) ∧ Dominates uid i .right (2^k)

private theorem owns_reply {e : Edge n} {id phase : Nat} {dir : Side}
    (distinct : Function.Injective uid) (valid : ReplyAt uid e (.reply id phase dir))
    (own : id = uid (topology.target e)) :
    Dominates uid (topology.target e) dir (2^phase) := by
  obtain ⟨_,origin,_,owner,_,_,_,proves⟩ := valid
  obtain rfl : origin = topology.target e := distinct (owner.trans own)
  exact proves

private theorem received_qualification {e : Edge n} {p : Packet} {s : Local}
    (distinct : Function.Injective uid) (valid : ReplyAt uid e p)
    (qualified : Qualified uid (topology.target e) s.search) :
    Qualified uid (topology.target e) (incoming (uid (topology.target e)) s p).search := by
  unfold incoming
  split
  · exact qualified
  · cases p with
    | out identifier phase dir remaining =>
      simp only [HS.receive]
      split
      · exact qualified
      · split
        · exact qualified
        · split <;> exact qualified
    | reply identifier phase dir =>
      simp only [HS.receive]
      split
      · rename_i own
        split
        · rename_i matching
          have dominance := owns_reply distinct valid own
          have established := matching ▸ dominance
          cases dir
          · exact ⟨fun _ => established, qualified.2.1, qualified.2.2⟩
          · exact ⟨qualified.1, fun _ => established, qualified.2.2⟩
        · exact qualified
      · exact qualified

private theorem step_qualification (distinct : Function.Injective uid)
    {s t : Config n} {a : Act n} (move : (network uid).step s a t) (i : Fin n)
    (replies : RepliesValid uid s) (qual : Qualified uid i (node s i).search) :
    Qualified uid i (node t i).search := by
  by_cases other : i ≠ affectedNode a
  · rwa [other_node move other]
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | receive e p =>
      simp only [affectedNode]
      rw [receive_node move]
      exact received_qualification distinct (replies.2 e p (by simp [receive_queue move])) qual
    | send e p =>
      obtain ⟨i,d⟩ := e
      obtain ⟨_,_,_,changed⟩ := send_node move
      simp only [affectedNode]
      rw [changed]
      exact qual
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node move).2.2.2]
      exact qual
    | stop i =>
      simp only [affectedNode]
      rw [stop_node move]
      exact qual
    | internal i u =>
      cases u
      obtain ⟨_, ⟨leftAck,rightAck,unelected⟩, changed⟩ := advance_node move
      simp only [affectedNode]
      rw [changed]
      simp only [nextPhase,HS.finish,leftAck,rightAck,unelected,Bool.not_false,Bool.and_self,ite_true]
      refine ⟨fun h => by contradiction, fun h => by contradiction, ?_⟩
      intro k equal
      change (node s i).search.phase + 1 = k+1 at equal
      have same : (node s i).search.phase = k := by omega
      rw [← same]
      exact ⟨qual.1 leftAck, qual.2.1 rightAck⟩

theorem qualification_invariant (distinct : Function.Injective uid) :
    (network uid).IsInvariant (fun s => ∀ i, Qualified uid i (node s i).search) := by
  apply Automaton.isInvariant_of_step
  · intro s start i
    rw [initial_node start]
    exact ⟨fun h => by contradiction, fun h => by contradiction, fun k h => by contradiction⟩
  · intro s a t reachable qualified move i
    exact step_qualification distinct move i (reply_invariant distinct s reachable) (qualified i)

/-- Any actual noninitial phase launch certifies domination up to the
previous radius in both directions. -/
theorem advance_has_qualification (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {j : Nat} {i : Fin n} {t : Config n}
    (advance : r.events.get? j = some (.internal i (),t)) :
    Dominates uid i .left (2^(node (r.stateAt j) i).search.phase) ∧
      Dominates uid i .right (2^(node (r.stateAt j) i).search.phase) := by
  have legal := run.2 _ _ _ advance
  have acks := (advance_node legal).2.1
  have qualified := (qualification_invariant distinct).stateAt run j i
  exact ⟨qualified.1 acks.1, qualified.2.1 acks.2.1⟩

private theorem cancel_advance {i j : Fin n} {a : Nat} (within : a ≤ n)
    (same : Ring.advance i a = Ring.advance j a) : i = j := by
  have rotated := congrArg (fun x => Ring.advance x (n-a)) same
  simpa [Ring.advance_add, show a+(n-a) = n by omega] using rotated

private theorem ordered_arc_injective {i j : Fin n} {a b radius : Nat}
    (proper : radius < n) (upper : a ≤ radius) (lower : b ≤ a)
    (first : Dominates uid i .right radius) (second : Dominates uid j .left radius)
    (overlap : Ring.advance i a = Ring.advance j b) : i = j ∧ a = b := by
  have reaches : Ring.advance i (a-b) = j := by
    apply cancel_advance (a := b) (by omega)
    rw [Ring.advance_add, show (a-b)+b = a by omega, overlap]
  by_cases equal : a = b
  · exact ⟨by simpa [equal] using reaches, equal⟩
  have positive : 0 < a-b := by omega
  have firstLess : uid j < uid i := by
    have forward := first.2 (a-b) positive (by omega)
    simpa [directedOffset, reaches] using forward
  have back : directedOffset j .left (a-b) = i := by
    change Ring.advance j (n-(a-b)) = i
    rw [← reaches, Ring.advance_add, show (a-b)+(n-(a-b)) = n by omega, Ring.advance_lap]
  have secondLess : uid i < uid j := by
    have reverse := second.2 (a-b) positive (by omega)
    simpa [back] using reverse
  omega

/-- If candidates beat every identifier within radius r on both sides, their
rightward arcs of length r+1 are disjoint. -/
theorem qualified_card_bound (members : Finset (Fin n)) {radius : Nat} (proper : radius < n)
    (qualified : ∀ i ∈ members, Dominates uid i .left radius ∧ Dominates uid i .right radius) :
    members.card * (radius+1) ≤ n := by
  let domain := members ×ˢ Finset.range (radius+1)
  let place (p : Fin n × Nat) := Ring.advance p.1 p.2
  have inj : Set.InjOn place (↑domain : Set (Fin n × Nat)) := by
    intro ⟨i,a⟩ hi ⟨j,b⟩ hj overlap
    have first := Finset.mem_product.mp hi
    have second := Finset.mem_product.mp hj
    have qa := qualified i first.1
    have qb := qualified j second.1
    have aUpper := Nat.le_of_lt_succ (Finset.mem_range.mp first.2)
    have bUpper := Nat.le_of_lt_succ (Finset.mem_range.mp second.2)
    by_cases order : b ≤ a
    · obtain ⟨nodeEq,offsetEq⟩ := ordered_arc_injective proper aUpper order qa.2 qb.1 overlap
      exact Prod.ext nodeEq offsetEq
    · obtain ⟨nodeEq,offsetEq⟩ :=
        ordered_arc_injective proper bUpper (by omega) qb.2 qa.1 overlap.symm
      exact (Prod.ext nodeEq offsetEq).symm
  have size := Finset.card_le_univ (domain.image place)
  rw [Finset.card_image_iff.mpr inj] at size
  simpa [domain] using size

/-- The processes that launch phase k+1 before the given global boundary. -/
noncomputable def successors (r : Path (Config n) (Act n))
    (k cut : Nat) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ j < cut, ∃ t, r.events.get? j = some (.internal i (), t) ∧
        (node (r.stateAt j) i).search.phase = k

private theorem successor_qualified (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {i : Fin n} {k cut : Nat} (member : i ∈ successors r k cut) :
    Dominates uid i .left (2^k) ∧ Dominates uid i .right (2^k) := by
  classical
  simp only [successors, Finset.mem_filter, Finset.mem_univ, true_and] at member
  obtain ⟨j, _, t, move, phase⟩ := member
  simpa [phase] using advance_has_qualification distinct run move

/-- The count of actual successor-phase launchers is bounded on every prefix,
using packing of their previously verified comparison ranges. -/
theorem successors_card_bound (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (k cut : Nat) :
    (successors r k cut).card * (2^k+1) ≤ n := by
  classical
  by_cases someLauncher : (successors r k cut).Nonempty
  · obtain ⟨i,member⟩ := someLauncher
    have proper := (successor_qualified distinct run member).1.1
    exact qualified_card_bound (successors r k cut) proper
      (fun i member => successor_qualified distinct run member)
  · have empty : successors r k cut = ∅ := Finset.not_nonempty_iff_eq_empty.mp someLauncher
    simp [empty]

/-- Once the preceding radius covers a full lap, there is no next phase. -/
theorem no_successor_after_full_radius (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {k : Nat} (full : n ≤ 2^k) (cut : Nat) : successors r k cut = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i member
  exact (Nat.not_lt_of_ge full) (successor_qualified distinct run member).1.1

/-- A process launches a given successor phase at most once. -/
theorem successor_launch_once {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {i : Fin n} {j k : Nat} {s t : Config n}
    (first : r.events.get? j = some (.internal i (),s))
    (second : r.events.get? k = some (.internal i (),t))
    (same : (node (r.stateAt j) i).search.phase = (node (r.stateAt k) i).search.phase) : j = k := by
  have prevents {a b : Nat} {u : Config n} (order : a < b)
      (move : r.events.get? a = some (.internal i (),u))
      (samePhase : (node (r.stateAt a) i).search.phase = (node (r.stateAt b) i).search.phase) :
      False := by
    obtain ⟨_, ⟨ackL,ackR,unelected⟩, post⟩ := advance_node (run.2 _ _ _ move)
    have next : (node (r.stateAt (a+1)) i).search.phase =
        (node (r.stateAt a) i).search.phase + 1 := by
      simp [Path.poststate move, post, nextPhase, HS.finish, ackL, ackR, unelected]
    have mono := phase_mono run i (a := a+1) (b := b) (by omega)
    omega
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact (prevents lt first same).elim
  · exact eq
  · exact (prevents gt second same.symm).elim

/-- The preceding phase of every actual advance lies below any exponent
whose power of two covers the ring. -/
theorem advance_exponent_lt (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {m j : Nat} {i : Fin n} {t : Config n} (coverage : n ≤ 2^m)
    (advance : r.events.get? j = some (.internal i (),t)) :
    (node (r.stateAt j) i).search.phase < m := by
  have short := (advance_has_qualification distinct run advance).1.1
  by_contra! order
  have power := Nat.pow_le_pow_right (by decide : 2 > 0) order
  omega

open scoped BigOperators

/-- Charge each launch an allowance for its two outward routes and two
return routes. The initial launches all have radius one. -/
noncomputable def launchBudget (r : Path (Config n) (Act n)) (m cut : Nat) : Nat :=
  4*n + ∑ k ∈ Finset.range m, (successors r k cut).card * (8*2^k)

/-- This counts launch allowances. Charging the actual send events to the
allowances requires packet conservation along each path. -/
theorem launchBudget_le (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (m cut : Nat) :
    launchBudget r m cut ≤ 4*n + 8*n*m := by
  unfold launchBudget
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ k ∈ Finset.range m, 8*n := by
      apply Finset.sum_le_sum
      intro k _
      have pack := successors_card_bound distinct run k cut
      have bounded := Nat.le_trans
        (Nat.mul_le_mul_left (successors r k cut).card (Nat.le_succ (2^k))) pack
      calc
        _ = 8 * ((successors r k cut).card * 2^k) := by ac_rfl
        _ ≤ 8*n := Nat.mul_le_mul_left 8 bounded
    _ = 8*n*m := by simp [Nat.mul_comm]

private theorem advance_injective_in_lap (i : Fin n) {d e : Nat}
    (properD : d < n) (properE : e < n) (same : Ring.advance i d = Ring.advance i e) : d = e := by
  have noLt {a b : Nat} (ordered : a < b) (proper : b < n)
      (equal : Ring.advance i a = Ring.advance i b) : False := by
    apply Ring.before_lap_ne (Ring.advance i a) (k := b-a) (by omega) (by omega)
    rw [Ring.advance_add, show a+(b-a) = b by omega, ← equal]
  rcases Nat.lt_trichotomy d e with lt | eq | gt
  · exact (noLt lt properE same).elim
  · exact eq
  · exact (noLt gt properD same.symm).elim

private theorem directed_injective_in_lap (i : Fin n) (dir : Side) {d e : Nat}
    (properD : d < n) (properE : e < n)
    (same : directedOffset i dir d = directedOffset i dir e) : d = e := by
  cases dir
  case right => exact advance_injective_in_lap i properD properE same
  case left =>
    by_cases zeroD : d = 0
    · subst d
      rw [HS.directedOffset_zero] at same
      by_contra! notZero
      exact directedOffset_ne i .left e (by omega) properE same.symm
    by_cases zeroE : e = 0
    · subst e
      rw [HS.directedOffset_zero] at same
      exact (directedOffset_ne i .left d (by omega) properD same).elim
    have equal : n-d = n-e :=
      advance_injective_in_lap i (by omega) (by omega) same
    omega

/-- Distance of a returning packet from its origin, measured along its
outbound direction. The reply invariant supplies the witness. -/
noncomputable def replyDistance (uid : Fin n → Nat) (id : Nat) (atNode : Fin n) (dir : Side) : Nat := by
  classical
  exact if h : ∃ d, d < n ∧ ∃ origin, uid origin = id ∧ directedOffset origin dir d = atNode
    then Nat.find h else 0

theorem replyDistance_eq (distinct : Function.Injective uid) {id d : Nat} {origin atNode : Fin n}
    {dir : Side} (proper : d < n) (owner : uid origin = id)
    (position : directedOffset origin dir d = atNode) :
    replyDistance uid id atNode dir = d := by
  classical
  have existsDistance : ∃ t, t < n ∧ ∃ i, uid i = id ∧ directedOffset i dir t = atNode :=
    ⟨d,proper,origin,owner,position⟩
  unfold replyDistance
  rw [dite_eq_left existsDistance]
  obtain ⟨bound,i,idEq,arrival⟩ := Nat.find_spec existsDistance
  have originEq : i = origin := distinct (idEq.trans owner.symm)
  rw [originEq] at arrival
  exact directed_injective_in_lap origin dir bound proper (arrival.trans position.symm)

noncomputable def pendingFuel (uid : Fin n → Nat) (edge : Edge n) : Packet → Nat
  | .out _ k _ remaining => 2^k+remaining+1
  | .reply id _ d => replyDistance uid id edge.1 d

noncomputable def channelFuel (uid : Fin n → Nat) (edge : Edge n) (p : Packet) : Nat :=
  pendingFuel uid edge p-1

/-- A valid packet in a pending queue always has a unit available to charge
for the move onto a link. -/
theorem sending_spends_one (distinct : Function.Injective uid) {e : Edge n} {p : Packet}
    (valid : ReplyAt uid e p) : channelFuel uid e p + 1 = pendingFuel uid e p := by
  cases p with
  | out => simp [channelFuel, pendingFuel]
  | reply id k dir =>
    obtain ⟨_,origin,d,owner,pos,cap,atSource,dominated⟩ := valid
    have proper : d < n := lt_of_le_of_lt cap dominated.1
    have distance := replyDistance_eq distinct proper owner atSource.symm
    simp only [channelFuel,pendingFuel,distance]
    omega

end DistributedAlgorithms.AsyncHS

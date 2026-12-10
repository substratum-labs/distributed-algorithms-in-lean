import DistributedAlgorithms.IOA.AsyncHSModel
import DistributedAlgorithms.HSLiveness
import DistributedAlgorithms.IOA.Invariants
import DistributedAlgorithms.IOA.TaskDeadlines

/-! Safety of asynchronous Hirschberg–Sinclair at individual network events. -/
namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Side Packet directedOffset directedOffset_zero directedOffset_forward directedOffset_ne)

variable {n : Nat} [NeZero n]
variable {uid : Fin n → Nat}

/-- An outbound probe on a port carries its origin and the verified portion
of its clockwise or counterclockwise route. -/
def ProbeAt (uid : Fin n → Nat) (e : Edge n) : Packet → Prop
  | .out id phase dir remaining =>
      e.2 = dir ∧
        ∃ origin : Fin n, ∃ d : Nat,
          uid origin = id ∧ d < n ∧ e.1 = directedOffset origin dir d ∧
          d + remaining + 1 = 2^phase ∧
          ∀ j, 0 < j → j ≤ d → uid (directedOffset origin dir j) < id
  | .reply .. => True

def Invariant (uid : Fin n → Nat) (s : Config n) : Prop :=
  (∀ i d p, p ∈ (node s i).pending d → ProbeAt uid (i, d) p) ∧
  (∀ e p, p ∈ queue s e → ProbeAt uid e p) ∧
  ∀ i, (node s i).search.elected = true → ∀ j, uid j ≤ uid i

private theorem launched_probes (i : Fin n) (d : Side) (k : Nat) (p : Packet)
    (mem : (d, p) ∈ HS.probes (uid i) k) : ProbeAt uid (i, d) p := by
  have pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have pow : 0 < 2^k := Nat.two_pow_pos k
  cases d <;> simp [HS.probes] at mem <;> subst p <;>
    exact ⟨rfl, i, 0, rfl, pos, (directedOffset_zero ..).symm, by omega,
      fun j hj le => by omega⟩

private theorem append_out_spec {before : Side → List Packet} {out : HS.Outbox}
    {p : Packet} {d : Side} (mem : p ∈ appendOut before out d) :
    p ∈ before d ∨ (d, p) ∈ out := by
  simp only [appendOut, List.mem_append, List.mem_filterMap] at mem
  rcases mem with old | ⟨⟨port,q⟩, member, found⟩
  · exact Or.inl old
  · split at found <;> simp_all

private theorem full_lap {e : Edge n} {id phase remaining : Nat} {dir : Side}
    (distinct : Function.Injective uid)
    (route : ProbeAt uid e (.out id phase dir remaining)) (own : uid (topology.target e) = id) :
    ∀ j, uid j ≤ uid (topology.target e) := by
  obtain ⟨side, origin, d, identifier, proper, position, _, smaller⟩ := route
  have same : topology.target e = origin := distinct (own.trans identifier.symm)
  have target : topology.target e = directedOffset origin dir (d+1) := by
    change HS.route e.1 e.2 = _
    rw [side, position, directedOffset_forward _ _ _ proper]
  have lap : d+1 = n := by
    by_contra h
    have ne := directedOffset_ne origin dir (d+1) (by omega) (by omega)
    exact ne (target.symm.trans same)
  intro j
  rw [same]
  by_cases hj : j = origin
  · simp [hj]
  have coverage : ∃ off, 0 < off ∧ off < n ∧ directedOffset origin dir off = j := by
    obtain ⟨off, positive, proper, hit⟩ := Ring.reaches_before_lap origin j hj
    cases dir
    · exact ⟨n-off, by omega, by omega, by
        simpa [directedOffset, show n-(n-off) = off by omega] using hit⟩
    · exact ⟨off, positive, proper, hit⟩
  obtain ⟨off, pos, limit, atNode⟩ := coverage
  rw [← atNode, identifier]
  exact Nat.le_of_lt (smaller off pos (by omega))

private theorem emit_preserves {e : Edge n} {s : HS.Local} {q p : Packet} {dir : Side}
    (invariant : ProbeAt uid e q)
    (emitted : (dir, p) ∈ (HS.receive (uid (topology.target e)) s q).2) :
    ProbeAt uid (topology.target e, dir) p := by
  cases p with
  | reply => trivial
  | out id phase side remaining =>
    cases q with
    | reply qid k qside =>
      simp only [HS.receive] at emitted
      repeat' split at emitted
      all_goals simp_all
    | out qid k qside rem =>
      simp only [HS.receive] at emitted
      split at emitted
      · simp at emitted
      split at emitted
      · simp at emitted
      split at emitted
      · simp at emitted
      rename_i notOwn notSmaller notLast
      simp only [List.mem_singleton, Prod.mk.injEq, Packet.out.injEq] at emitted
      obtain ⟨port, identifier, ph, sd, budget⟩ := emitted
      subst dir id phase side remaining
      obtain ⟨edgeDir, origin, d, owner, proper, position, sum, smaller⟩ := invariant
      have target : topology.target e = directedOffset origin qside (d+1) := by
        change HS.route e.1 e.2 = _
        rw [edgeDir, position, directedOffset_forward _ _ _ proper]
      have limit : d+1 < n := by
        by_contra bad
        have lap : d+1 = n := by omega
        have back : directedOffset origin qside n = origin := by
          cases qside <;> simp [directedOffset]
        exact notOwn (by rw [target, lap, back, owner])
      refine ⟨rfl, origin, d+1, owner, limit, target, by omega, ?_⟩
      intro j pos le
      by_cases last : j = d+1
      · rw [last, ← target]
        omega
      · exact smaller j pos (by omega)

private theorem receive_election {e : Edge n} {s : HS.Local} {p : Packet}
    (distinct : Function.Injective uid) (valid : ProbeAt uid e p)
    (becomes : (HS.receive (uid (topology.target e)) s p).1.elected = true)
    (prior : s.elected = true → ∀ j, uid j ≤ uid (topology.target e)) :
    ∀ j, uid j ≤ uid (topology.target e) := by
  cases p with
  | out id k d rem =>
    simp only [HS.receive] at becomes
    split at becomes
    · rename_i own
      exact full_lap distinct valid own.symm
    · split at becomes
      · exact prior becomes
      · split at becomes <;> exact prior becomes
  | reply id k d =>
    simp only [HS.receive] at becomes
    split at becomes
    · split at becomes
      · cases d <;> exact prior becomes
      · exact prior becomes
    · exact prior becomes

private theorem initial_invariant {s : Config n} (init : (network uid).initial s) :
    Invariant uid s := by
  refine ⟨?_, ?_, ?_⟩
  · intro i d p mem
    rw [initial_node init] at mem
    change p ∈ appendOut (fun _ => []) (HS.probes (uid i) 0) d at mem
    rcases append_out_spec mem with none | launched
    · simp at none
    · exact launched_probes i d 0 p launched
  · intro e p mem
    rw [initial_queue init] at mem
    simp at mem
  · intro i elected
    rw [initial_node init] at elected
    contradiction

private theorem local_invariant_step (distinct : Function.Injective uid)
    {s t : Config n} {a : Act n} (step : (network uid).step s a t)
    (inv : Invariant uid s) (i : Fin n) :
    (∀ d p, p ∈ (node t i).pending d → ProbeAt uid (i,d) p) ∧
    ((node t i).search.elected = true → ∀ j, uid j ≤ uid i) := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node step other]
    exact ⟨inv.1 i, inv.2.2 i⟩
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | send e p =>
      obtain ⟨i, port⟩ := e
      obtain ⟨_, rest, head, changed⟩ := send_node step
      simp only [affectedNode]
      rw [changed]
      refine ⟨?_, inv.2.2 i⟩
      intro d q mem
      change q ∈ Function.update (node s i).pending port rest d at mem
      apply inv.1 i d q
      by_cases eq : d = port
      · subst d
        rw [Function.update_self] at mem
        rw [head]
        exact List.mem_cons_of_mem _ mem
      · rwa [Function.update_of_ne eq] at mem
    | receive e p =>
      have valid := inv.2.1 e p (by simp [receive_queue step])
      simp only [affectedNode]
      rw [receive_node step]
      unfold incoming
      split
      · exact ⟨inv.1 _, inv.2.2 _⟩
      · refine ⟨?_, fun elected => receive_election distinct valid elected (inv.2.2 _)⟩
        intro d q mem
        rcases append_out_spec mem with old | added
        · exact inv.1 _ _ _ old
        · exact emit_preserves valid added
    | internal i u =>
      cases u
      obtain ⟨_, ⟨leftAck, rightAck, unelected⟩, changed⟩ := advance_node step
      simp only [affectedNode]
      rw [changed]
      simp only [nextPhase, HS.finish, leftAck, rightAck, unelected, Bool.not_false,
        Bool.and_self, ite_true]
      refine ⟨?_, fun h => by contradiction⟩
      intro d p mem
      rcases append_out_spec mem with old | added
      · exact inv.1 i d p old
      · exact launched_probes i d _ p added
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node step).2.2.2]
      exact ⟨inv.1 i, inv.2.2 i⟩
    | stop i =>
      simp only [affectedNode]
      rw [stop_node step]
      exact ⟨inv.1 i, inv.2.2 i⟩

private theorem queue_invariant_step {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (inv : Invariant uid s) (e : Edge n) (p : Packet)
    (mem : p ∈ queue t e) : ProbeAt uid e p := by
  by_cases quiet : messagesOn e a = false
  · rw [other_queue step quiet] at mem
    exact inv.2.1 e p mem
  · cases a <;> simp [messagesOn] at quiet
    case send edge q =>
      subst edge
      rw [send_queue step, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact inv.2.1 e p old
      · obtain ⟨i, d⟩ := e
        obtain ⟨_, _, head, _⟩ := send_node step
        exact inv.1 i d p (by simp [head])
    case receive edge q =>
      subst edge
      exact inv.2.1 e p (by
        rw [receive_queue step]
        exact List.mem_cons_of_mem _ mem)

theorem network_invariant (distinct : Function.Injective uid) :
    (network uid).IsInvariant (Invariant uid) :=
  Automaton.isInvariant_of_step (fun _ => initial_invariant) (fun _ inv actual => by
    have localSafe := local_invariant_step distinct actual inv
    exact ⟨fun i => (localSafe i).1, queue_invariant_step actual inv,
      fun i => (localSafe i).2⟩)

/-- An actual announcement comes from a process with a maximum identifier.
Safety holds on any initialized execution, even when a process stops. -/
theorem announces_maximum (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {k : Nat} {i : Fin n} {t : Config n} (hit : r.events.get? k = some (.respond i (), t)) :
    ∀ j, uid j ≤ uid i :=
  ((network_invariant distinct).stateAt run k).2.2 i (respond_node (run.2 k _ _ hit)).2.1

private theorem report_persists {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (i : Fin n) (prior : (node s i).reported = true) :
    (node t i).reported = true := by
  by_cases other : i ≠ affectedNode a
  · rwa [other_node step other]
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | send e p =>
      obtain ⟨i, d⟩ := e
      simp only [affectedNode]
      obtain ⟨_, _, _, changed⟩ := send_node step
      rw [changed]
      exact prior
    | receive e p =>
      simp only [affectedNode]
      rw [receive_node step]
      unfold incoming
      split <;> exact prior
    | internal i u =>
      cases u
      simp only [affectedNode]
      rw [(advance_node step).2.2]
      exact prior
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node step).2.2.2]
    | stop i =>
      simp only [affectedNode]
      rw [stop_node step]
      exact prior

/-- Reporting is a one-shot output on the actual interleaved execution. -/
theorem announce_once {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {j k : Nat} {i : Fin n} {s t : Config n}
    (first : r.events.get? j = some (.respond i (), s))
    (second : r.events.get? k = some (.respond i (), t)) : j = k := by
  have noLater {a b : Nat} {u v : Config n} (ordered : a < b)
      (first : r.events.get? a = some (.respond i (), u))
      (second : r.events.get? b = some (.respond i (), v)) : False := by
    have latched : (node (r.stateAt (a+1)) i).reported = true := by
      rw [Path.poststate first, (respond_node (run.2 _ _ _ first)).2.2.2]
    have held := Path.preserves_from run.2 (fun move => report_persists move i) ordered latched
    have noReport := (respond_node (run.2 _ _ _ second)).2.2.1
    rw [held] at noReport
    contradiction
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact (noLater lt first second).elim
  · exact eq
  · exact (noLater gt second first).elim

/-- With distinct identifiers, the entire execution has at most one output
that announces a leader. -/
theorem unique_announcement (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {j k : Nat} {a b : Fin n} {s t : Config n}
    (first : r.events.get? j = some (.respond a (), s))
    (second : r.events.get? k = some (.respond b (), t)) : a = b ∧ j = k := by
  have same : a = b :=
    distinct (Nat.le_antisymm (announces_maximum distinct run second a)
      (announces_maximum distinct run first b))
  subst b
  exact ⟨rfl, announce_once run first second⟩

end DistributedAlgorithms.AsyncHS

import DistributedAlgorithms.BFSAllRoots
import DistributedAlgorithms.BFSPiggyback
import DistributedAlgorithms.FloodMax

/-!
# Synchronous leader election by tagged BFS

Each process starts its own BFS carrying its local UID. Processes share the
finite tag roster `Fin n` and communicate over reliable directed links. Each
process decides when every tag has reached it. The protocol uses neither a
diameter parameter nor global UID information.
-/

namespace DistributedAlgorithms.BFSElection

open DistributedAlgorithms.Synchronous

/-- Pointwise node state storing one `BFSPiggyback.State` per root tag in the
known finite roster `Fin n` together with the node's own local `Nat` UID. -/
structure State (n : Nat) where
  comp : Fin n → BFSPiggyback.State n Nat
  ownUid : Nat

/-- A physical outgoing message bundling optional piggybacked UIDs for every
root tag in `Fin n` into one synchronous slot. -/
abbrev Bundle (n : Nat) := Fin n → Option Nat

/-- Per-root outgoing piggyback message produced by a single component state. -/
def compSend {n : Nat} (s : BFSPiggyback.State n Nat) : Option Nat :=
  if s.bfs.active then s.payload else none

/-- Check whether at least one root component has a piggybacked UID to send. -/
def hasOutgoing {n : Nat} (s : State n) : Bool :=
  (List.finRange n).any (fun r => (compSend (s.comp r)).isSome)

/-- Pack all per-root piggyback messages into one occupied bundle slot iff at
least one component transmits. -/
def sendBundle {n : Nat} (s : State n) : Option (Bundle n) :=
  if hasOutgoing s then
    some (fun r => compSend (s.comp r))
  else
    none

/-- Unpack the componentwise incoming inbox for root tag `r` from a bundled
local inbox. -/
def unpack {n : Nat} (inbox : Fin n → Option (Bundle n)) (r : Fin n) :
    Fin n → Option Nat :=
  fun u =>
    match inbox u with
    | none => none
    | some b => b r

/-- Simultaneous tagged-BFS election protocol. Each node initializes every root
component via `BFSPiggyback.protocol` from its own local UID input, transmits a
single physical bundle on each outgoing directed edge iff any component sends,
and updates each component solely from its unpacked local inbox. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n Nat (State n) (Bundle n) where
  edge := edge
  init := fun v input =>
    { comp := fun r => (BFSPiggyback.protocol edge r).init v input
      ownUid := input }
  send := fun _ s _ => sendBundle s
  update := fun v s inbox =>
    { comp := fun r => (BFSPiggyback.protocol edge r).update v (s.comp r) (unpack inbox r)
      ownUid := s.ownUid }

/-- Check whether every root tag in `Fin n` has delivered a payload locally. -/
def allPayloadsPresent {n : Nat} (s : State n) : Bool :=
  (List.finRange n).all (fun r => (s.comp r).payload.isSome)

/-- View the locally stored per-root payloads as an optional-UID table indexed
by root tag. -/
def payloadTable {n : Nat} (s : State n) : Fin n → Option Nat :=
  fun r => (s.comp r).payload

/-- Local decision readout from a node's state: `none` until all `Fin n` root
payloads are present, otherwise `some true` iff `ownUid` is the maximum of the
received UIDs, else `some false`. A node that already holds all tags at startup
decides immediately at round `0`. -/
def decisionOf {n : Nat} (s : State n) : Option Bool :=
  if allPayloadsPresent s then
    some (s.ownUid == FloodMax.inboxMax (payloadTable s))
  else
    none

/-- Observable election decision at vertex `v` at round boundary `t`. -/
def decisionAt {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v : Fin n) : Option Bool :=
  decisionOf (run (protocol edge) uid t v)

/-- Locally stored payload for root tag `r` at vertex `v` at round `t`. -/
def payloadAt {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v r : Fin n) : Option Nat :=
  ((run (protocol edge) uid t v).comp r).payload

/-- A node's stored own UID remains equal to its local input at every round. -/
theorem ownUid_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v : Fin n) :
    (run (protocol edge) uid t v).ownUid = uid v := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- Unpacking the bundled delivery for root tag `r` equals the single-root
`BFSPiggyback` delivery on the projected component configuration. -/
theorem unpack_delivery_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (r u v : Fin n) :
    unpack (fun w => delivery (protocol edge) s w v) r u =
      delivery (BFSPiggyback.protocol edge r) (fun w => (s w).comp r) u v := by
  cases he : edge u v with
  | false =>
    simp [unpack, delivery, protocol, BFSPiggyback.protocol, he]
  | true =>
    cases hOut : hasOutgoing (s u) with
    | true =>
      simp [unpack, delivery, protocol, sendBundle, compSend, BFSPiggyback.protocol, he, hOut]
    | false =>
      have hNone :
          (if ((s u).comp r).bfs.active then ((s u).comp r).payload else none) = none := by
        cases hcs : compSend ((s u).comp r) with
        | none => exact hcs
        | some x =>
          have hAny : hasOutgoing (s u) = true := by
            simp only [hasOutgoing, List.any_eq_true]
            exact ⟨r, List.mem_finRange r, by simp [hcs]⟩
          rw [hOut] at hAny
          cases hAny
      simp [unpack, delivery, protocol, sendBundle, BFSPiggyback.protocol, he, hOut, hNone]

/-- Pointwise component projection: at every round `t`, vertex `v`, and root
tag `r`, the `r`-component of `BFSElection.protocol` equals the standalone
`BFSPiggyback.protocol edge r` run on `uid`. -/
theorem run_comp_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v r : Fin n) :
    (run (protocol edge) uid t v).comp r =
      run (BFSPiggyback.protocol edge r) uid t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hinbox :
        unpack (fun u => delivery (protocol edge) (run (protocol edge) uid t) u v) r =
          fun u => delivery (BFSPiggyback.protocol edge r)
            (run (BFSPiggyback.protocol edge r) uid t) u v := by
      funext u
      rw [unpack_delivery_eq]
      have hstate :
          (fun w => (run (protocol edge) uid t w).comp r) =
            run (BFSPiggyback.protocol edge r) uid t := by
        funext w
        exact ih w
      rw [hstate]
    change (BFSPiggyback.protocol edge r).update v
        ((run (protocol edge) uid t v).comp r)
        (unpack (fun u => delivery (protocol edge) (run (protocol edge) uid t) u v) r) =
      (BFSPiggyback.protocol edge r).update v
        (run (BFSPiggyback.protocol edge r) uid t v)
        (fun u => delivery (BFSPiggyback.protocol edge r)
          (run (BFSPiggyback.protocol edge r) uid t) u v)
    rw [ih v, hinbox]

/-- At round `t`, `payloadAt` holds `some (uid r)` iff plain BFS from `r` has
marked `v`, and `none` otherwise. -/
theorem payloadAt_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v r : Fin n) :
    payloadAt edge uid t v r =
      if (run (BFS.protocol edge r) (fun _ => ()) t v).marked
      then some (uid r)
      else none := by
  simp only [payloadAt, run_comp_eq]
  exact (BFSPiggyback.run_projection edge r uid t v).2

/-- At round `t`, vertex `v` holds `some (uid r)` for root `r` iff there is a
directed walk from `r` to `v` of length at most `t`. -/
theorem payloadAt_eq_some_iff_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v r : Fin n) :
    payloadAt edge uid t v r = some (uid r) ↔
      Walk edge (fun u => u == r) t v := by
  simp only [payloadAt, run_comp_eq]
  exact BFSPiggyback.payload_iff_walk edge r uid t v

/-- The payload slot for root `r` at vertex `v` is occupied at round `t` iff
there is a directed walk from `r` to `v` of length at most `t`. -/
theorem payloadAt_isSome_iff_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v r : Fin n) :
    (payloadAt edge uid t v r).isSome = true ↔
      Walk edge (fun u => u == r) t v := by
  rw [← payloadAt_eq_some_iff_walk edge uid t v r, payloadAt_eq]
  cases (run (BFS.protocol edge r) (fun _ => ()) t v).marked <;> simp

/-- A vertex has produced a decision at round boundary `t` iff every root in
`Fin n` has a directed walk of length at most `t` to that vertex. -/
theorem decisionAt_isSome_iff_all_walks {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v : Fin n) :
    (decisionAt edge uid t v).isSome = true ↔
      ∀ r : Fin n, Walk edge (fun u => u == r) t v := by
  have hpres :
      (decisionAt edge uid t v).isSome =
        allPayloadsPresent (run (protocol edge) uid t v) := by
    unfold decisionAt decisionOf
    cases allPayloadsPresent (run (protocol edge) uid t v) <;> simp
  rw [hpres, allPayloadsPresent, List.all_eq_true]
  constructor
  · intro h r
    exact (payloadAt_isSome_iff_walk edge uid t v r).mp (h r (List.mem_finRange r))
  · intro h r _
    exact (payloadAt_isSome_iff_walk edge uid t v r).mpr (h r)

/-- Directed walks are monotone in the round bound by waiting at the target. -/
private theorem walk_by_later {n : Nat} {edge : Fin n → Fin n → Bool} {seed : Fin n → Bool}
    {i j : Nat} {v : Fin n} (h : Walk edge seed i v) (hle : i ≤ j) :
    Walk edge seed j v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .wait ih

/-- When every root has reached `v` by round `t`, its local payload table holds
precisely `fun r => some (uid r)`. -/
private theorem payloadTable_eq_some {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v : Fin n)
    (hwalk : ∀ r : Fin n, Walk edge (fun u => u == r) t v) :
    payloadTable (run (protocol edge) uid t v) = fun r => some (uid r) := by
  funext r
  exact (payloadAt_eq_some_iff_walk edge uid t v r).mpr (hwalk r)

/-- A node's UID equals `FloodMax.inboxMax` of the complete UID table iff it is
at least every node's UID. -/
private theorem inboxMax_some_iff {n : Nat} (uid : Fin n → Nat) (v : Fin n) :
    uid v = FloodMax.inboxMax (fun r => some (uid r)) ↔
      ∀ r : Fin n, uid r ≤ uid v := by
  constructor
  · intro heq r
    rw [heq]
    exact FloodMax.le_inboxMax_of_eq_some (fun u => some (uid u)) (u := r) rfl
  · intro hmax
    apply Nat.le_antisymm
    · exact FloodMax.le_inboxMax_of_eq_some (fun u => some (uid u)) (u := v) rfl
    · exact FloodMax.inboxMax_le (fun u => some (uid u)) (uid v) (fun r => hmax r)

/-- Explicit readout formula once every root tag has reached `v` by round `t`. -/
theorem decisionAt_of_all_walks {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v : Fin n)
    (hwalk : ∀ r : Fin n, Walk edge (fun u => u == r) t v) :
    decisionAt edge uid t v =
      some (uid v == FloodMax.inboxMax (fun r => some (uid r))) := by
  have hall : allPayloadsPresent (run (protocol edge) uid t v) = true := by
    rw [allPayloadsPresent, List.all_eq_true]
    intro r _
    exact (payloadAt_isSome_iff_walk edge uid t v r).mpr (hwalk r)
  unfold decisionAt decisionOf
  simp [hall, ownUid_eq, payloadTable_eq_some edge uid t v hwalk]

/-- Once all roots have reached `v` by round `t`, `v` outputs `some true` iff
its UID is maximal among all vertices. -/
theorem decisionAt_eq_some_true_of_all_walks {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v : Fin n)
    (hwalk : ∀ r : Fin n, Walk edge (fun u => u == r) t v) :
    decisionAt edge uid t v = some true ↔ ∀ r : Fin n, uid r ≤ uid v := by
  rw [decisionAt_of_all_walks edge uid t v hwalk]
  simp [inboxMax_some_iff]

/-- Once all roots have reached `v` by round `t`, `v` outputs `some false` iff
some vertex has a strictly larger UID. -/
theorem decisionAt_eq_some_false_of_all_walks {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v : Fin n)
    (hwalk : ∀ r : Fin n, Walk edge (fun u => u == r) t v) :
    decisionAt edge uid t v = some false ↔ ∃ r : Fin n, uid v < uid r := by
  rw [decisionAt_of_all_walks edge uid t v hwalk]
  constructor
  · intro h
    have hbeq : (uid v == FloodMax.inboxMax (fun r => some (uid r))) = false :=
      Option.some.inj h
    have hneq : uid v ≠ FloodMax.inboxMax (fun r => some (uid r)) := by
      intro heq
      rw [heq] at hbeq
      simp at hbeq
    have hlt : uid v < FloodMax.inboxMax (fun r => some (uid r)) :=
      Nat.lt_of_le_of_ne
        (FloodMax.le_inboxMax_of_eq_some (fun r => some (uid r)) (u := v) rfl)
        hneq
    obtain ⟨w, hw⟩ := FloodMax.exists_max_fin ⟨v⟩ uid
    have hmax_le : FloodMax.inboxMax (fun r => some (uid r)) ≤ uid w :=
      FloodMax.inboxMax_le (fun r => some (uid r)) (uid w) (fun r => hw r)
    exact ⟨w, Nat.lt_of_lt_of_le hlt hmax_le⟩
  · rintro ⟨r, hr⟩
    have hneq : uid v ≠ FloodMax.inboxMax (fun u => some (uid u)) := by
      intro heq
      have hle : uid r ≤ uid v := (inboxMax_some_iff uid v).mp heq r
      exact Nat.not_lt.mpr hle hr
    cases hbeq : (uid v == FloodMax.inboxMax (fun u => some (uid u))) with
    | false => rfl
    | true =>
      simp at hbeq
      exact False.elim (hneq hbeq)

/-- Decision persistence independent of connectivity or UID injectivity: once a
vertex outputs `some b` at round `t`, it keeps `some b` at every `t' ≥ t`. -/
theorem decision_persistent {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t t' : Nat) (v : Fin n) (b : Bool)
    (hle : t ≤ t')
    (hdec : decisionAt edge uid t v = some b) :
    decisionAt edge uid t' v = some b := by
  have hSome : (decisionAt edge uid t v).isSome = true := by
    simp [hdec]
  have hwalk : ∀ r : Fin n, Walk edge (fun u => u == r) t v :=
    (decisionAt_isSome_iff_all_walks edge uid t v).mp hSome
  have hwalk' : ∀ r : Fin n, Walk edge (fun u => u == r) t' v :=
    fun r => walk_by_later (hwalk r) hle
  rw [decisionAt_of_all_walks edge uid t' v hwalk']
  rw [decisionAt_of_all_walks edge uid t v hwalk] at hdec
  exact hdec

/-- Exact leader election under injective UIDs and all-pairs directed walks of
length at most `D`: there is a unique maximal-UID leader `leader` such that at
every round boundary `t ≥ D`, `leader` announces `some true` and every other
vertex announces `some false`. -/
theorem election_correct {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (D : Nat)
    (hne : Nonempty (Fin n))
    (hdiam : ∀ u v : Fin n, Walk edge (fun w => w == u) D v)
    (hinj : ∀ u v : Fin n, uid u = uid v → u = v) :
    ∃ leader : Fin n,
      (∀ u : Fin n, uid u ≤ uid leader) ∧
      ∀ t : Nat, D ≤ t →
        decisionAt edge uid t leader = some true ∧
        ∀ v : Fin n, v ≠ leader → decisionAt edge uid t v = some false := by
  obtain ⟨leader, hmax⟩ := FloodMax.exists_max_fin hne uid
  refine ⟨leader, hmax, fun t ht => ?_⟩
  have hwalk : ∀ u v : Fin n, Walk edge (fun w => w == u) t v :=
    fun u v => walk_by_later (hdiam u v) ht
  constructor
  · exact (decisionAt_eq_some_true_of_all_walks edge uid t leader (fun r => hwalk r leader)).mpr hmax
  · intro v hne_v
    refine (decisionAt_eq_some_false_of_all_walks edge uid t v (fun r => hwalk r v)).mpr ?_
    refine ⟨leader, ?_⟩
    exact Nat.lt_of_le_of_ne (hmax v) (fun heq => hne_v (hinj v leader heq))

/-- A directed edge `(u, v)` carries a bundled message in configuration `s` iff
at least one `BFSPiggyback` component transmits on `(u, v)`. -/
theorem delivery_isSome_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (u v : Fin n) :
    (delivery (protocol edge) s u v).isSome = true ↔
      ∃ r : Fin n,
        (delivery (BFSPiggyback.protocol edge r) (fun w => (s w).comp r) u v).isSome = true := by
  cases he : edge u v with
  | false =>
    simp [delivery, protocol, BFSPiggyback.protocol, he]
  | true =>
    have hL : (delivery (protocol edge) s u v).isSome = hasOutgoing (s u) := by
      cases hOut : hasOutgoing (s u) <;>
        simp [delivery, protocol, sendBundle, he, hOut]
    rw [hL]
    simp only [hasOutgoing, List.any_eq_true, List.mem_finRange, true_and]
    apply exists_congr
    intro r
    simp [delivery, BFSPiggyback.protocol, compSend, he]

/-- At every round `t` and directed edge `(u, v)`, `BFSElection.protocol`
occupies the slot iff `BFSAllRoots.protocol` occupies the same slot. -/
theorem run_delivery_isSome_eq_allRoots {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (u v : Fin n) :
    (delivery (protocol edge) (run (protocol edge) uid t) u v).isSome =
      (delivery (BFSAllRoots.protocol edge)
        (run (BFSAllRoots.protocol edge) (fun _ => ()) t) u v).isSome := by
  have hiff :
      (delivery (protocol edge) (run (protocol edge) uid t) u v).isSome = true ↔
        (delivery (BFSAllRoots.protocol edge)
          (run (BFSAllRoots.protocol edge) (fun _ => ()) t) u v).isSome = true := by
    rw [delivery_isSome_iff, BFSAllRoots.run_delivery_isSome_iff]
    apply exists_congr
    intro r
    have hstate :
        (fun w => (run (protocol edge) uid t w).comp r) =
          run (BFSPiggyback.protocol edge r) uid t := by
      funext w
      exact run_comp_eq edge uid t w r
    rw [hstate, BFSPiggyback.delivery_eq]
    cases delivery (BFS.protocol edge r) (run (BFS.protocol edge r) (fun _ => ()) t) u v <;> simp
  cases h1 : (delivery (protocol edge) (run (protocol edge) uid t) u v).isSome <;>
    cases h2 : (delivery (BFSAllRoots.protocol edge)
      (run (BFSAllRoots.protocol edge) (fun _ => ()) t) u v).isSome <;>
    simp_all

/-- Slot counts coincide whenever the occupancy predicates agree on the list. -/
private theorem occupied_congr {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) :
    occupied xs f = occupied xs g := by
  have hf : xs.filter f = xs.filter g := by
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      have ha : f a = g a := h a (List.mem_cons.mpr (Or.inl rfl))
      have htl : tl.filter f = tl.filter g :=
        ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
      simp [List.filter_cons, ha, htl]
  simp [occupied, hf]

/-- In every round `t`, `BFSElection.protocol` transmits the exact same number
of occupied physical slots as `BFSAllRoots.protocol`. -/
theorem roundMessages_eq_allRoots {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) :
    roundMessages (protocol edge) (run (protocol edge) uid t) =
      roundMessages (BFSAllRoots.protocol edge)
        (run (BFSAllRoots.protocol edge) (fun _ => ()) t) := by
  unfold roundMessages
  apply occupied_congr
  intro uv _
  exact run_delivery_isSome_eq_allRoots edge uid t uv.1 uv.2

/-- Exact cumulative physical-message parity with `BFSAllRoots.protocol` over
every prefix of `t` rounds. -/
theorem messages_eq_allRoots {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) :
    messages (protocol edge) uid t =
      messages (BFSAllRoots.protocol edge) (fun _ => ()) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [messages]
    rw [ih, roundMessages_eq_allRoots]

/-- Under a per-root reachability cover `D`, no directed edge carries a bundle
at any round `t ≥ D + 1`. -/
theorem delivery_none_after_cover {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (D t : Nat)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D)
    (late : D + 1 ≤ t) (u v : Fin n) :
    delivery (protocol edge) (run (protocol edge) uid t) u v = none := by
  have hNone := BFSAllRoots.delivery_none_after_cover edge D t cover late u v
  have hEq := run_delivery_isSome_eq_allRoots edge uid t u v
  rw [hNone] at hEq
  cases h : delivery (protocol edge) (run (protocol edge) uid t) u v with
  | none => rfl
  | some _ =>
    rw [h] at hEq
    simp at hEq

/-- Under a per-root reachability cover `D`, every round `t ≥ D + 1` sends zero
physical messages. -/
theorem quiet_after_cover {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (D t : Nat)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D)
    (late : D + 1 ≤ t) :
    roundMessages (protocol edge) (run (protocol edge) uid t) = 0 := by
  rw [roundMessages_eq_allRoots]
  exact BFSAllRoots.quiet_after_cover edge D t cover late

/-- Under a per-root reachability cover `D`, cumulative physical messages over
any prefix `t` are at most `(D + 1) * |E|`. -/
theorem messages_le_cover_mul_edges {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (D t : Nat)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D) :
    messages (protocol edge) uid t ≤
      (D + 1) * BFS.edgesFrom edge (fun _ => true) := by
  rw [messages_eq_allRoots]
  exact BFSAllRoots.messages_le_cover_mul_edges edge D t cover

/-- Eventual unique leader election and quiescence on any nonempty strongly
connected digraph with injective UIDs: using `BFSAllRoots.exists_cover_all`,
there is a finite horizon `D` after which the unique maximal-UID leader and all
nonleaders persist with explicit outcomes, rounds `t ≥ D + 1` are silent, and
cumulative physical messages never exceed `(D + 1) * |E|`. -/
theorem eventual_election_strongly_connected {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat)
    (hne : Nonempty (Fin n))
    (hconn : ∀ u v : Fin n, ∃ k : Nat, Walk edge (fun w => w == u) k v)
    (hinj : ∀ u v : Fin n, uid u = uid v → u = v) :
    ∃ D : Nat,
      (∃ leader : Fin n,
        (∀ u : Fin n, uid u ≤ uid leader) ∧
        ∀ t : Nat, D ≤ t →
          decisionAt edge uid t leader = some true ∧
          ∀ v : Fin n, v ≠ leader → decisionAt edge uid t v = some false) ∧
      (∀ t : Nat, D + 1 ≤ t →
        roundMessages (protocol edge) (run (protocol edge) uid t) = 0) ∧
      (∀ t : Nat,
        messages (protocol edge) uid t ≤
          (D + 1) * BFS.edgesFrom edge (fun _ => true)) := by
  obtain ⟨D, hcover⟩ := BFSAllRoots.exists_cover_all edge
  have hdiam : ∀ u v : Fin n, Walk edge (fun w => w == u) D v :=
    fun u v => hcover u v (hconn u v)
  exact ⟨D,
    election_correct edge uid D hne hdiam hinj,
    fun t ht => quiet_after_cover edge uid D t hcover ht,
    fun t => messages_le_cover_mul_edges edge uid D t hcover⟩

end DistributedAlgorithms.BFSElection

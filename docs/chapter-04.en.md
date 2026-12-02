# Chapter 4 · Beyond the ring

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Flooding and local updates build global graph structures.

<a href="https://github.com/substratum-labs/distributed-algorithms-in-lean/archive/refs/heads/main.zip"><img src="stars.svg" alt="Download the interactive proof atlas" width="180"></a>

This chapter contributes 35 declarations to the shared atlas. [Open the downloaded reader](README.en.md#interactive)

[4.2.1–4.2.2 · Single-shot breadth-first search](#section-4-1) · [4.2.3 · Reusing a BFS tree for broadcast](#section-4-2)

<a id="section-4-1"></a>

## 4.2.1–4.2.2 · Single-shot breadth-first search

On a reliable synchronous directed graph, self-loops are allowed. The root broadcasts in round one. Each other vertex chooses a parent from its received searches and broadcasts once in the following round. If D bounds all distances from the root to reachable vertices, the tree is in place by D. By D+1, cumulative traffic equals the outgoing edges of all reachable vertices, hence |E| if every vertex is reachable. [Lynch lecture 2, slide 75](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=75)

<a id="section-4-2"></a>

## 4.2.3 · Reusing a BFS tree for broadcast

An external setup boundary supplies a BFS snapshot covering the reachable component. On a bidirectional network each nonroot with a parent registers once. Registration costs R−1 messages for R reachable vertices. Reusing the local child ports costs another R−1 for each fresh payload. Both counts exclude the original BFS search. Broadcast rounds start again at zero. Convergecast and global termination detection remain open. [Lynch lecture 2](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=77)

<a id="bfs-tree-traffic"></a>

## §§4.2.1–4.2.2 · Why does first arrival give a shortest-path tree, and how many messages does it cost?

Two searches can arrive together on a diamond. Port order selects the parent and the first arrival round determines shortest distance. Follow the stored pointers to the root, then count when each discovered vertex broadcasts.

#### protocol

A node sends only while active; the receiver chooses the first sender in port order.

[Lean source](../DistributedAlgorithms/BFS.lean#L18)

```lean
/-- A single-shot search. The root starts in the broadcast frontier. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Protocol n Unit (State n) Unit where
  edge := edge
  init := fun v _ => ⟨v == root, v == root, none⟩
  send := fun _ s _ => if s.active then some () else none
  update := fun _ s inbox =>
    if s.marked then { s with active := false }
    else match firstSender inbox with
      | none => s
      | some u => ⟨true, true, some u⟩
```

#### marked_iff_walk

A node is marked exactly when a walk from the root uses at most the current number of hops.

[Lean source](../DistributedAlgorithms/BFS.lean#L144)

```lean
theorem marked_iff_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).marked = true ↔
      Walk edge (fun u => u == root) t v := by
  induction t generalizing v with
  | zero =>
    simp only [run, protocol]
    constructor
    · intro h; exact Walk.seed v h
    · intro h; cases h with | seed _ h => exact h
  | succ t ih =>
    change (round (protocol edge root) (run (protocol edge root) (fun _ => ()) t) v).marked = true ↔ _
    rw [step_marked_iff]
    constructor
    · intro h
      rcases h with h | ⟨u, e, h⟩
      · exact Walk.wait ((ih v).mp h)
      · exact Walk.hop ((ih u).mp (active_marked edge root u t h)) e
    · intro h
      cases h with
      | wait h => exact Or.inl ((ih v).mpr h)
      | @hop _ u _ h e =>
        have := marked_edge_next edge root u v t ((ih u).mpr h) e
        exact (step_marked_iff edge root _ v).mp this
```

#### first_discovery_parent

In the round that first marks v, its parent was an active sender with an edge to v.

[Lean source](../DistributedAlgorithms/BFS.lean#L227)

```lean
/-- A first discovery stores a sender that actually transmitted in that round. -/
theorem first_discovery_parent {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (v : Fin n)
    (old : (run (protocol edge root) (fun _ => ()) t v).marked = false)
    (new : (run (protocol edge root) (fun _ => ()) (t+1) v).marked = true) :
    ∃ u, (run (protocol edge root) (fun _ => ()) (t+1) v).parent = some u ∧
      edge u v = true ∧ (run (protocol edge root) (fun _ => ()) t u).active = true := by
  let s := run (protocol edge root) (fun _ => ()) t
  change (s v).marked = false at old
  have new' : (round (protocol edge root) s v).marked = true := new
  change (if (s v).marked then { (s v) with active := false }
    else match firstSender (fun w => delivery (protocol edge root) s w v) with
    | none => s v
    | some w => ⟨true, true, some w⟩).marked = true at new'
  cases hf : firstSender (fun w => delivery (protocol edge root) s w v) with
  | none => simp [old, hf] at new'
  | some u =>
    refine ⟨u, ?_, (firstSender_edge edge root s u v hf).1, (firstSender_edge edge root s u v hf).2⟩
    change (if (s v).marked then { (s v) with active := false }
      else match firstSender (fun w => delivery (protocol edge root) s w v) with
      | none => s v
      | some w => ⟨true, true, some w⟩).parent = some u
    simp [old, hf]
```

#### parent_at_discovery

When v has shortest distance d+1, its recorded parent delivered a search on an incoming edge and has shortest distance d.

[Lean source](../DistributedAlgorithms/BFSParents.lean#L41)

```lean
/-- At first discovery the recorded parent sent an actual search, follows a real
incoming edge, and has shortest distance exactly one less. -/
theorem parent_at_discovery {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (d : Nat)
    (dist : AtDistance e r v (d+1)) :
    ∃ u, (run (protocol e r) (fun _ => ()) (d+1) v).parent = some u ∧
      delivery (protocol e r) (run (protocol e r) (fun _ => ()) d) u v = some () ∧
      e u v = true ∧ AtDistance e r u d := by
  obtain ⟨seen,early⟩ := (first_marked_iff e r (d+1) v).mpr dist
  obtain ⟨u,ptr,edge,active⟩ := first_discovery_parent e r d v (early d (by omega)) seen
  refine ⟨u,ptr,?_,edge,frontier_shortest e r u d active⟩
  change (if e u v then (if (run (protocol e r) (fun _ => ()) d u).active then some () else none) else none) = _
  simp [edge, active]
```

#### parent_chain_to_root

If v has shortest distance d, then from round d onward, following d parents in one snapshot leads back to the root.

[Lean source](../DistributedAlgorithms/BFSParents.lean#L62)

```lean
/-- At any observation after discovery, following d stored parents leads to
the root, where d is the shortest directed distance. -/
theorem parent_chain_to_root {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (d t : Nat)
    (dist : AtDistance e r v d) (later : d ≤ t) :
    ParentChain e r (run (protocol e r) (fun _ => ()) t) v d := by
  induction d generalizing v with
  | zero =>
    have h := dist.1
    cases h with
    | seed _ hs =>
      obtain rfl : v = r := by simpa using hs
      exact .root
  | succ d ih =>
    obtain ⟨u, ptr, _, edge, shortest⟩ := parent_at_discovery e r v d dist
    have seen := (marked_iff_walk e r (d+1) v).mpr dist.1
    exact .child ((parent_stable e r v later seen).trans ptr) edge (ih u shortest (by omega))
```

#### marked_parent_chain

For every currently marked vertex, the proof finds its shortest distance and a parent chain of that length in the current tree.

[Lean source](../DistributedAlgorithms/BFSParents.lean#L79)

```lean
/-- Every marked vertex already has its shortest parent path in the current snapshot. -/
theorem marked_parent_chain {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (t : Nat)
    (seen : (run (protocol e r) (fun _ => ()) t v).marked = true) :
    ∃ d ≤ t, AtDistance e r v d ∧ ParentChain e r (run (protocol e r) (fun _ => ()) t) v d := by
  have first (k : Nat) (hk : Walk e (fun u => u == r) k v) :
      ∃ d ≤ k, AtDistance e r v d := by
    induction k with
    | zero => exact ⟨0, by omega, hk, by omega⟩
    | succ k ih =>
      by_cases prev : Walk e (fun u => u == r) k v
      · obtain ⟨d,le,dist⟩ := ih prev
        exact ⟨d,by omega,dist⟩
      · refine ⟨k+1,by omega,hk,?_⟩
        intro j hj walk
        have earlier := (marked_iff_walk e r j v).mpr walk
        exact prev ((marked_iff_walk e r k v).mp (marked_later e r v (by omega) earlier))
  obtain ⟨d,le,dist⟩ := first t ((marked_iff_walk e r t v).mp seen)
  exact ⟨d,le,dist,parent_chain_to_root e r v d t dist le⟩
```

#### edgeSends_succ

Through round t+1 the ordered pair u,v has carried one search if the edge exists and u was marked by round t. Otherwise its count is zero.

[Lean source](../DistributedAlgorithms/BFSTraffic.lean#L150)

```lean
/-- At t+1 an edge has carried precisely one search iff its tail was reached by t. -/
theorem edgeSends_succ {n} (e : Fin n → Fin n → Bool) (r u v : Fin n) (t : Nat) :
    edgeSends e r u v (t+1) =
      (e u v && (run (protocol e r) (fun _ => ()) t u).marked).toNat := by
  have slotCount (k : Nat) : edgeSends e r u v k =
      (e u v && ((run (protocol e r) (fun _ => ()) k u).marked &&
        !(run (protocol e r) (fun _ => ()) k u).active)).toNat := by
    induction k with
    | zero => simp [edgeSends, run, protocol]
    | succ k ih =>
      let s := run (protocol e r) (fun _ => ()) k
      rw [edgeSends, ih, delivered_active]
      change (e u v && ((s u).marked && !(s u).active)).toNat + (e u v && (s u).active).toNat =
        (e u v && ((step (protocol e r) s u).marked && !(step (protocol e r) s u).active)).toNat
      rw [spent_step]
      have inv : (s u).active = true → (s u).marked = true := active_marked e r u k
      cases he : e u v <;> cases hm : (s u).marked <;> cases ha : (s u).active <;> simp_all
  exact (slotCount (t+1)).trans (congrArg (fun b => (e u v && b).toNat) (spent_step e r _ u))
```

#### messages_eq_spent_edges

Cumulative transmissions equal the outgoing edges of marked vertices that have finished broadcasting. A vertex discovered in this round sends in the next one.

[Lean source](../DistributedAlgorithms/BFSTraffic.lean#L43)

```lean
/-- A finite prefix has paid exactly for the outgoing edges of marked vertices
whose broadcast round has passed. -/
theorem messages_eq_spent_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (t : Nat) :
    messages (protocol e r) (fun _ => ()) t =
      edgesFrom e (fun v => let s := run (protocol e r) (fun _ => ()) t v; s.marked && !s.active) := by
  induction t with
  | zero =>
    simp [messages, edgesFrom, occupied, run, protocol, List.filter_eq_nil_iff.mpr]
  | succ t ih =>
    rw [messages, ih]
    let s := run (protocol e r) (fun _ => ()) t
    apply count_split
    rintro ⟨u,v⟩
    change (e u v && ((s u).marked && !(s u).active)).toNat +
      (delivery (protocol e r) s u v).isSome.toNat =
      (e u v && ((step (protocol e r) s u).marked && !(step (protocol e r) s u).active)).toNat
    rw [spent_step, delivered_active]
    have h : (s u).active = true → (s u).marked = true := active_marked e r u t
    cases he : e u v <;> cases hm : (s u).marked <;> cases ha : (s u).active <;> simp_all
```

#### messages_le_edges

At every cutoff the accumulated count of actual transmissions is at most the number of directed edges.

[Lean source](../DistributedAlgorithms/BFSTraffic.lean#L63)

```lean
theorem messages_le_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (t : Nat) :
    messages (protocol e r) (fun _ => ()) t ≤ edgesFrom e (fun _ => true) := by
  rw [messages_eq_spent_edges]
  apply count_mono
  rintro ⟨u,v⟩ h
  cases he : e u v <;> simp_all
```

#### exists_cover

Finiteness gives a common hop bound on all reachable vertices, including when part of the graph is disconnected.

[Lean source](../DistributedAlgorithms/BFSTraffic.lean#L88)

```lean
/-- A finite directed graph has a common finite discovery horizon, including
when only part of the graph is reachable. -/
theorem exists_cover {n} (e : Fin n → Fin n → Bool) (r : Fin n) : ∃ D, CoversReachable e r D := by
  have cover (vs : List (Fin n)) : ∃ D, ∀ v ∈ vs,
      (∃ k, Walk e (fun x => x == r) k v) → Walk e (fun x => x == r) D v := by
    induction vs with
    | nil => exact ⟨0, by simp⟩
    | cons u us ih =>
      obtain ⟨d,hd⟩ := ih
      by_cases reachable : ∃ k, Walk e (fun x => x == r) k u
      · obtain ⟨k,hk⟩ := reachable
        refine ⟨max k d, fun v hv hr => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact walk_by_later hk (Nat.le_max_left ..)
        · exact walk_by_later (hd v hv hr) (Nat.le_max_right ..)
      · exact ⟨d,fun v hv hr => by
          rcases List.mem_cons.mp hv with rfl | hv
          · exact False.elim (reachable hr)
          · exact hd v hv hr⟩
  obtain ⟨D,hd⟩ := cover (List.finRange n)
  exact ⟨D, fun v => hd v (List.mem_finRange v)⟩
```

#### messages_eq_reachable_edges

Let D bound the distances of all reachable vertices. At D+1 and at every later cutoff, cumulative traffic equals the number of edges with a reachable tail.

[Lean source](../DistributedAlgorithms/BFSTraffic.lean#L115)

```lean
/-- After one extra broadcast round, the total is exactly the number of edges
from reachable vertices and remains so at every later horizon. -/
theorem messages_eq_reachable_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n)
    (D t : Nat) (cover : CoversReachable e r D) (late : D+1 ≤ t) :
    messages (protocol e r) (fun _ => ()) t = reachableEdges e r := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  rw [messages_succ_eq_marked_edges]
  unfold reachableEdges
  congr 1
  funext v
  have eqv : (run (protocol e r) (fun _ => ()) k v).marked = true ↔
      ∃ j, Walk e (fun x => x == r) j v := by
    rw [marked_iff_walk]
    exact ⟨fun h => ⟨k,h⟩, fun h => walk_by_later (cover v h) (by omega)⟩
  cases hm : (run (protocol e r) (fun _ => ()) k v).marked <;> simp_all
```

#### quiet_after_cover

Every further round has zero transmissions after the last possible broadcasts. This result does not require a termination detector.

[Lean source](../DistributedAlgorithms/BFSTraffic.lean#L169)

```lean
/-- After the last reachable broadcast, every further round costs zero messages. -/
theorem quiet_after_cover {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (cover : CoversReachable e r D) (late : D+1 ≤ t) :
    roundMessages (protocol e r) (run (protocol e r) (fun _ => ()) t) = 0 := by
  have now := messages_eq_reachable_edges e r D t cover late
  have next := messages_eq_reachable_edges e r D (t+1) cover (by omega)
  rw [messages, now] at next
  omega
```

<a id="tree-registration"></a>

## §4.2.3 · How much does reusing a BFS tree save?

In a bidirectional diamond the search uses eight directed links. Registration learns three tree edges. Each later message needs just three transmissions, and the fourth vertex receives it in round two.

#### registration

Each node reads its own parent pointer and sends that parent a registration over the reverse link in the first round.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L13)

```lean
/-- One synchronous registration round, started at an externally supplied boundary. -/
def registration {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n (Option (Fin n)) (RegistrationState n) Unit where
  edge := edge
  init := fun _ p => ⟨p, false, fun _ => false⟩
  send := fun _ s v => if !s.sent && s.parent == some v then some () else none
  update := fun _ s inbox => ⟨s.parent, true, fun u => s.children u || (inbox u).isSome⟩
```

#### registrationInput

Take this node’s parent field from the BFS snapshot at the supplied boundary.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L21)

```lean
/-- The only input to a node is its own parent at the supplied BFS boundary. -/
def registrationInput {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (v : Fin n) : Option (Fin n) :=
  (run (BFS.protocol edge root) (fun _ => ()) D v).parent
```

#### registration_iff_parent

With symmetric edges, v learns u as a child exactly when u chose v as its parent.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L26)

```lean
/-- Reliable reverse delivery records exactly the senders that selected this node. -/
theorem registration_iff_parent {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) (symmetric : ∀ u v, edge u v = edge v u)
    (u v : Fin n) :
    (run (registration edge) (registrationInput edge root D) 1 v).children u = true ↔
      (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v := by
  have neighbor : (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v →
      edge u v = true := by
    intro h
    rw [symmetric]
    exact BFS.parent_edge edge root D v u h
  simp only [run, round, step, registration, delivery, registrationInput]
  by_cases hp : (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v
  · simp [hp, neighbor hp]
  · simp [hp]
```

#### unreachable_parent_none

An unreachable vertex remains unmarked and cannot acquire a parent to register with.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L66)

```lean
/-- Unreachable vertices retain no parent in the actual BFS execution. -/
theorem unreachable_parent_none {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) (v : Fin n)
    (unreachable : ∀ t, ¬ Walk edge (fun u => u == root) t v) :
    registrationInput edge root D v = none := by
  have notMarked : (run (BFS.protocol edge root) (fun _ => ()) D v).marked ≠ true :=
    fun h => unreachable D ((BFS.marked_iff_walk edge root D v).mp h)
  unfold registrationInput
  cases hp : (run (BFS.protocol edge root) (fun _ => ()) D v).parent with
  | none => rfl
  | some u =>
    have h := parent_some_marked edge root v D (by simp [hp])
    exact False.elim (notMarked h)
```

#### root_parent_none

The root has no parent, even with a self-loop.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L80)

```lean
/-- The root never registers, including when it has a self-loop. -/
theorem root_parent_none {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) : registrationInput edge root D root = none :=
  BFS.root_parent edge root D
```

#### registration_quiet

After the first registration round every outgoing registration slot stays empty.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L85)

```lean
/-- A registration is sent only in the initial round. -/
theorem registration_quiet {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Option (Fin n)) (t : Nat) (u v : Fin n) :
    delivery (registration edge) (run (registration edge) input (t + 1)) u v = none := by
  simp [delivery, run, round, step, registration]
```

#### cache_stable

The child ports learned in the registration round remain unchanged in later rounds.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L91)

```lean
/-- The cache obtained after one registration round is retained thereafter. -/
theorem cache_stable {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Option (Fin n))
    (t : Nat) (u v : Fin n) :
    (run (registration edge) input (t+1) u).children v = (run (registration edge) input 1 u).children v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((run (registration edge) input (t+1) u).children v ||
      (delivery (registration edge) (run (registration edge) input (t+1)) v u).isSome) = _
    rw [registration_quiet,ih]; simp only [Option.isSome_none, Bool.or_false]
```

#### registration_messages

Each reachable vertex other than the root sends one registration to its parent. With R reachable vertices the total is R−1.

[Lean source](../DistributedAlgorithms/RegisteredTree.lean#L153)

```lean
/-- The actual one-round setup spends one slot per reachable nonroot vertex. -/
theorem registration_messages {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) :
    messages (registration e) (registrationInput e r D) 1 = reachableCount e r - 1 := by
  change 0 + occupied _ _ = _
  rw [Nat.zero_add, slots_total (fun u v => (delivery (registration e) (run (registration e) (registrationInput e r D) 0) u v).isSome)]
  have eqv (u v : Fin n) : (delivery (registration e)
      (run (registration e) (registrationInput e r D) 0) u v).isSome =
        (registrationInput e r D u == some v) := child_bool e r D symm v u
  simp only [eqv,total_parent]
  exact count_parents e r D cover
```

#### cached_walk_iff

After registration on a completed BFS snapshot, the child ports give exactly the same root reachability within any hop budget as the original edges.

[Lean source](../DistributedAlgorithms/RegisteredTree.lean#L22)

```lean
/-- Every bounded-time walk has a tree path within the same hop budget. -/
theorem cached_walk_iff {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) (t : Nat) (v : Fin n) :
    Walk (childPort e r D) (fun x => x == r) t v ↔ Walk e (fun x => x == r) t v := by
  constructor
  · intro h
    induction h with
    | seed x hx => exact .seed x hx
    | wait _ ih => exact .wait ih
    | hop _ edge ih => exact .hop ih (cached_edge e r D symm edge)
  · intro w
    obtain ⟨d,_,shortest,chain⟩ := BFS.marked_parent_chain e r v D
      ((BFS.marked_iff_walk e r D v).mpr (cover v ⟨t,w⟩))
    have within : d ≤ t := Nat.le_of_not_gt fun lt => shortest.2 t lt w
    apply walk_later (t := d) _ within
    clear w shortest within
    clear ‹d ≤ D›
    induction chain with
    | root => exact .seed _ (by simp)
    | child ptr _ _ ih =>
      apply Walk.hop _ ((registration_iff_parent e r D symm _ _).mpr ptr)
      exact ih
```

#### payloadProtocol

The root starts with the new payload. On first receipt a node forwards it once along its cached child ports, then retains the value.

[Lean source](../DistributedAlgorithms/TreePayload.lean#L12)

```lean
def payloadProtocol {n : Nat} (e : Fin n → Fin n → Bool) (α : Type) :
    Protocol n ((Fin n → Bool) × Option α) (PayloadState n α) α where
  edge := e
  init := fun _ (ports, value) => ⟨ports,value,value.isSome⟩
  send := fun _ s v => if s.active && s.children v then s.value else none
  update := fun _ s box =>
    if s.value.isSome then {s with active := false}
    else match BFS.firstSender (fun u => (box u).map fun _ => ()) with
      | none => s
      | some u => ⟨s.children,box u,true⟩
```

#### payload_run

In every round the actual payload state follows the single-shot BFS frontier on the learned child edges.

[Lean source](../DistributedAlgorithms/TreePayload.lean#L41)

```lean
/-- Simulation of the payload-carrying machine by the BFS frontier on learned ports. -/
theorem payload_run {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (t : Nat) (v : Fin n) :
    run (payloadProtocol e α) (payloadInput e r D x) t v =
      decorate (childPort e r D v) x (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t v) := by
  induction t generalizing v with
  | zero => cases h : v == r <;> simp [run,payloadProtocol,payloadInput,decorate,BFS.protocol,h]
  | succ t ih =>
    let tree := childPort e r D
    let s := run (BFS.protocol tree r) (fun _ => ()) t
    let box := fun u => delivery (BFS.protocol tree r) s u v
    have traffic (u : Fin n) := sends_match e r D symm x s (fun i => BFS.active_marked tree r i t) u v
    have inputs : (fun u => ((box u).map (fun _ => x)).map fun _ => ()) = box := by
      funext u; cases hb : box u <;> rfl
    have boxes : (fun u => delivery (payloadProtocol e α) (run (payloadProtocol e α) (payloadInput e r D x) t) u v) =
        (fun u => (box u).map (fun _ => x)) := by rw [funext ih]; funext u; exact traffic u
    let old := decorate (tree v) x (s v)
    change (payloadProtocol e α).update v _ _ = decorate (tree v) x ((BFS.protocol tree r).update v (s v) box)
    rw [boxes, ih v]
    change (if old.value.isSome then {old with active := false} else
           match BFS.firstSender (fun u => ((box u).map (fun _ => x)).map fun _ => ()) with
           | none => old | some u => ⟨old.children,(box u).map (fun _ => x),true⟩) =
        decorate (tree v) x (if (s v).marked then {s v with active := false} else
           match BFS.firstSender box with | none => s v | some u => ⟨true,true,some u⟩)
    rw [inputs]
    cases hm : (s v).marked
    · cases choice : BFS.firstSender box with
      | none => simp [old,decorate,hm]
      | some u =>
        have occurs := List.find?_some (p := fun i => (box i).isSome) choice
        cases hb : box u <;> simp_all [old,decorate]
    · simp [old,decorate,hm]
```

#### receives_iff_distance_le

Count from the start of the fresh broadcast. A node holds the root payload at round t exactly when it lies within t hops of the root in the original graph.

[Lean source](../DistributedAlgorithms/TreePayload.lean#L74)

```lean
/-- Exact value, including the absence of any packet outside the reachable component. -/
theorem receives_iff_distance_le {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) (x : α) (t : Nat) (v : Fin n) :
    (run (payloadProtocol e α) (payloadInput e r D x) t v).value = some x ↔
      Walk e (fun u => u == r) t v := by
  rw [payload_run e r D symm, ← cached_walk_iff e r D symm cover, ← BFS.marked_iff_walk]
  cases h : (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t v).marked <;> simp [decorate,h]
```

#### payload_integrity

The stored value is either absent or exactly the root payload. This also covers payload types with an empty value of their own.

[Lean source](../DistributedAlgorithms/TreePayload.lean#L174)

```lean
/-- No other payload can be created. In particular an application payload
that is itself none still travels as some none. -/
theorem payload_integrity {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (t : Nat) (v : Fin n) :
    let value := (run (payloadProtocol e α) (payloadInput e r D x) t v).value
    value = none ∨ value = some x := by
  rw [payload_run e r D symm]
  cases h : (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t v).marked <;> simp [decorate,h]
```

#### messages_eq_tree_edges

If D bounds all reachable distances, cumulative payload traffic reaches exactly R−1 by round D and stays there. A deepest vertex has no children left to notify.

[Lean source](../DistributedAlgorithms/TreePayload.lean#L130)

```lean
/-- After D dissemination rounds all tree edges have carried their payload. -/
theorem messages_eq_tree_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (x : α) (t : Nat) (time : D ≤ t) :
    messages (payloadProtocol e α) (payloadInput e r D x) t = reachableCount e r - 1 := by
  rw [payload_count e r D symm, ← cached_edges_count e r D symm cover]
  cases t with
  | zero =>
    obtain rfl : D = 0 := Nat.eq_zero_of_le_zero time
    have no u v : childPort e r 0 u v = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hp := (registration_iff_parent e r 0 symm v u).mp h
      contradiction
    simp [messages,BFS.edgesFrom,occupied,no,List.filter_eq_nil_iff.mpr]
  | succ k =>
    let tree := childPort e r D
    rw [BFS.messages_succ_eq_marked_edges]
    apply congrArg (occupied _)
    funext ⟨u,v⟩
    change (tree u v && (run (BFS.protocol tree r) (fun _ => ()) k u).marked) = (tree u v && true)
    cases h : tree u v with
    | false => rfl
    | true =>
      have hw := parent_by e r u v k D time symm cover h
      simp [(BFS.marked_iff_walk tree r k u).mpr hw]
```

#### payload_on_edge_by_horizon

By round D each learned parent-to-child link has carried exactly one payload. Every other physical link has carried zero.

[Lean source](../DistributedAlgorithms/TreePayload.lean#L183)

```lean
/-- At the dissemination horizon each cached child link has carried exactly one
copy and every other link has carried zero, for arbitrary payloads. -/
theorem payload_on_edge_by_horizon {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (x : α) (u v : Fin n) (t : Nat) (late : D ≤ t) :
    payloadOnEdge e r D x u v t = (childPort e r D u v).toNat := by
  cases t with
  | zero =>
    obtain rfl : D = 0 := Nat.eq_zero_of_le_zero late
    cases h : childPort e r 0 u v with
    | false => rfl
    | true => have := (registration_iff_parent e r 0 symm v u).mp h; contradiction
  | succ t =>
    rw [payload_on_edge e r D symm]
    cases h : childPort e r D u v with
    | false => rfl
    | true =>
      have hw := parent_by e r u v t D late symm cover h
      simp [(BFS.marked_iff_walk _ r t u).mpr hw]
```

## Supporting definitions and lemmas

#### AtDistance

There is a walk from the root using at most d hops, and no smaller bound permits one.

[Lean source](../DistributedAlgorithms/BFSParents.lean#L7)

```lean
/-- Shortest distance d, expressed independently of the search states. -/
def AtDistance {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (d : Nat) : Prop :=
  Walk e (fun u => u == r) d v ∧ ∀ k < d, ¬ Walk e (fun u => u == r) k v
```

#### ParentChain

Follow parents stored in the same round. Each parent has a directed edge to its child. A zero-length chain starts at the root.

[Lean source](../DistributedAlgorithms/BFSParents.lean#L54)

```lean
/-- A path follows the actual stored parent field, at one fixed observation
round, from each child towards the root. Length counts real directed edges. -/
inductive ParentChain {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n)
    (states : Fin n → State n) : Fin n → Nat → Prop where
  | root : ParentChain e r states r 0
  | child {p v k} : (states v).parent = some p → e p v = true →
      ParentChain e r states p k → ParentChain e r states v (k+1)
```

#### first_marked_iff

The first marked round is the least round admitting a bounded walk.

[Lean source](../DistributedAlgorithms/BFS.lean#L169)

```lean
/-- First marking is exactly the least bounded-walk round. -/
theorem first_marked_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (v : Fin n) :
    ((run (protocol edge root) (fun _ => ()) t v).marked = true ∧
      ∀ k, k < t → (run (protocol edge root) (fun _ => ()) k v).marked = false) ↔
    (Walk edge (fun u => u == root) t v ∧
      ∀ k, k < t → ¬ Walk edge (fun u => u == root) k v) := by
  rw [marked_iff_walk]
  constructor
  · rintro ⟨h, earlier⟩
    refine ⟨h, ?_⟩
    intro k hk walk
    have marked := (marked_iff_walk edge root k v).mpr walk
    rw [earlier k hk] at marked
    contradiction
  · rintro ⟨h, earlier⟩
    refine ⟨h, ?_⟩
    intro k hk
    cases hm : (run (protocol edge root) (fun _ => ()) k v).marked with
    | false => rfl
    | true => exact False.elim (earlier k hk ((marked_iff_walk edge root k v).mp hm))
```

#### marked_edge_next

Every outgoing neighbor of a marked sender is marked by the next round.

[Lean source](../DistributedAlgorithms/BFS.lean#L104)

```lean
theorem marked_edge_next {n : Nat} (edge : Fin n → Fin n → Bool)
    (root u v : Fin n) (t : Nat)
    (hu : (run (protocol edge root) (fun _ => ()) t u).marked = true)
    (e : edge u v = true) :
    (run (protocol edge root) (fun _ => ()) (t+1) v).marked = true := by
  induction t with
  | zero =>
    have active : (run (protocol edge root) (fun _ => ()) 0 u).active = true := by
      simpa [run, protocol] using hu
    exact (step_marked_iff edge root _ v).mpr (Or.inr ⟨u, e, active⟩)
  | succ t ih =>
    cases hm : (run (protocol edge root) (fun _ => ()) t u).marked with
    | true =>
      exact marked_persistent edge root v (t+1) (ih hm)
    | false =>
      have active : (run (protocol edge root) (fun _ => ()) (t+1) u).active = true :=
        newly_marked_active edge root _ u hm hu
      exact (step_marked_iff edge root _ v).mpr (Or.inr ⟨u, e, active⟩)
```

#### parent_edge

A parent stored by BFS sent along a real directed edge.

[Lean source](../DistributedAlgorithms/BFS.lean#L200)

```lean
/-- Every stored parent is an actual incoming neighbor. -/
theorem parent_edge {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (u v : Fin n)
    (h : (run (protocol edge root) (fun _ => ()) t v).parent = some u) :
    edge u v = true := by
  induction t with
  | zero => simp [run, protocol] at h
  | succ t ih =>
    change (if (run (protocol edge root) (fun _ => ()) t v).marked then
      { (run (protocol edge root) (fun _ => ()) t v) with active := false }
      else match firstSender (fun w => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) w v) with
      | none => (run (protocol edge root) (fun _ => ()) t v)
      | some w => ⟨true, true, some w⟩).parent = some u at h
    cases hm : (run (protocol edge root) (fun _ => ()) t v).marked with
    | true =>
      simp [hm] at h
      exact ih h
    | false =>
      cases hf : firstSender (fun w => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) w v) with
      | none =>
        simp [hm, hf] at h
        exact ih h
      | some w =>
        simp [hm, hf] at h
        subst w
        exact (firstSender_edge edge root _ u v hf).1
```

#### RegistrationState

The node stores its own parent, whether its single registration has been sent, and which incoming ports have sent registrations.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L7)

```lean
/-- Local registration state: a node knows only its own parent and incoming ports. -/
structure RegistrationState (n : Nat) where
  parent : Option (Fin n)
  sent : Bool
  children : Fin n → Bool
```

#### messages_le_tree_edges

Every prefix of a fresh broadcast uses at most R−1 messages.

[Lean source](../DistributedAlgorithms/TreePayload.lean#L100)

```lean
theorem messages_le_tree_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) (x : α) (t : Nat) :
    messages (payloadProtocol e α) (payloadInput e r D x) t ≤ reachableCount e r - 1 := by
  rw [payload_count e r D symm, ← cached_edges_count e r D symm cover]
  exact BFS.messages_le_edges _ _ _
```

#### parent_some_marked

Installing a parent is possible only when the search has marked the node.

[Lean source](../DistributedAlgorithms/TreeBroadcast.lean#L42)

```lean
/-- A parent can only be installed when the search marks its owner. -/
theorem parent_some_marked {n : Nat} (edge : Fin n → Fin n → Bool)
    (root v : Fin n) (t : Nat) :
    (run (BFS.protocol edge root) (fun _ => ()) t v).parent.isSome = true →
      (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true := by
  induction t with
  | zero => simp [run, BFS.protocol]
  | succ t ih =>
    change (if (run (BFS.protocol edge root) (fun _ => ()) t v).marked then
      { (run (BFS.protocol edge root) (fun _ => ()) t v) with active := false }
      else match BFS.firstSender (fun u => delivery (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) u v) with
      | none => (run (BFS.protocol edge root) (fun _ => ()) t v)
      | some u => ⟨true, true, some u⟩).parent.isSome = true → _
    change _ → (if (run (BFS.protocol edge root) (fun _ => ()) t v).marked then
      { (run (BFS.protocol edge root) (fun _ => ()) t v) with active := false }
      else match BFS.firstSender (fun u => delivery (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) u v) with
      | none => (run (BFS.protocol edge root) (fun _ => ()) t v)
      | some u => ⟨true, true, some u⟩).marked = true
    cases hm : (run (BFS.protocol edge root) (fun _ => ()) t v).marked <;>
      cases hf : BFS.firstSender (fun u => delivery (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) u v) <;> simp_all
```

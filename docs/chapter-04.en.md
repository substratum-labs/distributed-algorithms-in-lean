# Chapter 4 · Beyond the ring

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Flooding and local updates build global graph structures.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/4"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 125 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[4.1 · Leader election by flooding](#section-4-1) · [4.2.1–4.2.2 · Single-shot breadth-first search](#section-4-2) · [4.2.2 · Child registration on directed networks](#section-4-3) · [4.2.2 · Completion on directed networks](#section-4-4) · [4.2.3 · Reusing a BFS tree for broadcast](#section-4-5) · [4.2.3 · Convergecast and completion](#section-4-6) · [4.2.3 · Completion from startup with a known depth bound](#section-4-7) · [4.2.3 · Completion with local acknowledgments](#section-4-8) · [4.2.3 · Broadcast during BFS](#section-4-9) · [4.2.3 · Simultaneous tagged BFS](#section-4-10) · [4.2.3 · Election by tagged BFS](#section-4-11) · [4.2.3 · Diameter by BFS and convergecast](#section-4-12) · [4.3 · Synchronous Bellman–Ford](#section-4-13) · [4.4 · Finding a fragment’s lightest outgoing edge](#section-4-14) · [4.4 · Joining fragments](#section-4-15) · [4.4 · Choosing the next fragment root](#section-4-16) · [4.4 · Notifying the endpoints](#section-4-17) · [4.4 · Rerooting the joined forest](#section-4-18) · [4.4 · Repeated synchronous MST phases](#section-4-19) · [4.4 · Local synchronous MST termination](#section-4-20) · [4.4 · Synchronous MST with permanent rejections](#section-4-21) · [4.4 · Equal-weight MSTs and leader election](#section-4-22) · [4.5 · Randomized maximal independent set](#section-4-23) · [4.6 · Bibliographic notes](#section-4-24) · [4.7 · Exercises](#section-4-25)

<a id="section-4-1"></a>

## 4.1 · Leader election by flooding

On a reliable synchronous directed network, every process starts with a distinct identifier. When the common round deadline D bounds every directed distance, FloodMax and OptFloodMax elect the maximum identifier and report nonleader at all other processes. FloodMax sends exactly D × |E| messages, one per directed edge per round. OptFloodMax can send fewer by forwarding only fresh estimates. Both stop sending at the deadline. [Proof walkthrough](#synchronous-floodmax) · [Lynch lecture 2](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec02/)

<a id="section-4-2"></a>

## 4.2.1–4.2.2 · Single-shot breadth-first search

On a reliable synchronous directed graph, self-loops are allowed. The root broadcasts in round one. Each other vertex chooses a parent from its received searches and broadcasts once in the following round. If D bounds all distances from the root to reachable vertices, the tree is in place by D. By D+1, cumulative traffic equals the outgoing edges of all reachable vertices, hence |E| if every vertex is reachable. [Proof walkthrough](#bfs-tree-traffic) · [Lynch lecture 2, slide 75](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=75)

<a id="section-4-3"></a>

## 4.2.2 · Child registration on directed networks

On a reliable directed network, a vertex starts a tagged one-shot flood when it joins the BFS tree. The notice carries its chosen parent. Each process waits for a notice from every outgoing neighbor and recognizes its children by their advertised choices. This allows indirect replies on one-way links. If D bounds all directed pairwise distances, all replies are present by 2D. The bundled network is quiet from 2D+1 and sends at most (2D+1) × |E| physical messages. Nodes use no diameter bound. This registration step supplies local child information for the bottom-up completion report. [Proof walkthrough](#synchronous-directed-bfs-registration) · [Lynch lecture 2, slide 76](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=76)

<a id="section-4-4"></a>

## 4.2.2 · Completion on directed networks

A process finishes after every outgoing port has replied and every accepted child’s completion tag has arrived. Tagged floods return those notices even when the parent link has no reverse. The root’s local completion implies that every reachable process has finished. If D bounds all directed pairwise distances, all processes finish by 2D + (D+1)². Physical bundled traffic is bounded by one more round times the directed edge count. Each completion tag crosses each directed edge at most once. The root completes locally without issuing its own tag. [Proof walkthrough](#synchronous-directed-bfs-completion)

<a id="section-4-5"></a>

## 4.2.3 · Reusing a BFS tree for broadcast

An external setup boundary supplies a BFS snapshot covering the reachable component. On a bidirectional network each nonroot with a parent registers once. Registration costs R−1 messages for R reachable vertices. Reusing the local child ports costs another R−1 for each fresh payload. Both counts exclude the original BFS search. Broadcast rounds start again at zero. [Proof walkthrough](#tree-registration) · [Lynch lecture 2](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=77)

<a id="section-4-6"></a>

## 4.2.3 · Convergecast and completion

On reliable bidirectional links, leaves of the registered tree can report immediately. Each other process waits for all registered children, combines their contributor tags with its own, and sends one report to its parent. Any root result contains exactly the reachable vertices. A bound D on their distance from the root gives completion by D rounds, with R−1 actual upward sends for R reachable vertices. The result is for one convergecast after setup. It does not establish detection of when the BFS snapshot and registration are ready. [Proof walkthrough](#synchronous-tree-convergecast) · [Lynch lecture 2, slides 76 and 78](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=76)

<a id="section-4-7"></a>

## 4.2.3 · Completion from startup with a known depth bound

On reliable bidirectional links, the common depth bound D gives each process a schedule. At boundary D+1 the last search round has finished. The next round exchanges child registrations. A root result is available by 2D+2 and thereafter contains exactly the reachable contributors. The actual deliveries cost Eᵣ + 2(R−1), where Eᵣ counts directed edges with a reachable tail and R counts reachable vertices. The schedule requires a known D. [Proof walkthrough](#synchronous-bfs-completion)

<a id="section-4-8"></a>

## 4.2.3 · Completion with local acknowledgments

In each three-round cycle, the BFS frontier searches, each recipient replies whether it chose the search sender as parent, and completed children report upward. A process waits for replies on every outgoing port it searched and for reports from the children those replies identify. Once the root is done, every reachable process has completed. On reliable bidirectional links, the root is done by round 3(2D+1), where D bounds the distances from the root. The protocol runs without knowing D. The exact total is 2Eᵣ + R−1 delivered messages, where Eᵣ counts directed edges with reachable tails and R counts reachable vertices. [Proof walkthrough](#synchronous-bfs-termination) · [Lynch lecture 2, slide 76](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=76)

<a id="section-4-9"></a>

## 4.2.3 · Broadcast during BFS

On a reliable directed graph, the root includes its payload in the first search. A process stores the payload when it first joins the BFS tree and forwards it in its next round. It chooses the same parent as in plain BFS and receives the payload at its shortest directed hop distance from the root. Every prefix uses exactly the same number of messages as plain BFS. By D+1 rounds the total is the number of directed edges with a reachable tail, where D bounds the reachable distances. [Proof walkthrough](#synchronous-bfs-piggyback) · [Lynch lecture 2, slide 77](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=77)

<a id="section-4-10"></a>

## 4.2.3 · Simultaneous tagged BFS

In a reliable directed network, each process starts a search with its own tag. Each receiver records the first incoming round boundary for each tag, giving its shortest directed hop distance from that source. Unreachable sources never appear in the receiver’s table. Each directed edge carries a single bundle in a round with any active tag. If D covers every reachable distance, at most (D+1) × |E| physical messages are sent, and the network is quiet after that boundary. The election application uses the search to distribute identifiers, and the diameter application uses its recorded distances. [Proof walkthrough](#synchronous-bfs-all-roots) · [Lynch lecture 2, slide 78](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=78)

<a id="section-4-11"></a>

## 4.2.3 · Election by tagged BFS

In a reliable strongly connected directed network, each process starts a tagged search carrying its own UID. Each process knows the finite roster of tags and waits until the UID for every tag has arrived. With distinct UIDs, the maximum alone records leader and everyone else records nonleader. If every pair is within D directed hops, all decisions are present by round D, without supplying D to the protocol. The actual bundled traffic equals the simultaneous search traffic and uses at most (D+1) × |E| physical messages. [Proof walkthrough](#synchronous-bfs-election) · [Lynch lecture 2, slide 78](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=78)

<a id="section-4-12"></a>

## 4.2.3 · Diameter by BFS and convergecast

In a reliable connected network with bidirectional links, each vertex knows its depth in every BFS tree once discovery finishes. Each tree reports the maximum of its depths to its own root. The collector’s tree then reports the maximum of those heights. This is the greatest shortest-path distance between any two vertices. After BFS discovery and tree setup, each aggregation stage has its result within D rounds, where D bounds all shortest hop distances. Each individual tree convergecast sends at most n−1 scalar messages on an n-vertex connected network. The schedule uses the known roster size to choose its horizons. [Proof walkthrough](#synchronous-bfs-diameter) · [Lynch lecture 2, slide 78](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/ff326c132144215d730d986494cc6ac6_MIT6_852JF09_lec02.pdf#page=78)

<a id="section-4-13"></a>

## 4.3 · Synchronous Bellman–Ford

On a reliable synchronous directed network, each process knows the weights of its incoming edges and the roster size n. Every edge carries one distance estimate per active round, including infinity. Each vertex retains its parent on ties. After n−1 rounds the final distances are shortest over all walks, and the recorded parents identify shortest directed paths from the root. Unreachable vertices retain infinity. The proof allows zero and fractional weights as well as arbitrary nonnegative reals. Total traffic is (n−1) × |E| physical messages. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-shortest-paths)

<a id="section-4-14"></a>

## 4.4 · Finding a fragment’s lightest outgoing edge

On reliable bidirectional links, each node starts the phase with its fragment label, parent, depth and incident edge weights. With a shared depth bound D, fragment roots have their minimum outgoing edge or an empty result by round D+1. Traffic is one label per directed edge and one report per nonroot. In a connected network an empty root result means the fragment spans the roster. With distinct edge weights, including nonnegative real weights, adding the choices of all fragments to the current certified forest is safe. A connected result is a minimum spanning tree. The phase proof covers selection and cut safety. Constructing the next fragments and analyzing the complete algorithm require further results. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-fragment-minimum)

<a id="section-4-15"></a>

## 4.4 · Joining fragments

The old parent links connect exactly the vertices with the same fragment label. Keeping those links and adding all edges chosen by the roots gives the joined graph. In a connected network, each proper fragment joins to at least one other entire fragment. In a nonterminal phase the minimum fragment size at least doubles. With distinct weights and certified old edges, the joined graph is acyclic. A connected result is a minimum spanning tree. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-fragment-join)

<a id="section-4-16"></a>

## 4.4 · Choosing the next fragment root

In a connected network with distinct edge weights, a phase with more than one old fragment gives each joined component exactly one edge selected by both of its endpoint fragments. Following selections strictly decreases the edge weight until the next fragment chooses the same edge in reverse. The higher-UID endpoint of that edge is the unique seed for a later rerooting broadcast. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-fragment-root)

<a id="section-4-17"></a>

## 4.4 · Notifying the endpoints

Processes learn their old child ports from the reports delivered during minimum-edge selection. The root's choice then moves down the old tree, one level per round. After D rounds for depth bound D, each selected source sends its choice to the destination. The joined ports and the local root seed can be read after that extra round. The stage sends at most n messages. The next tree is built in a later stage. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-endpoint-notifications)

<a id="section-4-18"></a>

## 4.4 · Rerooting the joined forest

Each seed starts a flood on the joined tree. A process records the first sender as its new parent, its root's label and its depth. The new forest is ready by n−1 rounds on n vertices. Each joined edge carries one message away from the new root. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-rerooting)

<a id="section-4-19"></a>

## 4.4 · Repeated synchronous MST phases

From singleton fragments, the phase iteration reaches a minimum spanning tree on a connected bidirectional network with distinct edge weights. Each nonterminal phase at least doubles the minimum fragment size, so the tree is ready within ⌊log₂ n⌋ phases. Over k scheduled phases, the three stages use at most 3nk rounds and k(|E| + 3n) messages, where |E| counts directed edges. The schedule observes when the forest is spanning. Process-local termination is a separate claim. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-iteration)

<a id="section-4-20"></a>

## 4.4 · Local synchronous MST termination

Once a spanning fragment completes its minimum-edge and notification phases, every process stops from its own clock, depth and latched report. Before its scheduled receipt, a leaf continues to wait. The terminal phase retains the verified minimum spanning tree and skips rerooting. On a connected network with distinct edge weights, all processes halt within k+1 phases, where k = ⌊log₂ n⌋. The run takes at most 3nk + 2n rounds and k(|E| + 3n) + |E| + 2n messages, where |E| counts directed edges. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-termination)

<a id="section-4-21"></a>

## 4.4 · Synchronous MST with permanent rejections

Each process keeps its rejected ports across fragment joins. A directed port can incur one test and rejection over the whole run, and at most one outgoing test from each process can be accepted per phase. On a connected network, the local notification decisions agree at each phase boundary. With distinct edge weights and k = ⌊log₂ n⌋ + 1, all processes halt with a minimum spanning tree within 5nk rounds and 2|E| + 5nk messages, where |E| counts directed edges. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-rejection)

<a id="section-4-22"></a>

## 4.4 · Equal-weight MSTs and leader election

With distinct vertex identifiers known at both ends of each edge, the synchronous MST algorithm can compare edges by their weight and then their sorted endpoint identifiers. The finished tree minimizes the sum of the original weights. Once a process halts, it declares itself leader if its parent pointer is empty and nonleader otherwise. The final root is unique, so this election needs no extra messages. A constant input weight specializes the construction to unweighted networks. [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) [Proof walkthrough](#synchronous-mst-election)

<a id="section-4-23"></a>

## 4.5 · Randomized maximal independent set

Each stage exchanges priorities, announces strict local winners, and announces withdrawals. The notices let surviving processes maintain the induced graph. For every sequence of priorities the chosen vertices are independent, and when all processes finish the chosen set is maximal. On a finite undirected loopless graph with n vertices, each draw is independent and uniform over max(1, n⁴) priorities. Each phase leaves at most three quarters of the directed live edges in expectation, including when draws can tie. The protocol finishes almost surely and uses at most 3(6⌈log₂ n⌉ + 5) rounds in expectation for n ≥ 1. [Progress proof](#synchronous-luby-mis-progress) [Luby’s paper](https://epubs.siam.org/doi/10.1137/0215074) [Proof walkthrough](#synchronous-luby-mis)

<a id="section-4-24"></a>

## 4.6 · Bibliographic notes

Lynch’s lectures connect flooding to BFS applications, shortest paths and minimum spanning trees. Luby’s paper gives the parallel maximal independent set algorithm behind the last section. [Lynch’s textbook](https://shop.elsevier.com/books/distributed-algorithms/lynch/978-1-55860-348-6) · [Lynch lecture 2](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec02/) · [Lynch lecture 3](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec03/) · [Luby’s paper](https://epubs.siam.org/doi/10.1137/0215074)

<a id="section-4-25"></a>

## 4.7 · Exercises

Standalone exercises remain deferred. The sections above give the scope and executable checks for the core results.

<a id="synchronous-floodmax"></a>

## §4.1 · How does the largest identifier win in a directed network?

A maximum estimate moves along directed edges. When a sender stops repeating an unchanged value, each outgoing neighbor has already seen that value or a larger one.

#### protocol

Each node initializes its estimate to its own UID, then takes the largest value it has seen. Optimized mode sends an estimate only when newly learned.

[Lean source](../DistributedAlgorithms/FloodMax.lean#L75)

```lean
/-- Shared synchronous protocol for FloodMax (`optimized = false`) and
OptFloodMax (`optimized = true`). At `deadline = 0`, nodes initialize directly to
`Status.leader` as the boundary singleton extension. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (deadline : Nat)
    (optimized : Bool) : Synchronous.Protocol n Nat State Nat where
  edge := edge
  init := fun _ u =>
    { uid := u
      estimate := u
      fresh := true
      rounds := 0
      status := if deadline = 0 then Status.leader else Status.unknown }
  send := fun _ s _ =>
    if s.rounds < deadline then
      if !optimized || s.fresh then some s.estimate else none
    else
      none
  update := fun _ s inbox =>
    let nextEst := max s.estimate (inboxMax inbox)
    let nextRounds := s.rounds + 1
    let nextStatus :=
      if nextRounds < deadline then
        Status.unknown
      else if nextRounds = deadline then
        if nextEst = s.uid then Status.leader else Status.nonleader
      else
        s.status
    { uid := s.uid
      estimate := nextEst
      fresh := if s.estimate < nextEst then true else false
      rounds := nextRounds
      status := nextStatus }
```

#### election_correct

A common bound on directed hop distances and distinct UIDs force all nodes to see the same maximum by the deadline. The maximum UID holder alone reports leader.

[Lean source](../DistributedAlgorithms/FloodMax.lean#L545)

```lean
/-- Unique leader election for both FloodMax (`optimized = false`) and OptFloodMax
(`optimized = true`).

Mathematical hypotheses:
- `hne`: the network is nonempty (`Fin n` contains at least one vertex).
- `hdiam`: the directed graph has all-pairs directed diameter at most `deadline`, i.e., for
  every ordered pair `(u, v)`, there is a directed walk from `u` to `v` of at most `deadline`
  hops (at `deadline = 0`, this forces the network to be a singleton).
- `hinj`: initial node UIDs are globally unique (the assignment `input` is injective).

Conclusion:
There exists a unique elected `winner` holding the maximum UID, and at every round
`t ≥ deadline`, `winner` has `Status.leader` while every other node has `Status.nonleader`. -/
theorem election_correct {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat)
    (hne : Nonempty (Fin n))
    (hdiam : ∀ u v : Fin n, Synchronous.Walk edge (fun x => x == u) deadline v)
    (hinj : Function.Injective input) :
    ∃ winner : Fin n,
      (∀ u : Fin n, input u ≤ input winner) ∧
      ∀ t, deadline ≤ t → ∀ v : Fin n,
        (Synchronous.run (protocol edge deadline optimized) input t v).status =
          if v = winner then Status.leader else Status.nonleader := by
  rcases exists_max_fin hne input with ⟨winner, hmax⟩
  exact ⟨winner, hmax,
    election_correct_of_max edge deadline optimized input winner hmax hinj (hdiam winner)⟩
```

#### basic_messages

One actual transmission uses each directed edge in every round before the deadline. The prefix count saturates at the deadline.

[Lean source](../DistributedAlgorithms/FloodMax.lean#L677)

```lean
/-- Exact prefix message traffic for basic FloodMax (`optimized = false`):
for every horizon `t` and every directed graph `edge` and initial assignment `input`,
exactly `min t deadline * directedEdgeCount edge` messages are actually delivered during
the first `t` rounds (one per directed edge before `deadline`, and none thereafter). -/
theorem basic_messages {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (input : Fin n → Nat) (t : Nat) :
    Synchronous.messages (protocol edge deadline false) input t =
      min t deadline * directedEdgeCount edge := by
  induction t with
  | zero =>
    simp only [Synchronous.messages, Nat.min_eq_left (Nat.zero_le deadline), Nat.zero_mul]
  | succ t ih =>
    change Synchronous.messages (protocol edge deadline false) input t +
        Synchronous.roundMessages (protocol edge deadline false)
          (Synchronous.run (protocol edge deadline false) input t) =
      min (t + 1) deadline * directedEdgeCount edge
    rw [ih]
    by_cases ht : t < deadline
    · rw [roundMessages_basic_before_deadline edge deadline input ht,
          Nat.min_eq_left (Nat.le_of_lt ht),
          Nat.min_eq_left ht,
          Nat.succ_mul]
    · have hge : deadline ≤ t := by omega
      rw [roundMessages_eq_zero_after_deadline edge deadline false input hge,
          Nat.min_eq_right hge,
          Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ t)),
          Nat.add_zero]
```

#### optimized_messages_bound

The send rule suppresses unchanged estimates while keeping the same deadline and upper bound on actual directed transmissions.

[Lean source](../DistributedAlgorithms/FloodMax.lean#L731)

```lean
/-- Prefix message traffic upper bound for OptFloodMax (`optimized = true`):
for every horizon `t`, directed graph `edge`, and initial UID assignment `input`,
at most `min t deadline * directedEdgeCount edge` messages are actually delivered during
the first `t` rounds, with non-edges and rounds at or after `deadline` contributing zero
deliveries. -/
theorem optimized_messages_bound {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (input : Fin n → Nat) (t : Nat) :
    Synchronous.messages (protocol edge deadline true) input t ≤
      min t deadline * directedEdgeCount edge :=
  messages_le edge deadline true input t
```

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

<a id="synchronous-tree-convergecast"></a>

## §4.2.3 · How does the root know every reachable process has reported?

A leaf can report immediately. A parent stores arrivals while it waits for its other registered children. Follow how exact subtree coverage combines with the one-hop depth difference to give the root a persistent completion result.

#### protocol

Each marked process contributes its own tag and stores one report from each registered child. After all reports arrive it holds a result and sends it to its parent in the following round.

[Lean source](../DistributedAlgorithms/TreeConvergecast.lean#L83)

```lean
/-- One-shot synchronous convergecast protocol over pre-registered parent/child ports.
Notice `D` does not appear anywhere in the protocol. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n (Setup n) (State n) (Contributors n) where
  edge := edge
  init := fun v setup =>
    { marked := setup.marked
      parent := setup.parent
      children := setup.children
      received := fun _ => none
      result :=
        if setup.marked && allChildrenReceived setup.children (fun _ => none) then
          some (buildAggregate v setup.children (fun _ => none))
        else
          none
      sent := false }
  send := fun _ s dst =>
    if !s.sent && (s.parent == some dst) then s.result else none
  update := fun v s inbox =>
    let rec' := latchReceived s inbox
    { marked := s.marked
      parent := s.parent
      children := s.children
      received := rec'
      result := nextResult v s rec'
      sent := nextSent s }
```

#### ready_agg_iff_inSubtree

At any boundary a ready result contains exactly the tags in that process’s subtree. The result persists when the process spends its send.

[Lean source](../DistributedAlgorithms/TreeConvergecast.lean#L733)

```lean
/-- Exact subtree characterization for any ready node at any round `t`. -/
theorem ready_agg_iff_inSubtree {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (t : Nat) (u : Fin n) (agg : Contributors n)
    (hres : (config e r D t u).result = some agg) (x : Fin n) :
    agg x = true ↔ InSubtree e r D u x :=
  ⟨ready_agg_sound e r D t u agg hres x,
   fun hsub => ready_agg_complete e r D t hsub agg hres⟩
```

#### root_convergecast_complete

At every boundary from D onward, the root has a result whose tags are precisely the reachable vertices. D bounds shortest tree depth and does not appear in the local send rule.

[Lean source](../DistributedAlgorithms/TreeConvergecast.lean#L915)

```lean
/-- Main end-to-end root convergecast theorem: for every `t ≥ D`, the root holds a persistent
observable aggregate containing precisely the reachable vertices. -/
theorem root_convergecast_complete {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (cover : BFS.CoversReachable e r D) (ht : D ≤ t) :
    ∃ agg, (config e r D t r).result = some agg ∧
      ∀ x : Fin n, agg x = true ↔ Reachable e r x := by
  have hready := root_ready_from_D e r D t symm ht
  cases hres : (config e r D t r).result with
  | none => simp [isReady, hres] at hready
  | some agg =>
    exact ⟨agg, rfl, root_result_iff_reachable e r D symm cover t agg hres⟩
```

#### messages_from_D

From boundary D, the prefix count of actual upward deliveries is R−1 for R reachable vertices. The count excludes BFS and registration.

[Lean source](../DistributedAlgorithms/TreeConvergecast.lean#L1194)

```lean
/-- Exact total traffic: by boundary `D` and at every later boundary `t ≥ D`,
the convergecast has performed precisely `R - 1` actual deliveries. -/
theorem messages_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (cover : BFS.CoversReachable e r D) (ht : D ≤ t) :
    messages (protocol e) (setupInput e r D) t = TreeBroadcast.reachableCount e r - 1 := by
  rw [messages_eq_spent e r D symm t]
  rw [occupied_congr (allPairs n) (fun uv => spent_eq_childPort_from_D e r D t symm ht uv.1 uv.2)]
  rw [occupied_swap (TreeBroadcast.childPort e r D)]
  have hEdges :
      occupied (allPairs n) (fun uv => TreeBroadcast.childPort e r D uv.1 uv.2) =
        BFS.edgesFrom (TreeBroadcast.childPort e r D) (fun _ => true) := by
    unfold BFS.edgesFrom
    apply occupied_congr
    rintro ⟨u, v⟩
    simp
  rw [hEdges]
  exact TreeBroadcast.cached_edges_count e r D symm cover
```

#### quiet_from_D

There are no actual deliveries in rounds starting at or after D.

[Lean source](../DistributedAlgorithms/TreeConvergecast.lean#L1228)

```lean
/-- Every round starting at or after `D` incurs zero messages. -/
theorem quiet_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (ht : D ≤ t) :
    roundMessages (protocol e) (config e r D t) = 0 := by
  unfold roundMessages
  rw [occupied_congr (allPairs n) (fun uv => by
    rw [delivery_quiet_from_D e r D t symm ht uv.1 uv.2])]
  exact occupied_false (allPairs n)
```

<a id="synchronous-bfs-completion"></a>

## §4.2.3 · When does the root finish if the search starts at round zero?

Follow a shared graph through the search, child registration and return phases. A common depth bound determines when each process changes phases.

#### protocol

Each process uses its own clock and inbox. The search runs for D+1 rounds, followed by one registration round and the return phase.

[Lean source](../DistributedAlgorithms/BFSCompletion.lean#L84)

```lean
/-- Single synchronous protocol composing BFS, reverse registration, and convergecast
under a uniform local round clock and common given horizon `D`. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D : Nat) :
    Protocol n Unit (State n) (Message n) where
  edge := edge
  init := fun v _ =>
    { clock := 0
      bfs := (BFS.protocol edge root).init v ()
      reg := (TreeBroadcast.registration edge).init v none
      conv := (TreeConvergecast.protocol edge).init v (idleSetup n) }
  send := fun v s dst =>
    if s.clock ≤ D then
      ((BFS.protocol edge root).send v s.bfs dst).map (fun _ => Message.search)
    else if s.clock = D + 1 then
      ((TreeBroadcast.registration edge).send v s.reg dst).map (fun _ => Message.registration)
    else
      ((TreeConvergecast.protocol edge).send v s.conv dst).map Message.report
  update := advance edge root D
```

#### root_report_iff_reachable

A result at the root contains a tag exactly when the corresponding vertex is reachable. The symmetry assumption ensures the selected parent links can carry replies.

[Lean source](../DistributedAlgorithms/BFSCompletion.lean#L441)

```lean
/-- Any report observed at the root at any boundary `t` contains precisely the reachable tags. -/
theorem root_report_iff_reachable {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (agg : TreeConvergecast.Contributors n)
    (h : report (config e r D t r) = some agg) :
    ∀ x : Fin n, agg x = true ↔ TreeConvergecast.Reachable e r x := by
  let t' := max t (2 * D + 2)
  have hpers : report (config e r D t' r) = some agg :=
    report_persistent e r D (Nat.le_max_left t (2 * D + 2)) r agg h
  obtain ⟨agg', hres', hiff'⟩ :=
    root_complete e r D t' symm cover (Nat.le_max_right t (2 * D + 2))
  rw [hpers] at hres'
  cases hres'
  exact hiff'
```

#### root_complete_persistent

Once the depth bound covers the reachable component, the root has its report by boundary 2D+2. Its contents persist at every later boundary.

[Lean source](../DistributedAlgorithms/BFSCompletion.lean#L456)

```lean
/-- Completeness and persistence combined: at boundary `2 * D + 2` (including `D = 0`), the root
produces a report of exactly the reachable tags, and that same report persists thereafter. -/
theorem root_complete_persistent {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) :
    ∃ agg, (∀ t, 2 * D + 2 ≤ t → report (config e r D t r) = some agg) ∧
      ∀ x : Fin n, agg x = true ↔ TreeConvergecast.Reachable e r x := by
  obtain ⟨agg, hres, hiff⟩ := root_complete e r D (2 * D + 2) symm cover (Nat.le_refl _)
  exact ⟨agg, fun t ht => report_persistent e r D ht r agg hres, hiff⟩
```

#### messages_total

The actual trace sends once on each directed edge with a reachable tail, plus one registration and one upward report per reachable nonroot.

[Lean source](../DistributedAlgorithms/BFSCompletion.lean#L565)

```lean
/-- Under `CoversReachable e r D` and symmetric links, total actual messages at all
`t ≥ 2 * D + 2` (including `D = 0`) equal reachable directed edges plus twice
`(reachable vertices - 1)`. -/
theorem messages_total {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (ht : 2 * D + 2 ≤ t) :
    messages (protocol e r D) (fun _ => ()) t =
      BFS.reachableEdges e r + 2 * (TreeBroadcast.reachableCount e r - 1) := by
  have hge : D + 2 ≤ t := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
  have hk : D ≤ k := by omega
  rw [messages_phase_decomp_of_cover e r D k cover,
    BFS.messages_eq_reachable_edges e r D (D + 1) cover (Nat.le_refl _),
    TreeBroadcast.registration_messages e r D symm cover,
    TreeConvergecast.messages_from_D e r D k symm cover hk]
  omega
```

<a id="synchronous-bfs-termination"></a>

## §4.2.3 · How can the root detect that BFS has finished?

On reliable bidirectional links, processes reply to searches and report up their chosen parent links. The same protocol runs with any depth.

#### protocol

Processes repeat three local phases from startup. They know their outgoing ports and use the inbox to learn which neighbors chose them as parent.

[Lean source](../DistributedAlgorithms/BFSTermination.lean#L172)

```lean
/-- The single synchronous protocol running from time zero. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Protocol n (Fin n → Bool) (State n) Message where
  edge := edge
  init := initState root
  send := sendMsg
  update := updateState root
```

#### bfs_projection_runTerm

Every three physical rounds produce one step of the basic BFS execution. Reply and report rounds preserve the search state.

[Lean source](../DistributedAlgorithms/BFSTermination.lean#L538)

```lean
theorem bfs_projection_runTerm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (runTerm edge root (3 * k) v).bfs = bfsRun edge root k v := by
  rw [← macroRun_eq_runTerm]
  exact bfs_projection edge root k v
```

#### safety_all_reachable_done

When the root is done, every reachable process has been discovered, sent its search, and completed its own reply and child-report obligations.

[Lean source](../DistributedAlgorithms/BFSTermination.lean#L1102)

```lean
/-- Safety at any physical round `t`: once the root latches `done`, every reachable vertex
is `done`, marked, and spent. -/
theorem safety_all_reachable_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (hroot : (runTerm edge root t root).done = true)
    (v : Fin n) (hreach : ∃ j, Walk edge (fun x => x == root) j v) :
    (runTerm edge root t v).done = true ∧
      (runTerm edge root t v).bfs.marked = true ∧
      spent (runTerm edge root t v).bfs = true := by
  rw [done_runTerm_eq_macroRun] at hroot
  have hsafe := safety_all_reachable_done_boundary edge root (t / 3) hroot v hreach
  have hdone : (runTerm edge root t v).done = true := by
    rw [done_runTerm_eq_macroRun]
    exact hsafe.1
  let k := t / 3
  have hcases : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by omega
  have hsp : spent (runTerm edge root t v).bfs = true := by
    rcases hcases with h | h | h
    · rw [h, ← macroRun_eq_runTerm, bfs_projection]
      exact hsafe.2.2.1
    · rw [h, ← afterSearch_eq_runTerm, bfs_afterSearch]
      exact bfs_spent_mono edge root v (Nat.le_succ k) hsafe.2.2.1
    · rw [h, ← afterReply_eq_runTerm, bfs_afterReply]
      exact bfs_spent_mono edge root v (Nat.le_succ k) hsafe.2.2.1
  exact ⟨hdone, bfs_spent_marked hsp, hsp⟩
```

#### liveness_bound

On reliable bidirectional links, every reachable vertex within D hops suffices for the root to be done by round 3(2D+1). D appears in the proof and the executable uses local port information.

[Lean source](../DistributedAlgorithms/BFSTermination.lean#L1219)

```lean
/-- Explicit physical-round liveness bound: on any symmetric graph covered within `D`
hops, the root is `done` at every physical round `t ≥ 3 * (2 * D + 1)`. -/
theorem liveness_bound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (t : Nat) (ht : 3 * (2 * D + 1) ≤ t) :
    (runTerm edge root t root).done = true := by
  rw [done_runTerm_eq_macroRun]
  exact liveness_boundary edge root D hsym hcov (t / 3) (by omega)
```

#### messages_eq_after_bound

With reverse links, each search receives a reply and each reachable nonroot sends one report to its parent. The total is 2Eᵣ + R−1, counting directed edges with reachable tails and reachable vertices respectively.

[Lean source](../DistributedAlgorithms/BFSTermination.lean#L1727)

```lean
/-- Exact eventual message complexity for every physical round `t ≥ 3 * (2 * D + 1)`. -/
theorem messages_eq_after_bound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (t : Nat) (ht : 3 * (2 * D + 1) ≤ t) :
    messages (protocol edge root) edge t =
      2 * BFS.reachableEdges edge root + reachableNonroots edge root := by
  have hlo : messages (protocol edge root) edge (3 * (2 * D + 1)) ≤
      messages (protocol edge root) edge t :=
    messages_mono edge root ht
  have hhi : messages (protocol edge root) edge t ≤
      messages (protocol edge root) edge (3 * (t + 2 * D + 1)) :=
    messages_mono edge root (by omega)
  rw [messages_boundary_eq_total edge root D hsym hcov (2 * D + 1) (Nat.le_refl _)] at hlo
  rw [messages_boundary_eq_total edge root D hsym hcov (t + 2 * D + 1) (by omega)] at hhi
  omega
```

<a id="synchronous-bfs-piggyback"></a>

## §4.2.3 · How can one BFS search carry a broadcast?

A vertex records the payload from the incoming port it chooses as its BFS parent.

#### protocol

The root starts with its own input. Each search carries the sender’s stored value. A process receives its value on the same incoming port it chooses as its first BFS parent.

[Lean source](../DistributedAlgorithms/BFSPiggyback.lean#L21)

```lean
/-- Single-shot synchronous BFS that piggybacks `input root` on the sole search
channel. The root starts in the BFS frontier with its own input; nonroot inputs
are ignored. Local updates delegate control and parent tie-breaking to
`BFS.protocol.update` on the payload-erased inbox and record the original slot
at the chosen parent on first reception. -/
def protocol {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Synchronous.Protocol n Payload (State n Payload) Payload where
  edge := edge
  init := fun v input =>
    { bfs := (BFS.protocol edge root).init v ()
      payload := if v == root then some input else none }
  send := fun _ s _ => if s.bfs.active then s.payload else none
  update := fun v s inbox =>
    let bfs' := (BFS.protocol edge root).update v s.bfs (eraseInbox inbox)
    let payload' :=
      if !s.bfs.marked && bfs'.marked then
        match bfs'.parent with
        | some u => inbox u
        | none => s.payload
      else s.payload
    { bfs := bfs', payload := payload' }
```

#### run_projection

At each round boundary the search state agrees with the original BFS execution. A marked vertex stores the root’s payload. An unmarked vertex has no value.

[Lean source](../DistributedAlgorithms/BFSPiggyback.lean#L97)

```lean
/-- At every round boundary, the embedded BFS state matches a plain BFS run and
a vertex holds `some (input root)` iff plain BFS has marked it (otherwise
`none`). -/
theorem run_projection {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) input t v).bfs =
      run (BFS.protocol edge root) (fun _ => ()) t v ∧
    (run (protocol edge root) input t v).payload =
      if (run (BFS.protocol edge root) (fun _ => ()) t v).marked
      then some (input root)
      else none := by
  induction t generalizing v with
  | zero =>
    constructor
    · rfl
    · simp only [run_zero, protocol, BFS.protocol]
      by_cases hv : v = root
      · subst v
        rfl
      · have h : (v == root) = false := by simp [hv]
        simp [h]
  | succ t ih =>
    let s := run (protocol edge root) input t
    let b := run (BFS.protocol edge root) (fun _ => ()) t
    let inbox := fun u => delivery (protocol edge root) s u v
    let bfsInbox := fun u => delivery (BFS.protocol edge root) b u v
    have hdel : ∀ u, inbox u = (bfsInbox u).map (fun _ => input root) := fun u =>
      delivery_of_proj edge root (input root) s b ih (fun w => BFS.active_marked edge root w t) u v
    have herase : eraseInbox inbox = bfsInbox := by
      have hin : inbox = fun u => (bfsInbox u).map (fun _ => input root) := funext hdel
      rw [hin]
      exact eraseInbox_map (input root) bfsInbox
    have hbfs : (run (protocol edge root) input (t + 1) v).bfs =
        run (BFS.protocol edge root) (fun _ => ()) (t + 1) v := by
      change (BFS.protocol edge root).update v (s v).bfs (eraseInbox inbox) =
        (BFS.protocol edge root).update v (b v) bfsInbox
      rw [(ih v).1, herase]
    refine ⟨hbfs, ?_⟩
    change (if !(s v).bfs.marked &&
          ((BFS.protocol edge root).update v (s v).bfs (eraseInbox inbox)).marked then
        match ((BFS.protocol edge root).update v (s v).bfs (eraseInbox inbox)).parent with
        | some u => inbox u
        | none => (s v).payload
      else (s v).payload) =
      if ((BFS.protocol edge root).update v (b v) bfsInbox).marked
      then some (input root) else none
    rw [(ih v).1, (ih v).2, herase]
    exact step_payload edge root v (input root) (b v) inbox bfsInbox hdel
```

#### payload_iff_walk

A vertex holds the root’s payload exactly when a directed walk from the root can reach it by that boundary.

[Lean source](../DistributedAlgorithms/BFSPiggyback.lean#L162)

```lean
/-- At any round boundary `t`, a vertex holds `some (input root)` iff there is
a directed walk from `root` of length at most `t`. -/
theorem payload_iff_walk {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) input t v).payload = some (input root) ↔
      Walk edge (fun u => u == root) t v := by
  rw [(run_projection edge root input t v).2, ← BFS.marked_iff_walk edge root t v]
  cases (run (BFS.protocol edge root) (fun _ => ()) t v).marked <;> simp
```

#### messages_eq_bfs

The payload fills the existing BFS message slots. The number of actual messages agrees for every finite prefix.

[Lean source](../DistributedAlgorithms/BFSPiggyback.lean#L185)

```lean
/-- Piggybacking the payload adds zero messages on any finite prefix of the run. -/
theorem messages_eq_bfs {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) :
    messages (protocol edge root) input t =
      messages (BFS.protocol edge root) (fun _ => ()) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [messages, messages, ih, roundMessages_eq_bfs]
```

#### messages_eq_reachable_edges

By one round after all reachable processes receive the payload, every directed edge with a reachable tail has carried one message.

[Lean source](../DistributedAlgorithms/BFSPiggyback.lean#L212)

```lean
/-- From round `D + 1` onward after a reachability cover `D`, cumulative
message traffic equals the exact count of directed edges out of reachable
vertices. -/
theorem messages_eq_reachable_edges {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (D t : Nat) (cover : BFS.CoversReachable edge root D) (ht : D + 1 ≤ t) :
    messages (protocol edge root) input t = BFS.reachableEdges edge root :=
  (messages_eq_bfs edge root input t).trans
    (BFS.messages_eq_reachable_edges edge root D t cover ht)
```

<a id="synchronous-bfs-all-roots"></a>

## §4.2.3 · How can every process start BFS in the same execution?

Every process starts its own search. Tags distinguish the searches when several share a physical message.

#### protocol

Each process advances one BFS component for each root tag. It sends one bundle when any of its components is active.

[Lean source](../DistributedAlgorithms/BFSAllRoots.lean#L36)

```lean
/-- Simultaneous tagged BFS from every root in one synchronous protocol.
Each node updates every root's BFS component using only the unpacked local inbox
and its old state, increments its local clock, and persistently records discovery
distances (0 for its own tag, `clock + 1` upon first marking). -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n Unit (State n) (Bundle n) where
  edge := edge
  init := fun v _ =>
    { bfs := fun r => (BFS.protocol edge r).init v ()
      clock := 0
      dist := fun r => if v == r then some 0 else none }
  send := fun _ s _ => sendBundle s
  update := fun v s inbox =>
    let nextBfs : Fin n → BFS.State n :=
      fun r => (BFS.protocol edge r).update v (s.bfs r) (unpack inbox r)
    { bfs := nextBfs
      clock := s.clock + 1
      dist := fun r =>
        match s.dist r with
        | some d => some d
        | none => if (nextBfs r).marked then some (s.clock + 1) else none }
```

#### run_bfs_eq

Unpacking one tag’s messages leaves exactly the inbox of the corresponding single-root search.

[Lean source](../DistributedAlgorithms/BFSAllRoots.lean#L98)

```lean
/-- Execution projection: at every round `t`, node `v`'s `r`-component equals
the state of `BFS.protocol edge r` at round `t`. -/
theorem run_bfs_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (v r : Fin n) :
    (run (protocol edge) (fun _ => ()) t v).bfs r =
      run (BFS.protocol edge r) (fun _ => ()) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [run_succ, round]
    rw [step_bfs_eq]
    have hfun : (fun u => (run (protocol edge) (fun _ => ()) t u).bfs r) =
        run (BFS.protocol edge r) (fun _ => ()) t := by
      funext u
      exact ih u
    rw [hfun]
```

#### distanceAt_eq_some_iff

A receiver stores the boundary when it first sees a tag. A directed walk of that length exists, and every shorter walk is ruled out.

[Lean source](../DistributedAlgorithms/BFSAllRoots.lean#L287)

```lean
/-- Exact shortest directed distance: `distanceAt edge t u root = some k` iff `k ≤ t`,
there is a directed walk of at most `k` hops from `root` to `u`, and no shorter walk exists. -/
theorem distanceAt_eq_some_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n) (k : Nat) :
    distanceAt edge t u root = some k ↔
      k ≤ t ∧
        Walk edge (fun x => x == root) k u ∧
        ∀ j, j < k → ¬ Walk edge (fun x => x == root) j u := by
  rw [distanceAt_eq_some_iff_first_marked, BFS.first_marked_iff]
```

#### distanceAt_isSome_at_cover

Once the cover includes all reachable distances from a root, its distance entry is present exactly where a walk from that root exists.

[Lean source](../DistributedAlgorithms/BFSAllRoots.lean#L314)

```lean
/-- At a cover, a receiver has a distance for exactly the roots that can
reach it. The cover is a proof assumption and is not an input to the search. -/
theorem distanceAt_isSome_at_cover {n : Nat} (edge : Fin n → Fin n → Bool)
    (D : Nat) (u root : Fin n) (cover : BFS.CoversReachable edge root D) :
    (distanceAt edge D u root).isSome = true ↔
      ∃ k, Walk edge (fun x => x == root) k u := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, ((distanceAt_eq_some_iff edge D u root k).mp hk).2.1⟩
  · intro reachable
    cases h : distanceAt edge D u root with
    | some k => exact ⟨k, rfl⟩
    | none =>
      have marked := (BFS.marked_iff_walk edge root D u).mpr (cover u reachable)
      have unmarked := (distanceAt_eq_none_iff edge D u root).mp h
      rw [marked] at unmarked
      contradiction
```

#### messages_le_cover_mul_edges

If D covers every reachable distance, the run uses at most (D+1) times the number of directed edges in physical bundles. This count measures messages, with no bound here on the number of bits per bundle.

[Lean source](../DistributedAlgorithms/BFSAllRoots.lean#L468)

```lean
/-- Cumulative message bound: when `D` covers all reachable vertices from every root,
the total number of bundled transmissions over any horizon `t` is at most
`(D + 1)` times the number of directed edges. -/
theorem messages_le_cover_mul_edges {n : Nat} (edge : Fin n → Fin n → Bool)
    (D t : Nat) (cover : ∀ r : Fin n, BFS.CoversReachable edge r D) :
    messages (protocol edge) (fun _ => ()) t ≤
      (D + 1) * BFS.edgesFrom edge (fun _ => true) := by
  by_cases h : D + 1 ≤ t
  · rw [messages_eq_after_cover edge D t cover h]
    exact messages_le_rounds_mul_edges edge (D + 1)
  · have hle : t ≤ D + 1 := by omega
    exact Nat.le_trans (messages_le_rounds_mul_edges edge t)
      (Nat.mul_le_mul_right _ hle)
```

<a id="synchronous-bfs-election"></a>

## §4.2.3 · How does tagged BFS elect a leader without a diameter bound?

Each source sends its UID with its search. A process can decide when every tag in the known roster has arrived.

#### protocol

A process supplies only its own UID. Every physical send bundles the active per-root searches on that link.

[Lean source](../DistributedAlgorithms/BFSElection.lean#L53)

```lean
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
```

#### payloadAt_eq_some_iff_walk

A received tag carries the UID its root supplied. Its entry is present at a boundary exactly when a directed walk of at most that many hops reaches the receiver.

[Lean source](../DistributedAlgorithms/BFSElection.lean#L173)

```lean
/-- At round `t`, vertex `v` holds `some (uid r)` for root `r` iff there is a
directed walk from `r` to `v` of length at most `t`. -/
theorem payloadAt_eq_some_iff_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (uid : Fin n → Nat) (t : Nat) (v r : Fin n) :
    payloadAt edge uid t v r = some (uid r) ↔
      Walk edge (fun u => u == r) t v := by
  simp only [payloadAt, run_comp_eq]
  exact BFSPiggyback.payload_iff_walk edge r uid t v
```

#### decisionAt_isSome_iff_all_walks

The known roster lets a receiver check whether every root has reached it. Readiness depends on the local table.

[Lean source](../DistributedAlgorithms/BFSElection.lean#L191)

```lean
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
```

#### election_correct

With distinct UIDs, a common bound D on directed hop distances guarantees that by round D the maximum UID has announced leader and all other processes have announced nonleader.

[Lean source](../DistributedAlgorithms/BFSElection.lean#L313)

```lean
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
```

#### decision_persistent

Each complete UID table remains complete and gives the same decision at every later boundary.

[Lean source](../DistributedAlgorithms/BFSElection.lean#L296)

```lean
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
```

#### messages_eq_allRoots

Adding UID payloads preserves the number of physical messages at every prefix. This equality counts bundles and leaves their bit size open.

[Lean source](../DistributedAlgorithms/BFSElection.lean#L410)

```lean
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
```

<a id="synchronous-bfs-diameter"></a>

## §4.2.3 · How do two convergecasts compute a network’s diameter?

Each BFS root first learns the greatest depth in its own tree. A collector then gathers the maximum of those heights.

#### maxProtocol

Start with the local input. Wait until each registered child has sent a report, then take the maximum of those reports and the local input. Freeze that result and send it once to the parent.

[Lean source](../DistributedAlgorithms/BFSDiameter.lean#L227)

```lean
/-- One-shot synchronous scalar max convergecast over pre-registered parent/child ports. -/
def maxProtocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n (MaxSetup n) (MaxState n) Nat where
  edge := edge
  init := fun _ setup =>
    { marked := setup.marked
      parent := setup.parent
      children := setup.children
      own := setup.own
      received := fun _ => none
      result :=
        if setup.marked && maxAllChildrenReceived setup.children (fun _ => none) then
          some (buildMax setup.own setup.children (fun _ => none))
        else
          none
      sent := false }
  send := fun _ s dst =>
    if !s.sent && (s.parent == some dst) then s.result else none
  update := fun _ s inbox =>
    let rec' := maxLatchReceived s inbox
    { marked := s.marked
      parent := s.parent
      children := s.children
      own := s.own
      received := rec'
      result := maxNextResult s rec'
      sent := maxNextSent s }
```

#### heightAt_complete

The input at each vertex is its observed BFS depth from this root. The root receives their maximum, and some reachable vertex attains that depth.

[Lean source](../DistributedAlgorithms/BFSDiameter.lean#L627)

```lean
/-- Stage 1 completeness and stability: for every `t ≥ D`, `root` persistently holds its
exact graph height. -/
theorem heightAt_complete {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat)
    (symm : ∀ a b, edge a b = edge b a) (cover : BFS.CoversReachable edge root D) (ht : D ≤ t) :
    ∃ h, heightAt edge root D t = some h ∧ IsRootHeight edge root h := by
  obtain ⟨agg, hagg, _⟩ := TreeConvergecast.root_convergecast_complete edge root D t symm cover ht
  have hres : heightAt edge root D t = some (foldMax (depthValue edge root D) agg) := by
    rw [heightAt_eq_map, hagg]
    rfl
  exact ⟨foldMax (depthValue edge root D) agg, hres,
    heightAt_sound edge root D t symm cover _ hres⟩
```

#### diameter_end_to_end

Every vertex contributes its completed root height to the collector’s tree. The collector reports an attained maximum over all pairs’ shortest distances. The bound for each individual convergecast counts actual scalar deliveries.

[Lean source](../DistributedAlgorithms/BFSDiameter.lean#L896)

```lean
/-- End-to-end horizon-parameterized correctness theorem:
1. Every vertex completes Stage 1 with its exact root height and supplies that completed
   output to Stage 2.
2. For all `t ≥ D`, Stage 2 stably outputs the exact graph diameter.
3. The scalar traffic in either convergecast is bounded by the number of reachable nonroots
   in its tree. -/
theorem diameter_end_to_end {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) (conn : Connected edge)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D) :
    (∀ v : Fin n, ∃ h,
        heightAt edge v D D = some h ∧
        IsRootHeight edge v h ∧
        diameterSetup edge collector D v =
          maxSetupOf (TreeConvergecast.setupInput edge collector D v) h) ∧
    (∃ diam,
        (∀ t', D ≤ t' → diameterAt edge collector D t' = some diam) ∧
        IsDiameter edge diam) ∧
    (∀ r : Fin n, messages (maxProtocol edge) (heightSetup edge r D) D ≤
        TreeBroadcast.reachableCount edge r - 1) ∧
    messages (maxProtocol edge) (diameterSetup edge collector D) t ≤
      TreeBroadcast.reachableCount edge collector - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨h, hh, hsetup⟩ := stage1_completed_for_stage2 edge collector D symm v
    exact ⟨h, hh, heightAt_sound edge v D D symm (cover v) h hh, hsetup⟩
  · obtain ⟨diam, hdiam, his⟩ := diameterAt_complete edge collector D D symm conn cover (Nat.le_refl D)
    refine ⟨diam, ?_, his⟩
    intro t' ht'
    exact diameterAt_persistent edge collector D symm ht' diam hdiam
  · intro r
    exact height_messages_le edge r D D symm (cover r)
  · exact diameter_messages_le edge collector D t symm (cover collector)
```

#### scheduledDiameter_correct

With n vertices, n−1 rounds cover discovery and bound each aggregation stage. The schedule also uses the existing reverse registration round. It requires the known roster size and bidirectional links.

[Lean source](../DistributedAlgorithms/BFSDiameter.lean#L991)

```lean
theorem scheduledDiameter_correct {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (symm : ∀ a b, edge a b = edge b a) (conn : Connected edge) :
    ∃ diam, scheduledDiameter edge collector = some diam ∧ IsDiameter edge diam :=
  diameterAt_complete edge collector (rosterHorizon n) (rosterHorizon n) symm conn
    (coversReachable_rosterHorizon edge) (Nat.le_refl _)
```

<a id="synchronous-directed-bfs-registration"></a>

## §4.2.2 · How can a BFS child reply without a reverse link?

A process advertises its parent in a tagged one-shot flood. Each sender reads its own accept or reject from the parent choices of its outgoing neighbors.

#### protocol

Each process relays the search once. When it joins the tree, it also starts one tagged flood announcing its own parent. A directed link carries one bundle with the active search and notices.

[Lean source](../DistributedAlgorithms/BFSDirectedRegistration.lean#L106)

```lean
/-- Synchronous directed BFS with bundled one-shot return-notice flooding for child registration.
Consumes only local identity, local state, and local inbox; no diameter bound or global table is supplied. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Protocol n Unit (State n) (Message n) where
  edge := edge
  init := fun v _ =>
    { bfs := (BFS.protocol edge root).init v ()
      notices := fun w => if w == v && v == root then .active none else .unknown }
  send := fun _ s _ => outgoingMessage s
  update := fun v s inbox =>
    let nextBfs := (BFS.protocol edge root).update v s.bfs (searchInbox inbox)
    { bfs := nextBfs
      notices := fun w => updateNotice v s nextBfs inbox w }
```

#### reply_sound

A returned notice gives the current, persistent BFS parent of the outgoing neighbor. A receiver can recognize acceptance even when the reply went through other vertices.

[Lean source](../DistributedAlgorithms/BFSDirectedRegistration.lean#L564)

```lean
/-- Reply soundness at every round: any observed reply corresponds to an actual outgoing edge
whose target is already marked in plain BFS, and its accept/reject value permanently matches
whether the sender is the target's BFS parent. -/
theorem reply_sound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n) (r : Reply)
    (h : portReply edge v (run (protocol edge root) (fun _ => ()) t v) w = some r) :
    edge v w = true ∧
      (run (BFS.protocol edge root) (fun _ => ()) t w).marked = true ∧
      ∀ t', t ≤ t' →
        (r = .accept ↔ (run (BFS.protocol edge root) (fun _ => ()) t' w).parent = some v) := by
  unfold portReply at h
  by_cases hguard : (edge v w && (run (protocol edge root) (fun _ => ()) t v).bfs.marked) = true
  · simp only [hguard, ↓reduceIte] at h
    have he : edge v w = true := ((Bool.and_eq_true _ _).mp hguard).1
    cases hp : ((run (protocol edge root) (fun _ => ()) t v).notices w).payload with
    | none => simp [hp] at h
    | some p =>
      rw [hp] at h
      obtain ⟨hm, hpar⟩ := notice_sound edge root t v w p hp
      refine ⟨he, hm, fun t' hle => ?_⟩
      rw [BFS.parent_stable edge root w hle hm, hpar]
      have hr : (if p == some v then Reply.accept else Reply.reject) = r := by
        simpa using h
      by_cases heq : p = some v
      · have hbeq : (p == some v) = true := by simp [heq]
        simp [hbeq] at hr
        rw [← hr]
        simp [heq]
      · have hbeq : ¬((p == some v) = true) := fun h1 => heq (by simpa using h1)
        simp [hbeq] at hr
        rw [← hr]
        simp [heq]
  · simp only [hguard] at h
    cases h
```

#### registration_complete

By twice a directed diameter bound, every outgoing port has replied and each local accepted-port set agrees with the parent choices in the BFS tree.

[Lean source](../DistributedAlgorithms/BFSDirectedRegistration.lean#L741)

```lean
/-- Registration completeness at and after `2 * D`: every vertex has learned a final
accept/reject reply for every outgoing port, and its accepted ports are exactly its
children in the plain one-shot BFS tree. -/
theorem registration_complete {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) (late : 2 * D ≤ t) (v : Fin n) :
    allPortsReplied edge v (run (protocol edge root) (fun _ => ()) t v) = true ∧
      ∀ w, isAcceptedChild edge v (run (protocol edge root) (fun _ => ()) t v) w = true ↔
        (run (BFS.protocol edge root) (fun _ => ()) t w).parent = some v := by
  have hdone := allPortsReplied_by_deadline edge root D t diam late v
  exact ⟨hdone, fun w => children_exact_of_allPortsReplied edge root t v hdone t (Nat.le_refl t) w⟩
```

#### messages_le_deadline

Every prefix sends at most (2D+1) times the number of directed edges, since there is at most one bundle per edge each round and none in the quiet suffix.

[Lean source](../DistributedAlgorithms/BFSDirectedRegistration.lean#L848)

```lean
/-- For every finite prefix, actual physical sends along present edges are at most
`(2 * D + 1)` times the number of present directed edges. -/
theorem messages_le_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) :
    messages (protocol edge root) (fun _ => ()) t ≤
      (2 * D + 1) * BFS.edgesFrom edge (fun _ => true) := by
  by_cases hle : t ≤ 2 * D + 1
  · exact Nat.le_trans (messages_le_rounds_edges edge root t)
      (Nat.mul_le_mul_right _ hle)
  · rw [messages_eq_at_deadline edge root D t diam (by omega)]
    exact messages_le_rounds_edges edge root (2 * D + 1)
```

#### tagEdgeSends_le_one

An origin tag becomes active once at each relay. Bounding the number of carried tags separately accounts for payload inside the bundles.

[Lean source](../DistributedAlgorithms/BFSDirectedRegistration.lean#L930)

```lean
/-- Each return-notice tag is carried at most once along any directed edge in any prefix. -/
theorem tagEdgeSends_le_one {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) (t : Nat) :
    tagEdgeSends edge root w u v t ≤ 1 := by
  rw [tagEdgeSends_eq_spent]
  cases (edge u v && ((run (protocol edge root) (fun _ => ()) t u).notices w).isSpent) <;>
    simp
```

<a id="synchronous-directed-bfs-completion"></a>

## §4.2.2 · How does the BFS root learn that its directed tree is done?

Each process waits for local child registration and every child’s completion notice. Tagged floods carry the notices to parents over directed paths.

#### run_reg_eq

Adding completion notices preserves the original child-registration run at every round.

[Lean source](../DistributedAlgorithms/BFSDirectedCompletion.lean#L213)

```lean
/-- The registration component of the bundled completion protocol evolves identically to
`BFSDirectedRegistration.protocol`. -/
theorem run_reg_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).reg =
      run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [run_succ, round, step]
    have hinbox :
        regInbox (fun u => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) u v) =
        (fun u => delivery (BFSDirectedRegistration.protocol edge root)
          (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t) u v) := by
      funext u
      rw [regInbox_delivery]
      have hfn : (fun x => (run (protocol edge root) (fun _ => ()) t x).reg) =
          run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t := by
        funext x
        exact ih x
      rw [hfn]
    change (BFSDirectedRegistration.protocol edge root).update v
        (run (protocol edge root) (fun _ => ()) t v).reg
        (regInbox (fun u => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) u v)) =
      (BFSDirectedRegistration.protocol edge root).update v
        (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v)
        (fun u => delivery (BFSDirectedRegistration.protocol edge root)
          (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t) u v)
    rw [ih v, hinbox]
```

#### done_children_done_strict

When a process finishes, every child in its BFS tree has finished in a strictly earlier round.

[Lean source](../DistributedAlgorithms/BFSDirectedCompletion.lean#L633)

```lean
/-- Strict timing for arbitrary already-done rounds: if `v` is done at `t`, then `t ≥ 1` and
every actual BFS child of `v` (at any `t' ≥ t`) is nonroot and was already done by round `t - 1`. -/
theorem done_children_done_strict {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hdone : (run (protocol edge root) (fun _ => ()) t v).done = true) :
    1 ≤ t ∧
    ∀ t', t ≤ t' → ∀ w,
      (run (BFS.protocol edge root) (fun _ => ()) t' w).parent = some v →
      w ≠ root ∧
        (run (protocol edge root) (fun _ => ()) (t - 1) w).done = true ∧
        (run (protocol edge root) (fun _ => ()) t w).done = true := by
  obtain ⟨_, t₀, hlt, _, hchildren⟩ := done_ready edge root t v hdone
  refine ⟨by omega, fun t' hle w hpar => ?_⟩
  obtain ⟨hne, hd0⟩ := hchildren t' (by omega) w hpar
  exact ⟨hne,
    done_later edge root w (by omega) hd0,
    done_later edge root w (by omega) hd0⟩
```

#### root_done_implies_all_reachable_done

The root can report completion only after all reachable processes have joined the BFS tree and finished locally.

[Lean source](../DistributedAlgorithms/BFSDirectedCompletion.lean#L696)

```lean
/-- Safety without any diameter assumption: if the root is locally done at round `t`,
then every vertex reachable from the root is already marked in plain BFS and locally done at `t`. -/
theorem root_done_implies_all_reachable_done {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (t : Nat)
    (hroot : (run (protocol edge root) (fun _ => ()) t root).done = true)
    (v : Fin n) (k : Nat) (hwalk : Walk edge (fun x => x == root) k v) :
    (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true ∧
      (run (protocol edge root) (fun _ => ()) t v).done = true := by
  induction hwalk with
  | seed u hu =>
    have hur : u = root := fin_eq_of_beq_true hu
    subst u
    exact ⟨BFS.root_marked edge _ t, hroot⟩
  | wait _ ih => exact ih
  | hop _ he ih =>
    have hmark := marked_edge_of_done edge root t _ _ ih.2 he
    exact ⟨hmark, done_of_marked_of_root_done edge root t _ hroot hmark⟩
```

#### completion_complete

A directed diameter bound D gives local completion and exact child sets everywhere by 2D + (D+1)².

[Lean source](../DistributedAlgorithms/BFSDirectedCompletion.lean#L1292)

```lean
/-- End-to-end completion summary at and after `completionDeadline D = 2 * D + (D + 1) * (D + 1)`:
every vertex is done, its registered children match the exact BFS tree from the same execution,
and the root creates no completion tag. -/
theorem completion_complete {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D ≤ t) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).done = true ∧
      BFSDirectedRegistration.allPortsReplied edge v
        (run (protocol edge root) (fun _ => ()) t v).reg = true ∧
      (∀ w, BFSDirectedRegistration.isAcceptedChild edge v
          (run (protocol edge root) (fun _ => ()) t v).reg w = true ↔
        (run (BFS.protocol edge root) (fun _ => ()) t w).parent = some v) ∧
      (run (protocol edge root) (fun _ => ()) t v).tags root = .unknown := by
  have h2D : 2 * D ≤ t := by
    unfold completionDeadline at late
    omega
  obtain ⟨hports, hchildren⟩ :=
    BFSDirectedRegistration.registration_complete edge root D t diam h2D v
  refine ⟨all_done_by_deadline edge root D t diam late v, ?_, ?_, root_tag_unknown edge root t v⟩
  · rw [run_reg_eq]
    exact hports
  · intro w
    rw [run_reg_eq]
    exact hchildren w
```

#### messages_le_deadline

Count each nonempty bundle as one physical message per directed edge. After the final forwarding round no further traffic is possible.

[Lean source](../DistributedAlgorithms/BFSDirectedCompletion.lean#L1126)

```lean
/-- For every finite prefix, cumulative physical bundled sends are bounded by
`(completionDeadline D + 1)` times the number of present directed edges. -/
theorem messages_le_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D) :
    messages (protocol edge root) (fun _ => ()) t ≤
      (completionDeadline D + 1) * BFS.edgesFrom edge (fun _ => true) := by
  by_cases hle : t ≤ completionDeadline D + 1
  · exact Nat.le_trans (messages_le_rounds_edges edge root t)
      (Nat.mul_le_mul_right _ hle)
  · rw [messages_eq_at_deadline edge root D t diam (by omega)]
    exact messages_le_rounds_edges edge root (completionDeadline D + 1)
```

#### doneTagEdgeSends_le_one

Each relay forwards a particular completion tag at most once on each directed edge.

[Lean source](../DistributedAlgorithms/BFSDirectedCompletion.lean#L1192)

```lean
/-- One-send-per-edge property: each completion tag is carried at most once along any directed edge. -/
theorem doneTagEdgeSends_le_one {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) (t : Nat) :
    doneTagEdgeSends edge root w u v t ≤ 1 := by
  rw [doneTagEdgeSends_eq_spent]
  cases (edge u v && ((run (protocol edge root) (fun _ => ()) t u).tags w).isSpent) <;>
    simp
```

<a id="synchronous-shortest-paths"></a>

## §4.3 · How does synchronous Bellman–Ford build a shortest-path tree?

Each process sends its estimate and relaxes incoming edges once per round. When a process improves its estimate, it records the sender that justified the improvement.

#### bounded_walk_minimum

At round t through the deadline, a finite estimate is realized by a walk with at most t hops. The estimate is no larger than the weight of any such walk.

[Lean source](../DistributedAlgorithms/SyncShortestPaths.lean#L867)

```lean
/-- **Exact Bounded-Hop Optimality** (for every `t ≤ n - 1`):
1. Every walk of at most `t` hops from `root` to `v` has cost `≥ dist(t, v)`.
2. Every finite `dist(t, v) = some d` is attained by an actual walk of at most `t` hops. -/
theorem bounded_walk_minimum {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    {t : Nat} (ht : t ≤ n - 1) (v : Fin n) :
    (∀ len cost, len ≤ t → WWalk edge w len cost root v →
      optLe (stateAt edge w root t v).dist (some cost)) ∧
    (∀ d, (stateAt edge w root t v).dist = some d →
      ∃ len ≤ t, WWalk edge w len d root v) := by
  refine ⟨fun len cost hlen walk => dist_le_walk edge w root walk hlen ht, fun d hd => ?_⟩
  obtain ⟨len, hle, walk⟩ := witness_walk edge w root t v hd
  rw [Nat.min_eq_left ht] at hle
  exact ⟨len, hle, walk⟩
```

#### final_shortest

With nonnegative real weights, removing cycles cannot increase weight. By round n−1, every finite estimate is optimal among walks of any length.

[Lean source](../DistributedAlgorithms/SyncShortestPaths.lean#L882)

```lean
/-- **Exact Global Shortest-Path Optimality** (at every round `t ≥ n - 1`):
1. Every walk of arbitrary length from `root` to `v` has cost `≥ dist(t, v)`.
2. Every finite `dist(t, v) = some d` is attained by an actual walk of length `≤ n - 1`. -/
theorem final_shortest {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    (∀ len cost, WWalk edge w len cost root v →
      optLe (stateAt edge w root t v).dist (some cost)) ∧
    (∀ d, (stateAt edge w root t v).dist = some d →
      ∃ len ≤ n - 1, WWalk edge w len d root v) := by
  rw [stateAt_eq_deadline edge w root ht v]
  refine ⟨fun len cost walk => ?_, (bounded_walk_minimum edge w root (le_refl (n - 1)) v).2⟩
  obtain ⟨len', hlt', cost', hcle, walk'⟩ := wwalk_shorten hw walk
  have hBound := (bounded_walk_minimum edge w root (le_refl (n - 1)) v).1
    len' cost' (by omega) walk'
  exact optLe_trans hBound hcle
```

#### final_parent_chain

Each finite result is supported by a chain of the actual recorded parent links. The sum of the edge weights from the root to each vertex on the chain equals that vertex’s final distance, even when some edges cost zero.

[Lean source](../DistributedAlgorithms/SyncShortestPaths.lean#L1049)

```lean
/-- **Exact Final Parent Chain**: at any round `t ≥ n - 1`, for every vertex `v` with finite
output `dist = some d`, the actual stored `parent` pointers in the snapshot `stateAt ... t`
form a shortest weighted directed chain of at most `n - 1` edges from `root` to `v` (including
under zero-weight edges and ties). -/
theorem final_parent_chain {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) {d : ℝ}
    (hdist : (stateAt edge w root t v).dist = some d) :
    ∃ len ≤ n - 1,
      ParentChain edge w root (stateAt edge w root t) len d v ∧
      ∀ len' cost', WWalk edge w len' cost' root v → d ≤ cost' := by
  have hSnapEq : stateAt edge w root t = stateAt edge w root (n - 1) :=
    funext (fun x => stateAt_eq_deadline edge w root ht x)
  rw [hSnapEq] at hdist ⊢
  have hChainAt : ∀ (k : Nat), k ≤ n - 1 → ∀ (x : Fin n) (dx : ℝ),
      (stateAt edge w root (n - 1) x).dist = some dx →
      (stateAt edge w root k x).dist = some dx →
      ∃ len ≤ k, ParentChain edge w root (stateAt edge w root (n - 1)) len dx x := by
    intro k
    induction k with
    | zero =>
      intro _ x dx _ h0
      simp only [stateAt, Synchronous.run, protocol] at h0
      by_cases hx : x = root
      · subst hx
        rw [ite_eq_left rfl] at h0
        have hdx : 0 = dx := Option.some.inj h0
        subst hdx
        obtain ⟨hrDist, hrPar⟩ := root_state edge w x hw (n - 1)
        exact ⟨0, le_refl 0, ParentChain.root hrDist hrPar⟩
      · rw [ite_eq_right hx] at h0
        cases h0
    | succ k' ih =>
      intro hk x dx hFin hAt
      by_cases hPrev : (stateAt edge w root k' x).dist = some dx
      · obtain ⟨len, hle, hc⟩ := ih (Nat.le_of_succ_le hk) x dx hFin hPrev
        exact ⟨len, Nat.le_succ_of_le hle, hc⟩
      · have hne : (stateAt edge w root (k' + 1) x).dist ≠ (stateAt edge w root k' x).dist := by
          rw [hAt]
          exact fun heq => hPrev heq.symm
        obtain ⟨_, u, du, hParAt, hEdge, hUAt, hXAt⟩ := step_strict_parent edge w root x hne
        rw [hAt] at hXAt
        have hdx : dx = du + w u x := Option.some.inj hXAt
        have hParFin : (stateAt edge w root (n - 1) x).parent = some u :=
          (parent_preserved_between edge w root hk x (hFin.trans hAt.symm)).trans hParAt
        have hUFin : (stateAt edge w root (n - 1) u).dist = some du := by
          have hMonoU := dist_mono edge w root (Nat.le_of_succ_le hk) u
          rw [hUAt] at hMonoU
          cases hUF : (stateAt edge w root (n - 1) u).dist with
          | none =>
            rw [hUF] at hMonoU
            exact False.elim hMonoU
          | some duFin =>
            rw [hUF] at hMonoU
            have hLe1 : duFin ≤ du := hMonoU
            obtain ⟨lu, _, walkU⟩ :=
              (final_shortest edge w root hw (le_refl (n - 1)) u).2 duFin hUF
            have hLe2 := (final_shortest edge w root hw (le_refl (n - 1)) x).1
              (lu + 1) (duFin + w u x) (.step walkU hEdge)
            rw [hFin] at hLe2
            have hLe2' : dx ≤ duFin + w u x := hLe2
            have hEqU : duFin = du := by linarith
            rw [hEqU]
        obtain ⟨len, hle, hc⟩ := ih (Nat.le_of_succ_le hk) u du hUFin hUAt
        have hXFin' : (stateAt edge w root (n - 1) x).dist = some (du + w u x) := by
          rw [← hdx]
          exact hFin
        refine ⟨len + 1, Nat.succ_le_succ hle, ?_⟩
        rw [hdx]
        exact ParentChain.step hc hParFin hEdge hXFin'
  obtain ⟨len, hle, hChain⟩ := hChainAt (n - 1) (le_refl (n - 1)) v d hdist hdist
  refine ⟨len, hle, hChain, fun len' cost' walk' => ?_⟩
  have hOpt := (final_shortest edge w root hw (le_refl (n - 1)) v).1 len' cost' walk'
  rw [hdist] at hOpt
  exact hOpt
```

#### messages_exact

Infinity is a transmitted value. A prefix of t rounds carries exactly min(t, n−1) times the number of directed edges in physical messages.

[Lean source](../DistributedAlgorithms/SyncShortestPaths.lean#L515)

```lean
/-- Exact cumulative message count: one message per directed edge for each round before `n - 1`
(including `+∞` messages), and zero messages thereafter. -/
theorem messages_exact {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit) (t : Nat) :
    Synchronous.messages (protocol edge w root) input t =
      min t (n - 1) * directedEdgeCount edge := by
  induction t with
  | zero =>
    simp only [Synchronous.messages, Nat.min_eq_left (Nat.zero_le (n - 1)), Nat.zero_mul]
  | succ t ih =>
    change Synchronous.messages (protocol edge w root) input t +
        Synchronous.roundMessages (protocol edge w root)
          (Synchronous.run (protocol edge w root) input t) =
      min (t + 1) (n - 1) * directedEdgeCount edge
    rw [ih]
    by_cases ht : t < n - 1
    · rw [roundMessages_before_deadline edge w root input ht,
          Nat.min_eq_left (Nat.le_of_lt ht),
          Nat.min_eq_left ht,
          Nat.succ_mul]
    · have hge : n - 1 ≤ t := by omega
      rw [roundMessages_after_deadline edge w root input hge,
          Nat.min_eq_right hge,
          Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ t)),
          Nat.add_zero]
```

<a id="synchronous-mst-fragment-minimum"></a>

## §4.4 · How does a fragment find its lightest outgoing edge?

Neighbors exchange fragment labels. Each member compares its incident crossing edges and the reports from its children, then passes the minimum up the fragment tree.

#### selected_sound

The selected edge crosses the fragment boundary and weighs no more than any other crossing edge.

[Lean source](../DistributedAlgorithms/SyncMSTMinimum.lean#L734)

```lean
/-- Any candidate selected by a fragment root is a minimum-weight outgoing edge
from that fragment's label fiber. -/
theorem selected_sound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {r : Fin n} (hr : F.label r = r) {c : Candidate n W}
    (hc : selected G D F w r = some c) :
    F.label c.src = r ∧ F.label c.dst ≠ r ∧ G.Adj c.src c.dst ∧
    c.weight = w s(c.src, c.dst) ∧
    ∀ x y, F.label x = r → F.label y ≠ r → G.Adj x y →
      w s(c.src, c.dst) ≤ w s(x, y) := by
  have hsub := final_subtree_best hF w r
  obtain ⟨hdesc, hadj, hlbl, hw⟩ := hsub.sound c hc
  have hsrc : F.label c.src = r := (descends_root_iff hF hr).mp hdesc
  refine ⟨hsrc, ?_, hadj, hw, ?_⟩
  · rw [← hsrc]
    exact hlbl
  · intro x y hx hy hxy
    have hdx := (descends_root_iff hF hr).mpr hx
    have hne : F.label y ≠ F.label x := by rw [hx]; exact hy
    have hle := hsub.minimal c hc x y hdx hxy hne
    rw [← hw]
    exact hle
```

#### selected_none_iff

An empty result at the root at the phase deadline is equivalent to the absence of any edge crossing the fragment boundary.

[Lean source](../DistributedAlgorithms/SyncMSTMinimum.lean#L705)

```lean
/-- A fragment root selects no edge iff no graph edge crosses out of its fragment. -/
theorem selected_none_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {r : Fin n} (hr : F.label r = r) :
    selected G D F w r = none ↔
      ∀ x y, F.label x = r → G.Adj x y → F.label y = r := by
  rw [selected, (final_subtree_best hF w r).none_iff]
  constructor
  · intro h x y hx hxy
    have hdx := (descends_root_iff hF hr).mpr hx
    rw [h x y hdx hxy, hx]
  · intro h x y hdx hxy
    have hx := (descends_root_iff hF hr).mp hdx
    rw [h x y hx hxy, hx]
```

#### selected_none_iff_spanning

If the network is connected, any proper fragment has an outgoing edge. A root with an empty final result therefore represents the whole roster.

[Lean source](../DistributedAlgorithms/SyncMSTMinimum.lean#L720)

```lean
/-- In a connected network an empty root report means the fragment spans the roster. -/
theorem selected_none_iff_spanning {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) {r : Fin n} (hr : F.label r = r) :
    selected G D F w r = none ↔ ∀ x, F.label x = r := by
  rw [selected_none_iff hF w hr]
  refine ⟨?_, fun all _ y _ _ => all y⟩
  intro closed x
  by_contra outside
  let cut : Set (Fin n) := {v | F.label v = r}
  obtain ⟨path⟩ := connected.preconnected r x
  obtain ⟨dart, _, source, target⟩ := path.exists_boundary_dart cut hr outside
  exact target (closed dart.fst dart.snd source dart.adj)
```

#### messages_phase

The phase uses one label per directed port and one report per nonroot. Even an empty report is sent.

[Lean source](../DistributedAlgorithms/SyncMSTMinimum.lean#L1016)

```lean
/-- Exact occupied message count over the `D + 1` rounds of a phase:
one label message per directed graph edge plus one report message per nonroot. -/
theorem messages_phase {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    Synchronous.messages (protocol (edgeMask G) D) (forestInput F w) (D + 1) =
      directedEdgeCount G + nonrootCount F := by
  rw [messages_up_to hF w D]
  congr 1
  unfold nonrootCount
  apply occupied_congr
  intro u _
  cases hpu : F.parent u with
  | none => simp
  | some p =>
    have hdu := hF.parent_depth hpu
    have hle := hF.depth_le u
    have hrange : 1 ≤ 1 + D - F.depth u ∧ 1 + D - F.depth u ≤ D := by omega
    simp [hrange]
```

#### phase_preserves_mst

With distinct edge weights, adding the chosen edges to the certified forest preserves acyclicity. If the union is connected, it is a minimum spanning tree.

[Lean source](../DistributedAlgorithms/SyncMSTMinimum.lean#L816)

```lean
/-- Adding all simultaneously selected edges to a certified prior forest preserves
acyclicity and yields a minimum spanning tree once connected. -/
theorem phase_preserves_mst [AddCommMonoid W] [IsOrderedCancelAddMonoid W] {n : Nat} {G prior : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (network : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F)
    (priorCertified : GHS.HasLightestCuts G w prior) :
    (prior ⊔ selectedGraph G D F w).IsAcyclic ∧
      ((prior ⊔ selectedGraph G D F w).Connected →
        GHS.IsMinimumTree G w (prior ⊔ selectedGraph G D F w)) := by
  have hcert := phase_preserves_cuts hF priorCertified
  have h := GHS.accepted_forest_and_agreement network distinct hcert
  exact ⟨h.1, fun hc => (h.2 hc).1⟩
```

<a id="synchronous-mst-fragment-join"></a>

## §4.4 · Why does a synchronous MST phase grow every proper fragment?

Add each fragment’s chosen outgoing edge to the old parent edges. Each proper fragment connects to another entire fragment.

#### parentGraph_reachable_iff

Two vertices are connected by old parent links exactly when they have the same fragment label.

[Lean source](../DistributedAlgorithms/SyncMSTJoin.lean#L76)

```lean
/-- Two vertices are reachable in `parentGraph hF` iff they share the same old fragment label. -/
theorem parentGraph_reachable_iff {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {u v : Fin n} :
    (parentGraph hF).Reachable u v ↔ F.label u = F.label v := by
  constructor
  · rintro ⟨p⟩
    exact parentGraph_walk_label hF p
  · intro hlbl
    have hu : (parentGraph hF).Reachable (F.label u) u :=
      parentGraph_reachable_of_descends hF (descends_from_label hF u)
    have hv : (parentGraph hF).Reachable (F.label v) v :=
      parentGraph_reachable_of_descends hF (descends_from_label hF v)
    rw [hlbl] at hu
    exact hu.symm.trans hv
```

#### oldFragment_subset_joinedComponent

Every vertex in an old fragment remains reachable from any member of that fragment after selected edges are added.

[Lean source](../DistributedAlgorithms/SyncMSTJoin.lean#L206)

```lean
/-- Every old fragment is preserved inside the joined component of any of its vertices. -/
theorem oldFragment_subset_joinedComponent {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v) (v : Fin n) :
    oldFragment F (F.label v) ⊆ joinedComponent H G D F w v := by
  intro x hx
  rw [mem_oldFragment] at hx
  rw [mem_componentFinset, joined_reachable_iff_joinClosure hH]
  exact Relation.ReflTransGen.single (Or.inl hx.symm)
```

#### all_joinedComponents_card_ge_twice

In a connected network with more than one old fragment, each old fragment reaches another across an edge chosen by its root. The two old fragments are disjoint, so the new component has at least twice the old minimum size.

[Lean source](../DistributedAlgorithms/SyncMSTJoin.lean#L334)

```lean
/-- Whenever the old forest is not already a single spanning fragment, every joined component
has size at least twice any lower bound `m` on old fragment sizes. -/
theorem all_joinedComponents_card_ge_twice {n : Nat}
    {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (hF : ValidForest G D F)
    (hH : ∀ u v, H.Reachable u v ↔ F.label u = F.label v)
    {m : Nat} (hmin : ∀ u : Fin n, m ≤ (oldFragment F (F.label u)).card)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y) (v : Fin n) :
    2 * m ≤ (joinedComponent H G D F w v).card :=
  joinedComponent_card_ge_twice connected hF hH hmin
    (exists_ne_label_of_not_single_fragment hnotSingle v)
```

#### joined_forest_and_minimum

On a connected network with distinct edge weights, the join preserves the cut certificate and acyclicity. A connected joined graph is a minimum spanning tree.

[Lean source](../DistributedAlgorithms/SyncMSTJoin.lean#L369)

```lean
/-- One-phase cut-certification preservation, forest acyclicity, and MST optimality
once connected, usable directly across phase iterations. -/
theorem joined_forest_and_minimum [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {H G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (network : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F)
    (priorCertified : GHS.HasLightestCuts G w H) :
    GHS.HasLightestCuts G w (joinedGraph H G D F w) ∧
      (joinedGraph H G D F w).IsAcyclic ∧
      ((joinedGraph H G D F w).Connected →
        GHS.IsMinimumTree G w (joinedGraph H G D F w)) := by
  have hcuts := phase_preserves_cuts hF priorCertified
  have hmst := phase_preserves_mst network distinct hF priorCertified
  exact ⟨hcuts, hmst.1, hmst.2⟩
```

<a id="synchronous-mst-fragment-root"></a>

## §4.4 · Where does the next MST fragment choose its root?

Following the edges chosen by the old fragments leads to the unique edge chosen from both ends. Its higher-UID endpoint is the new fragment's root seed.

#### existsUnique_mutualEdge

Following the selected edges leads to a pair of old fragments that chose the same edge. Distinct weights rule out ties between different edges.

[Lean source](../DistributedAlgorithms/SyncMSTRoots.lean#L544)

```lean
/-- Every connected component of `joinedGraph (parentGraph hF) G D F w` has a unique
undirected edge mutually selected by both of its endpoint fragments. -/
theorem existsUnique_mutualEdge {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! e : Sym2 (Fin n), ComponentMutualEdge hF w v e := by
  have hwt := fragEdge_weight_le hF w connected hnotSingle
  have heq (z : Fin n)
      (hw : w (fragEdge hF w connected hnotSingle (fragNext hF w connected hnotSingle z)) =
        w (fragEdge hF w connected hnotSingle z)) :=
    (fragEdge_eq_weight_reversed hF w connected hnotSingle distinct (v := z) hw).2.2.2
  have hfix := fragEdge_fix hF w connected hnotSingle distinct
  obtain ⟨k, hk⟩ :=
    iter_reach_terminal (fragNext hF w connected hnotSingle)
      (fragEdge hF w connected hnotSingle) w hwt heq v
  let u := iter (fragNext hF w connected hnotSingle) k v
  have hreachV : ReachesEdge (fragNext hF w connected hnotSingle)
      (fragEdge hF w connected hnotSingle) v (fragEdge hF w connected hnotSingle u) :=
    ⟨k, rfl, hk⟩
  have hmut :
      Mutual G D F w (fragCand hF w connected hnotSingle u).src
        (fragCand hF w connected hnotSingle u).dst :=
    (fragEdge_eq_weight_reversed hF w connected hnotSingle distinct (v := u) (congrArg w hk)).2.2.1
  have hsrc : F.label (fragCand hF w connected hnotSingle u).src = F.label u :=
    (fragCand_sound hF w connected hnotSingle u).1
  have hjc : JoinClosure G D F w v (fragCand hF w connected hnotSingle u).src :=
    Relation.ReflTransGen.tail
      (joinClosure_iter hF w connected hnotSingle k v)
      (Or.inl hsrc.symm)
  have hreach : (joinedGraph (parentGraph hF) G D F w).Reachable v
      (fragCand hF w connected hnotSingle u).src :=
    (parentGraph_joined_reachable_iff hF w).mpr hjc
  refine ⟨fragEdge hF w connected hnotSingle u, ?_, ?_⟩
  · exact ⟨(fragCand hF w connected hnotSingle u).src,
      (fragCand hF w connected hnotSingle u).dst, rfl, hreach, hmut⟩
  · intro e he
    rcases he with ⟨x, y, heqE, hreachX, hmutXY⟩
    rw [heqE]
    have hrx := reachesEdge_of_mutual hF w connected hnotSingle hmutXY
    have hrv :=
      (reachesEdge_iff_of_reachable hF w connected hnotSingle distinct hreachX s(x, y)).mpr hrx
    exact reachesEdge_unique (fragNext hF w connected hnotSingle)
      (fragEdge hF w connected hnotSingle) hfix hrv hreachV
```

#### existsUnique_seedBool

Each joined component in a nonterminal phase has one such endpoint. The theorem looks up the two reports in the phase snapshot. The local check takes those reports as inputs, so report delivery is a separate step.

[Lean source](../DistributedAlgorithms/SyncMSTRoots.lean#L646)

```lean
/-- Executable Boolean version of `existsUnique_seed`. -/
theorem existsUnique_seedBool {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! x : Fin n,
      (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧
      isSeedBool G D F w x = true := by
  obtain ⟨x, ⟨hreach, hseed⟩, huniq⟩ :=
    existsUnique_seed hF w connected hnotSingle distinct v
  refine ⟨x, ⟨hreach, (isSeedBool_eq_true_iff G D F w x).mpr hseed⟩, ?_⟩
  intro y ⟨hreachy, hbooly⟩
  exact huniq y ⟨hreachy, (isSeedBool_eq_true_iff G D F w y).mp hbooly⟩
```

<a id="synchronous-mst-endpoint-notifications"></a>

## §4.4 · How do endpoints learn which edges to join?

Each fragment sends its choice down its old tree and across the chosen link. The endpoints then have the information to decide which ports join and where rerooting starts.

#### delivery_classify

An old root's choice passes from each parent to its child. The selected source then sends the choice across its outgoing edge.

[Lean source](../DistributedAlgorithms/SyncMSTNotify.lean#L490)

```lean
/-- Complete phase classification of every actual delivery at clock `t` from `u` to `v`:
old-tree broadcast for `t < D`, crossing notification for `t = D`, and `none` otherwise. -/
theorem delivery_classify {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (u v : Fin n) :
    Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w t) u v =
      if t < D then
        if F.parent v = some u ∧ t = F.depth u then
          some (Msg.downcast (selected G D F w (F.label u)))
        else none
      else if t = D then
        match selected G D F w (F.label u) with
        | some c => if c.src = u ∧ c.dst = v then some (Msg.cross c) else none
        | none => none
      else none := by
  by_cases hlt : t < D
  · rw [ite_eq_left hlt, delivery_lt_D hF w hlt u v]
    by_cases hcond : F.parent v = some u ∧ t = F.depth u
    · rw [ite_eq_left hcond, ite_eq_left hcond, report_eq_selected hF w (Nat.le_of_eq hcond.2.symm)]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  · rw [ite_eq_right hlt]
    by_cases heq : t = D
    · subst heq
      rw [ite_eq_left rfl]
      exact delivery_eq_D hF w u v
    · rw [ite_eq_right heq]
      exact delivery_gt_D G D F w (by omega) u v
```

#### localPort_iff_joinedGraph_adj

Each process knows its old tree ports and the selected edges incident to it.

[Lean source](../DistributedAlgorithms/SyncMSTNotify.lean#L675)

```lean
/-- The locally installed ports at boundary `D + 1` (old parent, registered old children,
outgoing selected endpoint, incoming selection senders) agree exactly with adjacency in
`joinedGraph (parentGraph hF) G D F w`. -/
theorem localPort_iff_joinedGraph_adj {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v u : Fin n) :
    localPort v (runNotify G D F w (D + 1) v) u = true ↔
      (joinedGraph (parentGraph hF) G D F w).Adj v u := by
  unfold localPort
  have hrep : (runNotify G D F w (D + 1) v).report = selected G D F w (F.label v) :=
    report_eq_selected hF w (Nat.le_trans (hF.depth_le v) (Nat.le_succ D))
  simp only [Bool.or_eq_true, decide_eq_true_eq, runNotify_parent,
    runNotify_isChild_iff hF, hrep, isSome_eq_true_iff,
    received_eq_some_iff hF w v u]
  rw [SimpleGraph.sup_adj, parentGraph_adj, selectedGraph_adj hF w]
  constructor
  · rintro (((hpar | hch) | hout) | ⟨c, hc, hsrc, hdst⟩)
    · exact Or.inl (Or.inl hpar)
    · exact Or.inl (Or.inr hch)
    · cases hsel : selected G D F w (F.label v) with
      | none =>
        rw [hsel] at hout
        cases hout
      | some c =>
        rw [hsel] at hout
        obtain ⟨hsrc, hdst⟩ := decide_eq_true_eq.mp hout
        exact Or.inr ⟨F.label v, c, label_idem hF v, hsel, by rw [hsrc, hdst]⟩
    · exact Or.inr ⟨F.label u, c, label_idem hF u, hc, by rw [hsrc, hdst]; exact Sym2.eq_swap⟩
  · rintro ((hpar | hch) | ⟨r, c, hr, hc, hsym⟩)
    · exact Or.inl (Or.inl (Or.inl hpar))
    · exact Or.inl (Or.inl (Or.inr hch))
    · have hsrcLbl : F.label c.src = r := (selected_sound hF w hr hc).1
      rcases Sym2.eq_iff.mp hsym with ⟨hv, hu⟩ | ⟨hv, hu⟩
      · left; right
        have hlbl : F.label v = r := by rw [hv, hsrcLbl]
        rw [hlbl, hc]
        exact decide_eq_true ⟨hv.symm, hu.symm⟩
      · right
        have hlbl : F.label u = r := by rw [hu, hsrcLbl]
        exact ⟨c, by rw [hlbl]; exact hc, hu.symm, hv.symm⟩
```

#### existsUnique_seed_local

The local check identifies the higher endpoint when both old fragments chose the same edge.

[Lean source](../DistributedAlgorithms/SyncMSTNotify.lean#L777)

```lean
/-- Every connected component of `joinedGraph (parentGraph hF) G D F w` has a unique
vertex whose purely local `seed` computation returns `true`. -/
theorem existsUnique_seed_local {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! x : Fin n,
      (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧
      seed G D F w x = true := by
  obtain ⟨x, ⟨hreach, hseed⟩, huniq⟩ :=
    existsUnique_seedBool hF w connected hnotSingle distinct v
  refine ⟨x, ⟨hreach, ?_⟩, ?_⟩
  · rw [seed_eq_isSeedBool hF w x]
    exact hseed
  · intro y ⟨hreachy, hseedy⟩
    rw [seed_eq_isSeedBool hF w y] at hseedy
    exact huniq y ⟨hreachy, hseedy⟩
```

#### messages_notify_le

Each old tree edge carries one downcast. Each fragment that chose an edge contributes one crossing send.

[Lean source](../DistributedAlgorithms/SyncMSTNotify.lean#L1144)

```lean
/-- Total occupied slots in the notify phase are bounded by `n`. -/
theorem messages_notify_le {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) (D + 1) ≤ n := by
  rw [messages_notify hF w]
  unfold nonrootCount selectedRootCount
  rw [occupied_add_disjoint]
  · have h := Synchronous.occupied_le (List.finRange n)
      (fun v => (F.parent v).isSome || ((F.parent v).isNone && (selected G D F w v).isSome))
    simpa using h
  · intro v _ ⟨h1, h2⟩
    cases hp : F.parent v with
    | none =>
      rw [hp] at h1
      cases h1
    | some _ =>
      rw [hp] at h2
      cases h2
```

<a id="synchronous-mst-rerooting"></a>

## §4.4 · How do joined fragments build their new trees?

Each component's local seed sends its label over the installed ports. The receiving process records the sending port as its parent and forwards the label on its other joined ports.

#### joined_validForest

The first message assigns a process its root label and a parent one level closer to the seed.

[Lean source](../DistributedAlgorithms/SyncMSTReroot.lean#L1223)

```lean
theorem joined_validForest {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet) :
    ValidForest (joinedGraph (parentGraph hF) G D F w) (n - 1) (joinedForest G D F w) :=
  reroot_validForest
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
```

#### joined_parentGraph_eq

On the acyclic joined graph, each new component has exactly the edges installed by notifications.

[Lean source](../DistributedAlgorithms/SyncMSTReroot.lean#L1275)

```lean
theorem joined_parentGraph_eq [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF)) :
    parentGraph (joined_validForest hF w connected hnotSingle distinct) =
      joinedGraph (parentGraph hF) G D F w := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_parentGraph_eq
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic
```

#### joined_delivery_isSome_iff

A process forwards the root label once and leaves out its parent port.

[Lean source](../DistributedAlgorithms/SyncMSTReroot.lean#L1295)

```lean
theorem joined_delivery_isSome_iff [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF))
    (t : Nat) (u v : Fin n) :
    (Synchronous.delivery (protocol (joinedMask G D F w))
        (runJoined G D F w t) u v).isSome = true ↔
      (joinedForest G D F w).parent v = some u ∧
      t = (joinedForest G D F w).depth u := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_delivery_isSome_iff
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic t u v
```

<a id="synchronous-mst-iteration"></a>

## §4.4 · How do repeated fragments form a minimum spanning tree?

The first phase starts from singleton fragments. Each phase selects outgoing edges, notifies their endpoints and builds the next rooted forest.

#### iterForest_fragment_card_ge_min

While the forest has several components, each joins at least one other component.

[Lean source](../DistributedAlgorithms/SyncMSTIteration.lean#L423)

```lean
/-- Every fragment after `k` stages has cardinality at least `min n (2 ^ k)`. -/
theorem iterForest_fragment_card_ge_min [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) (v : Fin n) :
    min n (2 ^ k) ≤ (oldFragment (iterForest G w k) ((iterForest G w k).label v)).card := by
  rcases (stageInvariant connected distinct k).fragmentBound with hterm | hsize
  · have hEq : oldFragment (iterForest G w k) ((iterForest G w k).label v) = Finset.univ := by
      ext x
      simp [oldFragment, hterm x v]
    rw [hEq, Finset.card_fin]
    exact min_le_left n (2 ^ k)
  · exact Nat.le_trans (min_le_right n (2 ^ k)) (hsize v)
```

#### syncMST_log2

The edges selected by the verified stages retain their cut certificates as the forest grows.

[Lean source](../DistributedAlgorithms/SyncMSTIteration.lean#L710)

```lean
/-- Main logarithmic-stage end-to-end theorem at `k = Nat.log2 n`.
Running `Nat.log2 n` stages of `iterForest G w` starting from `singletonForest n`
produces a terminal valid forest whose parent graph is a cut-certified minimum
spanning tree of `G`, charging only active stages:
- active rounds `≤ Nat.log2 n * (3 * n)`,
- actual occupied message slots `≤ Nat.log2 n * (directedEdgeCount G + 3 * n)`. -/
theorem syncMST_log2 [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) :
    let k := Nat.log2 n
    let F := iterForest G w k
    let hF := iterForest_valid connected distinct k
    IsTerminal F ∧
      GHS.HasLightestCuts G w (parentGraph hF) ∧
      (parentGraph hF).IsAcyclic ∧
      (parentGraph hF).Connected ∧
      GHS.IsMinimumTree G w (parentGraph hF) ∧
      iterRounds G w k ≤ k * (3 * n) ∧
      iterMessages G w k ≤ k * (directedEdgeCount G + 3 * n) :=
  syncMST_of_lt_two_pow_succ connected distinct (lt_two_pow_log2_succ n)
```

#### iterMessages_le

The proof sums the occupied message slots in selection, notification and rerooting.

[Lean source](../DistributedAlgorithms/SyncMSTIteration.lean#L551)

```lean
/-- Cumulative actual occupied message slots over `k` active stages are bounded
by `k * (directedEdgeCount G + 3 * n)`. -/
theorem iterMessages_le [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    iterMessages G w k ≤ k * (directedEdgeCount G + 3 * n) := by
  induction k with
  | zero =>
    simp [iterMessages]
  | succ k ih =>
    have hInv := stageInvariant connected distinct k
    have hstep :
        stepMessages G w (iterForest G w k) ≤ directedEdgeCount G + 3 * n :=
      stepMessages_le connected distinct hInv.valid hInv.certified
    calc
      iterMessages G w (k + 1)
          = iterMessages G w k + stepMessages G w (iterForest G w k) := rfl
      _ ≤ k * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 3 * n) :=
        Nat.add_le_add ih hstep
      _ = (k + 1) * (directedEdgeCount G + 3 * n) := by rw [Nat.add_mul, Nat.one_mul]
```

<a id="synchronous-mst-termination"></a>

## §4.4 · How does each process know when to stop building the MST?

In a connected network, the spanning fragment's root receives no outgoing candidate. The notification phase carries that empty result down the parent tree.

#### parent_delivery_downcast_none_iff

The notification run carries the root's empty selection on each parent-to-child tree edge.

[Lean source](../DistributedAlgorithms/SyncMSTTermination.lean#L197)

```lean
/-- Every nonroot `v` with parent `p` receives an actual `Msg.downcast none` delivery from
`p` at clock `F.depth p` if and only if the forest is terminal. -/
theorem parent_delivery_downcast_none_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) {v p : Fin n} (hp : F.parent v = some p) :
    Synchronous.delivery (SyncMSTNotify.protocol (edgeMask G) D)
      (SyncMSTNotify.runNotify G D F w (F.depth p)) p v =
      some (SyncMSTNotify.Msg.downcast none) ↔ IsTerminal F := by
  rw [parent_delivery_at_depth hF w hp]
  constructor
  · intro h
    injection h with hmsg
    injection hmsg with hsel
    exact (selected_label_none_iff_terminal hF w connected p).mp hsel
  · intro hterm
    rw [(selected_label_none_iff_terminal hF w connected p).mpr hterm]
```

#### stopped_iff

Only at or after the scheduled depth can a process interpret the empty report as a stop decision.

[Lean source](../DistributedAlgorithms/SyncMSTTermination.lean#L127)

```lean
/-- Exact characterization of the process-local stopping bit at every clock `t` and
vertex `v`: `stopped G D F w t v = true` iff vertex `v` has reached its scheduled
downcast clock `F.depth v ≤ t` and the forest is terminal. -/
theorem stopped_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (t : Nat) (v : Fin n) :
    stopped G D F w t v = true ↔ F.depth v ≤ t ∧ IsTerminal F := by
  unfold stopped localStop
  rw [SyncMSTNotify.runNotify_depth, SyncMSTNotify.runNotify_clock,
      SyncMSTNotify.report_timing hF w t v]
  by_cases ht : F.depth v ≤ t
  · have hdec : decide (F.depth v ≤ t) = true := by simp [ht]
    rw [if_pos ht, hdec, Bool.true_and]
    constructor
    · intro hnone
      have hsel : selected G D F w (F.label v) = none := by
        cases h : selected G D F w (F.label v) with
        | none => rfl
        | some _ =>
          rw [h] at hnone
          cases hnone
      exact ⟨ht, (selected_label_none_iff_terminal hF w connected v).mp hsel⟩
    · rintro ⟨_, hterm⟩
      rw [(selected_label_none_iff_terminal hF w connected v).mpr hterm]
      rfl
  · have hdec : decide (F.depth v ≤ t) = false := by simp [ht]
    rw [hdec, Bool.false_and]
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (ht h.1)
```

#### syncMST_local_log2_succ

Local decisions preserve the certified forest after the terminal notification.

[Lean source](../DistributedAlgorithms/SyncMSTTermination.lean#L966)

```lean
/-- Main end-to-end theorem for process-local termination at boundary `Nat.log2 n + 1`:
starting from `initConfig n` without any global `allLabelsEqual` guard in the executable
transitions, within at most `Nat.log2 n + 1` phase boundaries every vertex has locally
halted (`done v = true`), the forest agrees with `iterForest G w (Nat.log2 n)`, its
parent graph is a cut-certified minimum spanning tree of `G`, and total rounds and
actual occupied message slots satisfy:
- `localIterRounds G w (Nat.log2 n + 1) ≤ Nat.log2 n * (3 * n) + 2 * n`,
- `localIterMessages G w (Nat.log2 n + 1) ≤ Nat.log2 n * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 2 * n)`. -/
theorem syncMST_local_log2_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) :
    let k := Nat.log2 n
    let cfg := iterLocal G w (k + 1)
    let hF := iterLocal_valid connected distinct (k + 1)
    (∀ v : Fin n, cfg.done v = true) ∧
      cfg.forest = iterForest G w k ∧
      IsTerminal cfg.forest ∧
      GHS.HasLightestCuts G w (parentGraph hF) ∧
      (parentGraph hF).IsAcyclic ∧
      (parentGraph hF).Connected ∧
      GHS.IsMinimumTree G w (parentGraph hF) ∧
      localIterRounds G w (k + 1) ≤ k * (3 * n) + 2 * n ∧
      localIterMessages G w (k + 1) ≤
        k * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 2 * n) := by
  dsimp only
  have hMain := syncMST_log2 connected distinct
  dsimp only at hMain
  rcases hMain with ⟨hTerm, hCuts, hAcyc, hConn, hMST, _, _⟩
  have hStop := localIter_of_terminal_ge connected distinct hTerm (Nat.le_refl (Nat.log2 n + 1))
  rcases hStop with ⟨hDone, hFor, _, _, hRounds, hMsgs⟩
  have hGraph :
      parentGraph (iterLocal_valid connected distinct (Nat.log2 n + 1)) =
        parentGraph (iterForest_valid connected distinct (Nat.log2 n)) :=
    parentGraph_congr _ _ hFor
  refine ⟨hDone, hFor, ?_, ?_, ?_, ?_, ?_, hRounds, hMsgs⟩
  · rwa [hFor]
  · rwa [hGraph]
  · rwa [hGraph]
  · rwa [hGraph]
  · rwa [hGraph]
```

<a id="synchronous-mst-rejection"></a>

## §4.4 · How does remembering rejected edges reduce MST traffic?

A process tests its remaining incident edges in order of weight. A reply identifies whether a port reaches outside the fragment.

#### phase_local_minimum

Each process waits for the tested neighbor's reply and remembers a same-fragment rejection.

[Lean source](../DistributedAlgorithms/SyncMSTRejection.lean#L828)

```lean
/-- Main single-phase correctness theorem: under a sound rejection record and
distinct edge weights, the persistent-rejection search produces the exact same
local best crossing candidate as round 1 of `SyncMSTMinimum.runPhase`. -/
theorem phase_local_minimum {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    searchBest G F w rej v = (SyncMSTMinimum.runPhase G D F w 1 v).best := by
  cases h1 : searchBest G F w rej v with
  | none =>
    symm
    exact (SyncMSTMinimum.round1_none_iff (D := D) w v).mpr
      ((searchBest_none_iff hRej v).mp h1)
  | some c₁ =>
    cases h2 : (SyncMSTMinimum.runPhase G D F w 1 v).best with
    | none =>
      have hall := (SyncMSTMinimum.round1_none_iff (D := D) w v).mp h2
      obtain ⟨hsrc, hadj, hlbl, _⟩ := searchBest_sound hRej h1
      subst hsrc
      exact False.elim (hlbl (hall c₁.dst hadj))
    | some c₂ =>
      obtain ⟨hsrc₁, hadj₁, hlbl₁, hw₁⟩ := searchBest_sound hRej h1
      obtain ⟨hsrc₂, hadj₂, hlbl₂, hw₂⟩ := SyncMSTMinimum.round1_sound w h2
      have hadj₁' : G.Adj v c₁.dst := hsrc₁ ▸ hadj₁
      have hadj₂' : G.Adj v c₂.dst := hsrc₂ ▸ hadj₂
      have hlbl₁' : F.label c₁.dst ≠ F.label v := hsrc₁ ▸ hlbl₁
      have hlbl₂' : F.label c₂.dst ≠ F.label v := hsrc₂ ▸ hlbl₂
      have hle₁ : w s(v, c₁.dst) ≤ w s(v, c₂.dst) := by
        have hle := searchBest_minimal hRej h1 hadj₂' hlbl₂'
        rwa [hw₁, hsrc₁] at hle
      have hle₂ : w s(v, c₂.dst) ≤ w s(v, c₁.dst) := by
        have hle := SyncMSTMinimum.round1_minimal w h2 hadj₁' hlbl₁'
        rwa [hw₂, hsrc₂] at hle
      have heqW : w s(v, c₁.dst) = w s(v, c₂.dst) := le_antisymm hle₁ hle₂
      have hsym : s(v, c₁.dst) = s(v, c₂.dst) :=
        distinct (G.mem_edgeSet.mpr hadj₁') (G.mem_edgeSet.mpr hadj₂') heqW
      have hdst : c₁.dst = c₂.dst := by
        rcases Sym2.eq_iff.mp hsym with ⟨_, hd⟩ | ⟨hvc₂, _⟩
        · exact hd
        · exact False.elim (G.ne_of_adj hadj₂' hvc₂)
      cases c₁
      cases c₂
      dsimp only at hsrc₁ hsrc₂ hdst hw₁ hw₂
      subst hsrc₁
      subst hsrc₂
      subst hdst
      rw [hw₁, hw₂]
```

#### phases_message_bound

Fragments only join, so a recorded internal port needs no further test. Each process can have at most one of its outgoing probes accepted per phase.

[Lean source](../DistributedAlgorithms/SyncMSTRejection.lean#L1237)

```lean
/-- Main cumulative message bound: starting from an empty rejection table, `phases`
search phases occupy at most `2 * (directedEdgeCount G + phases * n)` request/reply slots. -/
theorem phases_message_bound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (Fs : Nat → Forest n) (phases : Nat) :
    phasesMessages G w Fs phases ≤ 2 * (directedEdgeCount G + phases * n) := by
  have hpot := phasesMessages_le_potential (G := G) w Fs phases
  have hrej : rejectedCount (phaseRejected G w Fs phases) ≤ directedEdgeCount G :=
    rejectedCount_le_directedEdgeCount (phaseRejected_adj w Fs phases)
  omega
```

#### syncMST_rejection_log2_succ

Ordered tests feed the existing report and notification stages, preserving the certified result while reducing occupied message slots.

[Lean source](../DistributedAlgorithms/SyncMSTRejection.lean#L1559)

```lean
/-- The optimized run halts locally with a minimum spanning tree. Its actual
occupied message slots include both the probe traffic and the subsequent tree
protocols. -/
theorem syncMST_rejection_log2_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {w : Sym2 (Fin n) → W}
    (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet) :
    let k := Nat.log2 n + 1
    let s := probeRun G w k
    (∀ v, s.localConfig.done v = true) ∧
    (∃ hF : ValidForest G (stageDepth n) s.localConfig.forest,
      GHS.IsMinimumTree G w (parentGraph hF)) ∧
    s.rounds ≤ k * (5 * n) ∧
    s.messages ≤ 2 * directedEdgeCount G + k * (5 * n) := by
  dsimp only
  have hBase := syncMST_local_log2_succ connected distinct
  dsimp only at hBase
  obtain ⟨hd, _, _, _, _, _, hmst, _, _⟩ := hBase
  obtain ⟨heq, hs, hr, hm⟩ := probeRun_invariant connected distinct (Nat.log2 n + 1)
  have hedge := rejectedCount_le_directedEdgeCount (fun v u hu => (hs v u hu).1)
  refine ⟨?_, ?_, hr, by omega⟩
  · simpa only [heq] using hd
  · rw [heq]
    exact ⟨iterLocal_valid connected distinct (Nat.log2 n + 1), hmst⟩
```

<a id="synchronous-mst-election"></a>

## §4.4 · How can the synchronous MST algorithm break ties and elect a leader?

When two edges have the same weight, each endpoint uses the ordered pair of endpoint identifiers to break the tie consistently.

#### liftedWeight_injective

Both endpoints compare the same key: the original weight, then the smaller and larger endpoint identifiers.

[Lean source](../DistributedAlgorithms/SyncMSTElection.lean#L111)

```lean
/-- Injectivity of `uid` implies injectivity of the entire lexicographic lifted key
on `Sym2 (Fin n)`, even when original edge weights `w` have arbitrary ties. -/
theorem liftedWeight_injective {n : Nat} {W : Type}
    (w : Sym2 (Fin n) → W) {uid : Fin n → Nat}
    (huid : Function.Injective uid) :
    Function.Injective (liftedWeight w uid) := by
  intro e₁ e₂ h
  have hkey : edgeUidKey uid e₁ = edgeUidKey uid e₂ :=
    congrArg (fun x => (ofLex x).2) h
  exact edgeUidKey_injective huid hkey
```

#### isMinimumTree_of_lifted

The first coordinate of the sum of the keys is exactly the sum of original edge weights.

[Lean source](../DistributedAlgorithms/SyncMSTElection.lean#L156)

```lean
/-- Any minimum spanning tree for the lexicographically lifted weights is a minimum
spanning tree for the original (possibly tied) edge weights `w`. -/
theorem isMinimumTree_of_lifted {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W]
    {G T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (hMST : GHS.IsMinimumTree G (liftedWeight w uid) T) :
    GHS.IsMinimumTree G w T := by
  refine ⟨hMST.1, fun U hU => ?_⟩
  rw [← weightProj_weight w uid T, ← weightProj_weight w uid U]
  exact weightProj_mono (hMST.2 U hU)
```

#### syncMST_election_log2_succ

Each halted process checks its own parent pointer. The root declares itself leader and every other process declares itself a nonleader.

[Lean source](../DistributedAlgorithms/SyncMSTElection.lean#L318)

```lean
/-- End-to-end synchronous optimized MST and leader election theorem for arbitrary
(including tied) input edge weights `w` in any linearly ordered cancellative commutative
additive monoid `W`, on any connected graph with injective natural UIDs.

By phase boundary `k = Nat.log2 n + 1`:
1. Every vertex halts locally (`done = true`).
2. The forest is globally terminal (`IsTerminal`).
3. The final valid spanning forest defines a minimum spanning tree for the original
   edge weights `w`.
4. There is a unique elected leader `r` (the algorithm's final root / common stable
   label) outputting `some true`, and every other vertex outputs `some false`.
5. The execution remains completely frozen for all subsequent phase boundaries.
6. Rounds are at most `(Nat.log2 n + 1) * (5 * n)` and messages are at most
   `2 * directedEdgeCount G + (Nat.log2 n + 1) * (5 * n)`. -/
theorem syncMST_election_log2_succ {n : Nat} {W : Type}
    [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {uid : Fin n → Nat}
    (connected : G.Connected) (huid : Function.Injective uid) :
    let k := Nat.log2 n + 1
    let s := mstElectionRun G w uid k
    (∀ v : Fin n, s.localConfig.done v = true) ∧
    IsTerminal s.localConfig.forest ∧
    (∃ hF : ValidForest G (stageDepth n) s.localConfig.forest,
      GHS.IsMinimumTree G w (parentGraph hF)) ∧
    (∃ r : Fin n,
      (∀ v : Fin n, s.localConfig.forest.label v = r) ∧
      electionOutput G w uid k r = some true ∧
      (∀ v : Fin n, v ≠ r → electionOutput G w uid k v = some false) ∧
      (∀ v : Fin n, electionOutput G w uid k v = some true ↔ v = r)) ∧
    (∀ more : Nat, mstElectionRun G w uid (k + more) = s) ∧
    s.rounds ≤ k * (5 * n) ∧
    s.messages ≤ 2 * directedEdgeCount G + k * (5 * n) := by
  dsimp only
  have hInj : Set.InjOn (liftedWeight w uid) G.edgeSet :=
    liftedWeight_injOn G w huid
  have hRej := syncMST_rejection_log2_succ connected hInj
  dsimp only at hRej
  obtain ⟨hDone, ⟨hF, hMST_lifted⟩, hRounds, hMsgs⟩ := hRej
  have hBase := syncMST_local_log2_succ connected hInj
  dsimp only at hBase
  obtain ⟨_, _, hTerm_iter, _, _, _, _, _, _⟩ := hBase
  have hEq : (mstElectionRun G w uid (Nat.log2 n + 1)).localConfig =
      iterLocal G (liftedWeight w uid) (Nat.log2 n + 1) :=
    probeRun_boundary_eq connected hInj (Nat.log2 n + 1)
  have hTerm : IsTerminal (mstElectionRun G w uid (Nat.log2 n + 1)).localConfig.forest := by
    rw [hEq]
    exact hTerm_iter
  have hMST : GHS.IsMinimumTree G w (parentGraph hF) :=
    isMinimumTree_of_lifted hMST_lifted
  have : Nonempty (Fin n) := connected.nonempty
  have hElect := localElectionOutput_unique_of_valid_terminal hDone hF hTerm
  refine ⟨hDone, hTerm, ⟨hF, hMST⟩, hElect, ?_, hRounds, hMsgs⟩
  intro more
  exact mstElectionRun_frozen connected huid more
```

<a id="synchronous-luby-mis"></a>

## §4.5 · Why does a completed LubyMIS run produce a maximal independent set?

Each process compares its sampled priority with its active neighbors. A strict local winner joins the set, and its active neighbors withdraw.

#### phase_boundary_summary

Active processes exchange priorities, then send winner notices and loser notices. Survivors update their neighbor lists from the notices.

[Lean source](../DistributedAlgorithms/SyncLubyMIS.lean#L1778)

```lean
/-- Master reusable phase-boundary theorem for arbitrary tapes on any finite undirected loopless
Boolean graph. -/
theorem phase_boundary_summary {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) :
    PhaseBoundarySummary edge tape k where
  boundary_matches := boundary_refinement hG tape k
  remaining_undirectedLoopless := remainingEdge_undirectedLoopless hG (activeAt edge tape k)
  active_ports v u hAv := by
    have ⟨_, _, hports⟩ := (boundary_refinement hG tape k v).1 hAv
    rw [hports u]
    unfold remainingEdgeAt remainingEdge
    rw [hAv]
    rfl
  winners_spec v :=
    phaseWinner_eq_true_iff_remainingEdge edge (activeAt edge tape k) (tape (3 * k)) v
  losers_spec v :=
    phaseLoser_eq_true_iff_remainingEdge edge (activeAt edge tape k) (tape (3 * k)) v
  next_active_spec v :=
    nextActive_eq_true_iff edge (activeAt edge tape k) (tape (3 * k)) v
  next_remaining_edge_spec u v :=
    remainingEdge_nextActive_eq_true_iff edge (activeAt edge tape k) (tape (3 * k)) u v
  decision_eq_spec v := decision_boundary_eq_spec hG tape k v
  decision_none_iff_active v := by
    rw [decision_boundary_eq_spec hG tape k v]
    exact (phaseSpec_invariant hG tape k).dec_none_iff_active v
  next_decision_spec v := by
    rw [decision_boundary_eq_spec hG tape (k + 1) v]
    change nextDecision edge (activeAt edge tape k) (tape (3 * k))
      (specDecisionAt edge tape k) v =
      nextDecision edge (activeAt edge tape k) (tape (3 * k))
      (decision edge tape (3 * k)) v
    unfold nextDecision
    rw [decision_boundary_eq_spec hG tape k v]
  selected_independent := decision_boundary_independent hG tape k
  rejected_dominated := decision_boundary_rejected_dominated hG tape k
```

#### decision_independent

A process joins only if its sampled priority exceeds every received priority. Equal priorities may leave both neighbors active.

[Lean source](../DistributedAlgorithms/SyncLubyMIS.lean#L1633)

```lean
/-- At any round `t`, retained winners (`some true`) form an independent set. -/
theorem decision_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (t : Nat) :
    IsIndependentSet edge (selectedAt edge tape t) := by
  intro u v hu hv
  have hu' := (selectedAt_eq_true_iff edge tape t u).mp hu
  have hv' := (selectedAt_eq_true_iff edge tape t v).mp hv
  rw [decision_eq_phase_boundary hG tape t u] at hu'
  rw [decision_eq_phase_boundary hG tape t v] at hv'
  exact decision_boundary_independent hG tape (t / 3) u v
    ((selectedAt_eq_true_iff _ _ _ _).mpr hu')
    ((selectedAt_eq_true_iff _ _ _ _).mpr hv')
```

#### decision_maximal_independent

Every process that drops out without joining has a neighbor that joined. When all processes have decided, the selected vertices form a maximal independent set.

[Lean source](../DistributedAlgorithms/SyncLubyMIS.lean#L1698)

```lean
/-- If all decisions are present at any round `t`, the selected output is a maximal
independent set. -/
theorem decision_maximal_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (t : Nat)
    (hall : ∀ v : Fin n, (decision edge tape t v).isSome = true) :
    IsMaximalIndependentSet edge (selectedAt edge tape t) := by
  refine ⟨decision_independent hG tape t, fun v hnsel => ?_⟩
  cases hdec : decision edge tape t v with
  | none =>
    have hsome := hall v
    rw [hdec] at hsome
    exact Bool.noConfusion hsome
  | some b =>
    cases b with
    | true =>
      have hsel : selectedAt edge tape t v = true :=
        (selectedAt_eq_true_iff edge tape t v).mpr hdec
      rw [hnsel] at hsel
      exact Bool.noConfusion hsel
    | false =>
      have ⟨u, huv, hu⟩ := decision_rejected_dominated hG tape t v hdec
      exact ⟨u, huv, (selectedAt_eq_true_iff edge tape t u).mpr hu⟩
```

<a id="synchronous-luby-mis-progress"></a>

## §4.5 · Why does LubyMIS finish in logarithmic expected rounds?

Fresh, independent uniform priorities remove a constant fraction of the live edges in expectation. Even when a particular stage stalls on a tie, the probability of an unfinished run drops geometrically after enough stages.

#### expected_remaining_edges_contract

Each endpoint benefits from a neighbor whose priority strictly exceeds every other priority in the union of their active neighborhoods. The bound includes ties in the finite sample space.

[Lean source](../DistributedAlgorithms/SyncLubyMISProgress.lean#L674)

```lean
/-- Uniform one-phase expected edge contraction on the actual strict finite-priority phase.
Every priority draw in `Fin n → Priority n` is sampled uniformly and independently (preserving ties),
and the expected number of remaining directed edges contracts by at least a constant factor `3 / 4`. -/
theorem expected_remaining_edges_contract {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (active : Fin n → Bool) :
    expectedOnePhase (fun prio =>
      (remainingEdgeCount edge (nextActive edge active prio) : ℝ)) ≤
    (3 / 4 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
  by_cases hM : remainingEdgeCount edge active = 0
  · have hzero : ∀ prio : Fin n → Priority n,
        (remainingEdgeCount edge (nextActive edge active prio) : ℝ) = 0 := by
      intro prio
      have hadd := remainingEdgeCount_nextActive_add_removed edge active prio
      have hrem0 : remainingEdgeCount edge (nextActive edge active prio) = 0 := by omega
      simp [hrem0]
    have hfun : (fun prio : Fin n → Priority n =>
        (remainingEdgeCount edge (nextActive edge active prio) : ℝ)) = fun _ => 0 :=
      funext hzero
    rw [hfun, expectedOnePhase_const, hM]
    norm_num
  · have hMpos : 0 < remainingEdgeCount edge active := Nat.pos_of_ne_zero hM
    have hn : 2 ≤ n := two_le_of_remainingEdgeCount_pos hG hMpos
    let T : ℝ :=
      ∑ v : Fin n, ∑ u ∈ activeNeighbors edge active v,
        (activeDegree edge active v : ℝ) /
          (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
    have hT1 :
        T = ∑ v : Fin n, ∑ u : Fin n,
          if remainingEdge edge active v u = true then
            (activeDegree edge active v : ℝ) /
              (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [activeNeighbors, Finset.sum_filter]
    have hT2 :
        T = ∑ v : Fin n, ∑ u : Fin n,
          if remainingEdge edge active v u = true then
            (activeDegree edge active u : ℝ) /
              (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
          else 0 := by
      rw [hT1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [(remainingEdge_undirectedLoopless hG active).symm u v,
        add_comm (activeDegree edge active u : ℝ)]
    have hT_eq : T = (1 / 4 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
      have hTadd : T + T = (1 / 2 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
        calc
          T + T =
              (∑ v : Fin n, ∑ u : Fin n,
                if remainingEdge edge active v u = true then
                  (activeDegree edge active v : ℝ) /
                    (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
                else 0) +
              (∑ v : Fin n, ∑ u : Fin n,
                if remainingEdge edge active v u = true then
                  (activeDegree edge active u : ℝ) /
                    (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
                else 0) := by rw [← hT1, ← hT2]
          _ = ∑ v : Fin n, ∑ u : Fin n,
                if remainingEdge edge active v u = true then (1 / 2 : ℝ) else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hvu : remainingEdge edge active v u = true
              · rw [ite_eq_left hvu, ite_eq_left hvu, ite_eq_left hvu, ← add_div]
                have hdv : 0 < activeDegree edge active v :=
                  Finset.card_pos.mpr ⟨u, (mem_activeNeighbors edge active v u).mpr hvu⟩
                have hsum_pos :
                    (0 : ℝ) < (activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ) := by
                  have h1 : (0 : ℝ) < (activeDegree edge active v : ℝ) := Nat.cast_pos.mpr hdv
                  have h2 : (0 : ℝ) ≤ (activeDegree edge active u : ℝ) := Nat.cast_nonneg _
                  linarith
                have hmul := div_mul_self_of_ne_zero
                  (a := (activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ))
                  (b := 2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
                  (by linarith)
                nlinarith
              · rw [ite_eq_right hvu, ite_eq_right hvu, ite_eq_right hvu, add_zero]
          _ = (1 / 2 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
              unfold remainingEdgeCount
              rw [Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hvu : remainingEdge edge active v u = true <;> simp [hvu]
      linarith
    have hT_le_removed :
        T ≤ expectedOnePhase (fun prio => (removedEdgeCount edge active prio : ℝ)) := by
      have hstep1 :
          T ≤ ∑ v : Fin n, ∑ u ∈ activeNeighbors edge active v,
            (activeDegree edge active v : ℝ) *
              expectedOnePhase (fun prio =>
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u hu => ?_
        have huS : u ∈ pairNeighborhood edge active v u := Finset.mem_union_left _ hu
        have hSD : (pairNeighborhood edge active v u).card ≤
            activeDegree edge active v + activeDegree edge active u :=
          Finset.card_union_le _ _
        have hprob := strictTop_expected_ge hn (pairNeighborhood edge active v u) huS hSD
        rw [Nat.cast_add] at hprob
        have hdv_nonneg : (0 : ℝ) ≤ (activeDegree edge active v : ℝ) := Nat.cast_nonneg _
        calc
          (activeDegree edge active v : ℝ) /
              (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
            = (activeDegree edge active v : ℝ) *
                ((1 : ℝ) /
                  (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))) := by
                rw [mul_one_div]
          _ ≤ (activeDegree edge active v : ℝ) *
                expectedOnePhase (fun prio =>
                  if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) :=
                mul_le_mul_of_nonneg_left hprob hdv_nonneg
      have hstep2 :
          (∑ v : Fin n, ∑ u ∈ activeNeighbors edge active v,
            (activeDegree edge active v : ℝ) *
              expectedOnePhase (fun prio =>
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0)) =
          expectedOnePhase (fun prio =>
            ∑ v : Fin n, (activeDegree edge active v : ℝ) *
              ∑ u ∈ activeNeighbors edge active v,
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) := by
        rw [expectedOnePhase_finset_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [expectedOnePhase_mul_left, expectedOnePhase_finset_sum, Finset.mul_sum]
      have hstep3 :
          expectedOnePhase (fun prio =>
            ∑ v : Fin n, (activeDegree edge active v : ℝ) *
              ∑ u ∈ activeNeighbors edge active v,
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) ≤
          expectedOnePhase (fun prio => (removedEdgeCount edge active prio : ℝ)) := by
        refine expectedOnePhase_mono fun prio => ?_
        calc
          (∑ v : Fin n, (activeDegree edge active v : ℝ) *
              ∑ u ∈ activeNeighbors edge active v,
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0)
            ≤ ∑ v : Fin n, (activeDegree edge active v : ℝ) *
                (if nextActive edge active prio v = false then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun v _ => ?_
              exact mul_le_mul_of_nonneg_left
                (sum_strictTop_le_withdrawn hG active prio v) (Nat.cast_nonneg _)
          _ = ((∑ v : Fin n,
                if nextActive edge active prio v = false then activeDegree edge active v else 0 : Nat) : ℝ) := by
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              split_ifs <;> simp
          _ ≤ (removedEdgeCount edge active prio : ℝ) := by
              exact_mod_cast sum_withdrawn_degree_le_removedEdgeCount edge active prio
      exact le_trans hstep1 (by rw [hstep2]; exact hstep3)
    have hbal :
        expectedOnePhase (fun prio =>
            (remainingEdgeCount edge (nextActive edge active prio) : ℝ)) +
          expectedOnePhase (fun prio => (removedEdgeCount edge active prio : ℝ)) =
        (remainingEdgeCount edge active : ℝ) := by
      rw [← expectedOnePhase_add]
      have hfun :
          (fun prio : Fin n → Priority n =>
            (remainingEdgeCount edge (nextActive edge active prio) : ℝ) +
              (removedEdgeCount edge active prio : ℝ)) =
          fun _ => (remainingEdgeCount edge active : ℝ) := by
        funext prio
        exact_mod_cast remainingEdgeCount_nextActive_add_removed edge active prio
      rw [hfun, expectedOnePhase_const]
    linarith
```

#### undecided_probability_bound

Each phase uses fresh priorities. Iterating the one-phase contraction bounds the chance of a remaining edge. One more phase decides all isolated survivors.

[Lean source](../DistributedAlgorithms/SyncLubyMISProgress.lean#L1213)

```lean
/-- After one last phase for isolated survivors, the chance of an unfinished run
is bounded by a geometrically decreasing multiple of the square of the roster size. -/
theorem undecided_probability_bound {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) (k : ℕ) :
    uniformPriorityTape n (unfinishedAt edge (k + 1)) ≤ (↑(n * n) : ℝ≥0∞) * edgeContractionFactor ^ k :=
  geometric_tail_of_contraction hG (expected_remaining_edges_contract_measure hG) k
```

#### almost_sure_maximal_independent_set

The chance that some process is still undecided tends to zero. At the first completed boundary, the selected vertices form a maximal independent set.

[Lean source](../DistributedAlgorithms/SyncLubyMISProgress.lean#L1220)

```lean
/-- With independent uniform finite priorities, almost every tape eventually
produces decisions at all nodes and a maximal independent set. -/
theorem almost_sure_maximal_independent_set {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) :
    ∀ᵐ t ∂uniformPriorityTape n, ∃ k,
      (∀ v, decision edge t (3 * k) v ≠ none) ∧
      IsMaximalIndependentSet edge (selectedAt edge t (3 * k)) :=
  succeeds_almost_surely_of_tail hG edgeContractionFactor decay_lt_one (n * n)
    (undecided_probability_bound hG)
```

#### expected_rounds_log_bound

Sum the probabilities of an unfinished stage and count three rounds per stage. Once the geometric bound falls below one, the remaining tail sums to a constant.

[Lean source](../DistributedAlgorithms/SyncLubyMISProgress.lean#L1230)

```lean
/-- Expected physical rounds are at most `3 * (6 * ⌈log₂ n⌉ + 5)`. -/
theorem expected_rounds_log_bound {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) :
    (∫⁻ t, terminationRounds edge t ∂uniformPriorityTape n) ≤
      3 * ((↑(6 * Nat.clog 2 n + 1) : ℝ≥0∞) + 4) :=
  expected_rounds_log_of_tail hG (undecided_probability_bound hG)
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

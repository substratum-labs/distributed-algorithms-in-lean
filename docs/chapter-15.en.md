# Chapter 15 · Algorithms without a common clock

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Asynchronous ring leader election (LCR, Hirschberg–Sinclair, Peterson, and Burns's Ω(n log n) lower bound), general-network election, spanning trees and broadcast-ack, shortest paths (Bellman–Ford, layered BFS, and multi-epoch hybrid BFS with edge-independent parallel critical-path timing), and the Gallager–Humblet–Spira minimum spanning tree algorithm with O(N log N + |E|) packets and operational elapsed-time bounds.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/15"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 451 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[15.1.1 · Asynchronous LCR](#section-15-1) · [15.1.1 · Counting sends without rounds](#section-15-2) · [15.1.1 · Linear time under task deadlines](#section-15-3) · [15.1.2 · Safety of Hirschberg–Sinclair](#section-15-4) · [15.1.2 · Fair progress and unique election](#section-15-5) · [15.1.2 · Message bound on actual executions](#section-15-6) · [15.1.3 · Peterson's FIFO histories and phase contraction](#section-15-7) · [15.1.3 · Constructing the streams and bounding messages](#section-15-8) · [15.1.3 · Fair election and the maximum candidate](#section-15-9) · [15.1.3 · Linear time under task deadlines](#section-15-10) · [15.1.4 · Open lines and delayed boundary deliveries](#section-15-11) · [15.1.4 · Why some join forces more sends](#section-15-12) · [15.1.4 · The worst-case bound at every ring size](#section-15-13) · [15.2 · General-network leader election](#section-15-14) · [15.3 · First-arrival spanning trees](#section-15-15) · [15.3 · Broadcast and return aggregation](#section-15-16) · [15.3 · Linear broadcast and aggregation time](#section-15-17) · [15.3 · Election without diameter knowledge](#section-15-18) · [15.4 · Asynchronous Bellman–Ford](#section-15-19) · [15.4 · Breadth-first distances](#section-15-20) · [15.4 · Acyclic shortest parent routes](#section-15-21) · [15.4 · Finite-prefix message bounds](#section-15-22) · [15.4 · Exponential weighted message cost](#section-15-23) · [15.4 · Exponential elapsed time](#section-15-24) · [15.4 · Shortest-distance deadlines](#section-15-25) · [15.4 · Detecting completion](#section-15-26) · [15.4 · Layered breadth-first search](#section-15-27) · [15.4 · Layered BFS message bound](#section-15-28) · [15.4 · Layered BFS elapsed time](#section-15-29) · [15.4 · A bounded asynchronous BFS block](#section-15-30) · [15.4 · What the hybrid BFS root report certifies](#section-15-31) · [15.4 · Why the hybrid BFS block eventually reports](#section-15-32) · [15.4 · Register the next block’s parent tree](#section-15-33) · [15.1.2 · Linear time for Hirschberg–Sinclair](#section-15-34) · [15.2 · Shared-FIFO election without diameter knowledge](#section-15-35) · [15.4 · Global shortest-distance notification](#section-15-36) · [15.4 · Multi-epoch hybrid BFS and parallel critical-path time](#section-15-37) · [15.5 · Gallager–Humblet–Spira minimum spanning tree and leader election](#section-15-38) · [15.6–15.7 · Sources and verified variants](#section-15-39)

<a id="section-15-1"></a>

## 15.1.1 · Asynchronous LCR

Each process starts searching and holds only its own identifier in the outgoing queue. Every directed link starts empty. The ring is finite and nonempty, and the one-process ring has a FIFO self-link. A send moves the outgoing head to the next link. A receiver forwards a strictly larger identifier, discards a smaller one, or selects itself when its own identifier comes back. The model latches each announcement so a reported process can never report again. [Inspect the receive rule](../DistributedAlgorithms/IOA/AsyncLCRModel.lean#L28)

With pairwise distinct natural-number identifiers, only a maximum process can announce, even along an unfair execution or one with stops. A carried identifier records a strict clockwise prefix from its origin, with lower identifiers at all intermediate sites. Returning to the origin closes that lap and proves maximality. [Track the route](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L13) [Prove the announcement is safe](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L157) [Prove the announcement cannot recur](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L164)

With no stop events, weak fairness for each node's send and announce tasks and for each link's delivery task ensures that the maximum announces. A particular waiting queue occurrence has finitely many predecessors. Appends go behind it, and each head send removes a predecessor. Link delivery moves it to the next process, which forwards it until it returns. Finite fair executions must end with all tasks disabled, so stopping with the maximum still pending would fail fairness. [Prove eventual head-of-queue work](../DistributedAlgorithms/IOA/AsyncLCRLiveness.lean#L128) [Complete the lap and announce](../DistributedAlgorithms/IOA/AsyncLCRLiveness.lean#L203) [MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=41).

<a id="section-15-2"></a>

## 15.1.1 · Counting sends without rounds

Each identifier starts with enough credit for its own first send and one send at each smaller identifier. The route invariant shows how far it has moved clockwise, so its remaining credit can be read from its current queue and offset. Sending spends one unit, forwarding a delivery preserves the credit, and discarding a delivery can reduce it. [Compute the initial budget](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L15) [Charge a send](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L119) [Preserve credit on forwarding](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L133)

Lean counts the sends in the original interleaved execution. For every finite prefix of any initialized execution with distinct IDs, the send count is at most n(n+1)/2. The bound uses neither fairness nor the absence of stops. It also rules out infinitely many send events. [Bound every prefix](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L301) [Bound send activity over the entire path](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L308)

<a id="section-15-3"></a>

## 15.1.1 · Linear time under task deadlines

On each directed edge, the distance an identifier has traveled from its origin strictly increases along the send history. The edge first sends its local identifier. Later sends come from the filtered FIFO receipt history of the preceding edge. The later of the tracked identifier's arrival and the removal of its predecessors bounds when its service can begin. [Prove the send order](../DistributedAlgorithms/IOA/AsyncLCRHistory.lean#L239) [Locate the service boundary](../DistributedAlgorithms/IOA/AsyncLCRHistory.lean#L361)

The timing theorem uses an admissible Chapter 8 clock. It assumes a fair execution with pairwise distinct identifiers and no stops, a uniform deadline l for each send task and the maximum's announcement task, and a uniform deadline d for each FIFO delivery task. At zero-based offset h, each actual send finishes by h(l+d)+l, and each actual delivery finishes by (h+1)(l+d). The returning maximum completes its lap by n(l+d) and announces by n(l+d)+l. The proof also covers a singleton ring. [Derive the per-event deadlines](../DistributedAlgorithms/IOA/AsyncLCRTime.lean#L142) [Derive the announcement deadline](../DistributedAlgorithms/IOA/AsyncLCRTime.lean#L241) [MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=45).

<a id="section-15-4"></a>

## 15.1.2 · Safety of Hirschberg–Sinclair

A process sends probes to the left and right with a radius that doubles after both replies. A higher identifier discards an outbound probe. A probe that reaches its radius turns into a reply, which follows the reverse direction. Each port has its own FIFO, including on rings where both ports lead to the same neighbor. A send, delivery, phase change, or announcement is a separate event. [Inspect the local transitions](../DistributedAlgorithms/IOA/AsyncHSModel.lean#L73)

The theorem assumes an initialized run on a nonempty ring with pairwise distinct natural-number identifiers. Each outbound probe carries evidence that all intermediate nodes visited so far have smaller identifiers. When the probe returns to its origin, it has completed a lap. This makes any announcement unique and from a maximum. [Track outbound probes](../DistributedAlgorithms/IOA/AsyncHSSafety.lean#L15) [Prove announcement safety](../DistributedAlgorithms/IOA/AsyncHSSafety.lean#L242) [Prove uniqueness](../DistributedAlgorithms/IOA/AsyncHSSafety.lean#L303) [MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=46).

<a id="section-15-5"></a>

## 15.1.2 · Fair progress and unique election

In a run without stops, weak fairness for each port and link delivers any queued occurrence. Each head service removes a predecessor and new arrivals append behind the occurrence. A maximum probe whose radius is shorter than the ring gets a matching reply. One whose radius reaches the ring size returns while still outbound and elects the maximum. In the exact-radius case, the own-identifier test takes precedence over reversing direction. [Deliver a queued occurrence](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L211) [Return a short probe](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L309) [Elect after a complete lap](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L256)

If a short phase is still current when both replies have arrived, its acknowledgements persist. Weak fairness then supplies the phase change or the process is already elected. This reaches a sufficient radius without putting the ring size in the endpoint. Weak fairness of the announcement task supplies the actual output. Together with safety, Lean proves exactly one announcement from the maximum. [Derive short-phase progress](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L551) [Prove the unique actual announcement](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L711)

<a id="section-15-6"></a>

## 15.1.2 · Message bound on actual executions

Both positive replies are needed to start a successor phase. They certify smaller identifiers out to the previous radius in both directions. If the previous radius is 2^k, the rightward arcs of length 2^k+1 for different launchers cannot overlap. Thus at most n/(2^k+1) processes launch that successor phase, and their new probes get a total allowance of at most 8n hops. [Certify what each reply proves](../DistributedAlgorithms/IOA/AsyncHSReplyEvidence.lean#L187) [Bound the actual phase launchers](../DistributedAlgorithms/IOA/AsyncHSReplyEvidence.lean#L383)

Each local or in-transit packet carries credit for the hops it can still make. A send spends one unit and a delivery can only preserve or reduce the remaining credit. Lean adds the sends to the remaining credit over all queues and bounds the result by the initial and later launches. For a nonempty ring with distinct identifiers, this gives at most **4n + 8n ceil(log₂ n)** actual sends in every finite prefix, even with stops or an unfair scheduler. [Track the actual finite prefix](../DistributedAlgorithms/IOA/AsyncHSMessages.lean#L334) [Prove the message bound](../DistributedAlgorithms/IOA/AsyncHSMessages.lean#L383)

<a id="section-15-7"></a>

## 15.1.3 · Peterson's FIFO histories and phase contraction

Each active process starts with a candidate identifier. It forwards its first read and uses the second for comparison. It stays active if the first value exceeds both its candidate and the second value, adopting the first value. A relay forwards every value. An active process selects itself if its first read matches its current candidate. [Inspect the local actions](../DistributedAlgorithms/IOA/AsyncPetersonModel.lean#L35)

The stream theorem assumes a family of proposed link streams whose local evaluations each produce only a prefix of their proposed output. An actual initialized execution without stops matches these evaluations after each process's own internal actions and sends only a prefix of each certified stream. The sum of the stream lengths bounds the actual send count. The checked two-process certificate shows that the node born with ID 3 can adopt 7 and that it is the only node that can announce in this example. [Prove conformance at actual cutoffs](../DistributedAlgorithms/IOA/AsyncPetersonHistory.lean#L318) [Count actual sends](../DistributedAlgorithms/IOA/AsyncPetersonHistory.lean#L469)

For an abstract cyclic phase with distinct candidate values, each survivor has a distinct discarded predecessor. The next phase retains at most half the positions, and the maximum value moves to its successor. [Prove contraction](../DistributedAlgorithms/PetersonPhase.lean#L46) [Preserve the maximum candidate](../DistributedAlgorithms/PetersonPhase.lean#L67) [MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=47).

<a id="section-15-8"></a>

## 15.1.3 · Constructing the streams and bounding messages

For each phase, find the nearest active source of every outgoing link. This gives two passages around the ring. An active process emits its own candidate on the first passage and forwards the first value it read on the second. A relay preserves both values in order. The previous-active-position map is injective on the active positions, so each survivor can be paired with a distinct discarded predecessor. [Build a phase layout](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L290) [Prove the physical phase contraction](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L461)

With distinct identifiers the maximum candidate survives each contraction. A phase with one active process completes the stream construction. Local evaluation of the concatenated phase blocks proves the required stream certificate. Each link has two values per phase, including the final phase. Lean proves that every initialized execution prefix with distinct identifiers and no stops uses at most **2n(ceil(log₂ n)+1)** actual sends. This count applies to arbitrary schedules. [Construct the finite phase sequence](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L602) [Count the actual sends](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L768)

<a id="section-15-9"></a>

## 15.1.3 · Fair election and the maximum candidate

The certificate bounds network and local activity, so weak fairness eventually leaves a state with no enabled tasks. In that state, a local plan whose inputs have already arrived must have run. Its next action, if any, could only be a comparison, since the inbox is empty. A pending comparison would be enabled. [Prove eventual quiescence](../DistributedAlgorithms/IOA/AsyncPetersonProgress.lean#L227) [Realize a local plan from delivered input](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L37)

To see that a quiet state completes every phase, start each first passage at the active nodes' queued candidates and propagate it through the relay segments. Active nodes forward those incoming values to start the second passage. This proves that both complete on actual FIFO links before the phase can be quiet. [Complete the actual streams](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L252)

With distinct candidates, a process's first read cannot match its current candidate while more than one process is active. Contraction preserves the maximum value, so the last active process holds that value. It may have adopted the value from another process. In every fair execution without stops the holder announces, and this is the unique announcement. [Identify the terminal matching candidate](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L681) [Prove the unique actual announcement](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L317)

<a id="section-15-10"></a>

## 15.1.3 · Linear time under task deadlines

Assume a nonempty ring with pairwise distinct identifiers and no stops. Each send, local control, and announcement task has service deadline ℓ. Each channel delivery task has service deadline d. The proof tracks actual occurrences in FIFO order, including earlier sends and deliveries on the same link. [Locate the phase-relative ranks](../DistributedAlgorithms/IOA/AsyncPetersonTimedRanks.lean#L130) [Serve an actual FIFO occurrence](../DistributedAlgorithms/IOA/AsyncPetersonTimedServices.lean#L428)

A backwards path can cross at most four laps in lifted offsets, even when it moves into earlier phases. The proof also counts FIFO rank changes and local event layers, including those that take no physical hop. It obtains the first matching read and then adds one output deadline. [Bound the prerequisite path](../DistributedAlgorithms/IOA/AsyncPetersonTimingGraph.lean#L212) [Accumulate service deadlines](../DistributedAlgorithms/IOA/AsyncPetersonTimingGraph.lean#L221)

The unique announcement occurs by **29n(ℓ + d)**. The same actual occurrence satisfies this bound for the worst admissible clock of a fixed fair execution. [Verify the linear bound](../DistributedAlgorithms/IOA/AsyncPetersonTime.lean#L268) [Take the worst admissible clock](../DistributedAlgorithms/IOA/AsyncPetersonTime.lean#L330)

<a id="section-15-11"></a>

## 15.1.4 · Open lines and delayed boundary deliveries

Every endpoint has the same transition relations. Its identifier affects initialization, and the transition rules use local ports without access to ring size or position. An open line delays receipts on the wraparound edges and leaves each sending action in the history. [Delay deliveries across the cut](../DistributedAlgorithms/IOA/BurnsRingModel.lean#L98)

Embed each line into a contiguous block of a larger ring. A send still updates the queue for the same source and port. Each retained receipt is internal to its block, so it uses the same receiving endpoint after embedding. The first block leaves the second block’s states and outbound queues untouched. [Replay a finite open-line execution](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L194) [Join two open lines to form a ring](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L381)

The joined prefix also delays delivery across its outer cut. Its guaranteed cost is the sum of the two line costs. Opening a seam accounts for the additional sends used in the lower bound. [MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=52) [Add the guaranteed open-line costs](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L461)

<a id="section-15-12"></a>

## 15.1.4 · Why some join forces more sends

Consider three ID-disjoint open lines, each of width 2h and each capable of sending at least c messages. Suppose no ordered join admits a prefix with 2c+h sends. After replaying a prefix with at least c sends from each line, every admissible suffix sends fewer than h messages. That leaves an unused cut on each side of the seam. That isolates the finite effects of the seam. Opening the seam may deliver previously queued packets without adding a send. [Separate the seam from both far halves](../DistributedAlgorithms/IOA/BurnsSeamReplay.lean#L383) [Select and drain a bounded seam execution](../DistributedAlgorithms/IOA/BurnsSeamReplay.lean#L587)

In a closed ring, assemble the appropriate seam histories around the same original lines. The final queues are empty and no process can start a send through local actions alone. Fairness still requires a unique leader, which may have announced earlier. Each of the three two-line rings chooses a winning orientation. The two cyclic orders on the three-line ring can accommodate only one winner each. Thus at least one join permits 2c+h sends. [Find the sole winning seam window](../DistributedAlgorithms/IOA/BurnsJoinedRings.lean#L280) [Increase the send cost by half a line](../DistributedAlgorithms/IOA/BurnsThreeLineJoin.lean#L193)

<a id="section-15-13"></a>

## 15.1.4 · The worst-case bound at every ring size

The protocol is uniform across all nonempty sizes and may use its own natural-number ID through initialization. It assumes a task partition under which each fair stop-free run with distinct IDs elects one process. The theorem places no comparison restriction on IDs. Two different IDs cannot both lack an initiating send, since their silent singleton announcements would replay in a common two-node ring. Pair an infinite sequence of initiating IDs, then group each family into disjoint triples and take a successful join from each triple. [Find infinitely many starting IDs](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L31) [Compute the dyadic send bound](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L176)

For any n ≥ 2, choose the largest dyadic width at most n and place its line into an n-node ring with fresh IDs at the added positions. Its two cut deliveries stay delayed during the chosen prefix. Extending this same prefix fairly keeps its send count at the original cutoff. For some assignment of distinct IDs and some fair stop-free schedule, **8 × sends ≥ n(⌊log₂ n⌋ + 1)** by a finite event cutoff. Each individual send counts at enqueue time. The cutoff may occur after a leader announcement. [Place the witness in any larger ring](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L203) [Witness the bound in a fair execution](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L286)

<a id="section-15-14"></a>

## 15.2 · General-network leader election

Every process knows a common hop bound D that reaches every node from every other node. Each link carries a copy of the sender’s estimate with its logical round tag. The receiver advances only after all incoming links have supplied that round. Physical sends, deliveries, advances and reports can interleave. The round reference takes a maximum over values from the previous round, including the process’s own value. [Inspect the endpoint transitions](../DistributedAlgorithms/IOA/AsyncFloodMaxModel.lean#L48) [Find the maximum at D](../DistributedAlgorithms/IOA/AsyncFloodMaxReference.lean#L63)

For each link, the receiver’s stored messages followed by the network queue equal the reference messages up to the sender’s cursor. This identifies which values any local advance uses. Weak fairness forces a settled state to have no pending service. If a round were unfinished, an outgoing send, a FIFO delivery, or a local advance would still be possible. All processes therefore report once, and only the maximum identifier reports itself as leader. [Check actual FIFO histories](../DistributedAlgorithms/IOA/AsyncFloodMaxHistory.lean#L334) [Prove actual reports](../DistributedAlgorithms/IOA/AsyncFloodMaxElection.lean#L183)

Every execution prefix sends at most D times the number of directed links. All those sends occur in every fair stop-free execution. Progress uses separate tasks for sends on each outgoing link, delivery on each channel, local advance, and report. A network without a known diameter bound needs a different termination mechanism. [Bound the sends in each prefix](../DistributedAlgorithms/IOA/AsyncFloodMaxCount.lean#L143) [Prove the exact fair total](../DistributedAlgorithms/IOA/AsyncFloodMaxElection.lean#L199) [Lynch, MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=63)

<a id="section-15-15"></a>

## 15.3 · First-arrival spanning trees

The root searches along all outgoing links. Each other process selects the link carrying its first search, then searches on its remaining links. Bidirectional port information identifies the reverse of the parent link. An actual earlier FIFO send establishes that the parent was already discovered. The resulting immutable parent relation is acyclic. [Inspect the local actions](../DistributedAlgorithms/IOA/AsyncSpanningTreeModel.lean#L40) [Follow actual parent edges](../DistributedAlgorithms/IOA/AsyncSpanningTreeSafety.lean#L101)

On a fair stop-free execution, every process reachable from the root becomes discovered. Every nonroot makes one actual parent report. All finite prefixes send at most one search per directed link. [Prove actual reports](../DistributedAlgorithms/IOA/AsyncSpanningTreeReport.lean#L88) [Count physical sends](../DistributedAlgorithms/IOA/AsyncSpanningTreeCount.lean#L60)

With send and report deadline ℓ, head delivery deadline d, and a common root-to-node hop bound D, every parent report occurs by **D(ℓ + d) + ℓ**. The bound holds for the worst admissible clock on a fixed fair execution. A legal schedule in a triangle gives the target a two-hop tree route despite its direct link from the root. [Verify the deadline](../DistributedAlgorithms/IOA/AsyncSpanningTreeTime.lean#L413) [Check the triangle execution](../DistributedAlgorithms/IOA/AsyncSpanningTreeExample.lean#L106) [Lynch, MIT Class 9](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/269e879b44c60a699f32f129f2a67779_MIT6_852JF09_lec09.pdf#page=5)

<a id="section-15-16"></a>

## 15.3 · Broadcast and return aggregation

A root sends a payload over paired directed FIFO links. Each node keeps its first search as its parent and returns a negative answer to the other searches it receives. A positive answer also carries the completed child’s maximum contribution. This version learns the child’s identity and contribution from the same reply. [Inspect the endpoint transitions](../DistributedAlgorithms/IOA/AsyncBroadcastAckModel.lean#L89) [Trace a positive reply to its send](../DistributedAlgorithms/IOA/AsyncBroadcastAckSafety.lean#L384)

At the time of the root’s report, every node of a connected graph holds the root payload. The reported value is the maximum original contribution. The proof follows actual parent edges and their positive acknowledgments. Every joined node’s remaining search ports have a reply, which extends coverage to its neighbors. [Verify coverage at completion](../DistributedAlgorithms/IOA/AsyncBroadcastAckCoverage.lean#L235)

The actual send count is at most **2E + N** on every finite prefix, where E counts directed links and N counts processes. In a weakly fair stop-free execution, searches and negative answers cannot remain pending. Positive replies then finish from leaves to root, which produces its one actual report. [Count the sends](../DistributedAlgorithms/IOA/AsyncBroadcastAckBudget.lean#L270) [Prove actual completion](../DistributedAlgorithms/IOA/AsyncBroadcastAckProgress.lean#L253) [Lynch, MIT Class 9](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/269e879b44c60a699f32f129f2a67779_MIT6_852JF09_lec09.pdf#page=17)

<a id="section-15-17"></a>

## 15.3 · Linear broadcast and aggregation time

In a stop-free connected network with N processes, give each search, negative-answer and positive-answer send task a local deadline ℓ. The root report also has deadline ℓ, and each link has FIFO head-service deadline d. A link can hold at most three packets, so an already queued packet arrives within 3d. [Bound each physical queue](../DistributedAlgorithms/IOA/AsyncBroadcastAckPortBound.lean#L199) [Time a queued occurrence](../DistributedAlgorithms/IOA/AsyncBroadcastAckChannelTime.lean#L114)

All processes join within N intervals of length ℓ + 3d. Two further intervals suffice to settle nonchild replies. The return induction decreases the size of the descendant set at each step, and takes at most N more intervals. One local deadline then supplies the actual root report. [Bound the nonchild replies](../DistributedAlgorithms/IOA/AsyncBroadcastAckRoundsTime.lean#L130) [Bound return aggregation](../DistributedAlgorithms/IOA/AsyncBroadcastAckRoundsTime.lean#L218)

The resulting bound is **(2N + 2)(ℓ + 3d) + ℓ**. The same occurrence satisfies this bound over every admissible clock on its fixed fair execution. [Verify the elapsed bound](../DistributedAlgorithms/IOA/AsyncBroadcastAckRoundsTime.lean#L323)

<a id="section-15-18"></a>

## 15.3 · Election without diameter knowledge

Each process starts a rooted broadcast and participates in the instances of the other roots. A root declares itself elected when its completed aggregate equals its own identifier. With pairwise distinct identifiers and weakly fair execution on independent tagged logical FIFO streams, the projection of every instance has an actual root report and computes the global maximum. Hence exactly one actual self-election occurs. The proof uses no bound on the network diameter. [Verify the tagged product](../DistributedAlgorithms/IOA/AsyncBroadcastAckElection.lean#L169)

<a id="section-15-19"></a>

## 15.4 · Asynchronous Bellman–Ford

The root starts at distance zero and every other node starts with an unknown estimate. Each edge has an outgoing port queue and a reliable channel. On receipt, a strict improvement changes the estimate and queues it on every outgoing port except the immediate reverse. Weights are symmetric and nonnegative. [Inspect the relaxation rule](../DistributedAlgorithms/IOA/AsyncBellmanFordModel.lean#L47)

An accepted estimate is the cost of a simple rooted path. A repeated node already holds a value at most the earlier prefix cost, so it would reject the longer trial. There are finitely many simple paths, even with real weights. Each strict improvement decreases the rank among the possible costs, so the estimates eventually stabilize in every initialized execution. [Witness estimates with simple paths](../DistributedAlgorithms/IOA/AsyncBellmanFordSimple.lean#L98) [Find a common stable boundary](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L50)

In a fair stop-free run, queued estimates are delivered. The excluded reverse port already has an earlier sender with a sufficient bound. Thus each stable estimate is at most the cost of any rooted walk to that node, and a rooted walk realizes it. A node without a rooted walk stays unknown. This proves convergence of the stored distances. A separate protocol is needed to report completion. [Follow an actual queued advertisement](../DistributedAlgorithms/IOA/AsyncBellmanFordDelivery.lean#L169) [Derive the outgoing edge inequality](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L113) [Prove convergence to shortest distances](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L149) [Lynch, MIT Class 9](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/269e879b44c60a699f32f129f2a67779_MIT6_852JF09_lec09.pdf#page=40)

<a id="section-15-20"></a>

## 15.4 · Breadth-first distances

With unit weights, the cost of a walk is its hop count. The same local relaxation and weakly fair FIFO model therefore converges to the minimum hop count from the root to each reachable node. [Specialize to minimum hop count](../DistributedAlgorithms/IOA/AsyncBellmanFordBFS.lean#L39)

<a id="section-15-21"></a>

## 15.4 · Acyclic shortest parent routes

At a settled boundary, inspect the receipt that installed each nonroot estimate and the earlier send it matched. The sender’s final distance plus the incoming weight must equal the child’s final distance. Any smaller parent distance would give a cheaper walk to the child. The sender therefore had its own final value by the time it sent the advertisement, strictly before the child’s update. This acquisition order decreases along parent links even when a link weighs zero. Induction gives a route consisting of those actual stored parent links. [Trace the stored parent to the installing receive](../DistributedAlgorithms/IOA/AsyncBellmanFordParents.lean#L13) [Order the final parent links](../DistributedAlgorithms/IOA/AsyncBellmanFordParents.lean#L88) [Follow the stored route back to the root](../DistributedAlgorithms/IOA/AsyncBellmanFordParents.lean#L146)

<a id="section-15-22"></a>

## 15.4 · Finite-prefix message bounds

Count the waiting advertisements on a port together with the possible costs strictly below its source’s current estimate. A strict improvement loses at least one cost and appends at most one advertisement on that port. A send consumes one waiting item. The initial total bounds every finite prefix’s sends by the number of directed links times the size of the candidate set. In the unit-weight case each estimate is a hop count along a simple rooted path. At most N distinct values are possible, so **the send count is at most N × E**, with E counting directed links. [Charge one unit to an actual send](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L95) [Count all weighted sends](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L239) [Bound sends for unit weights](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L294)

<a id="section-15-23"></a>

## 15.4 · Exponential weighted message cost

A chain of k diamonds has **2k + 2 nodes** with the root at its first frontier and a sink at the last. Each diamond offers a positive-weight direct link and a two-hop detour of cost zero. Process the queued values in order. For each value, schedule the direct delivery before both detour deliveries. The direct arrival establishes one estimate, and the detour establishes a cheaper one. The link weights decrease by a factor of two at each layer, so both candidates strictly improve the preceding estimate. [Count the actual graph vertices](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondModel.lean#L47) [Check strictness and doubling](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondValues.lean#L50) [Process the frontier queue](../DistributedAlgorithms/IOA/AsyncBellmanFordFork.lean#L136)

The last frontier sends all **2^k** advertisements onto its sink link before the sink receives any of them. Every send and receive in the prefix is a legal network transition. The standard fair-extension theorem preserves that finite prefix and adds a fair suffix with no stop inputs, so the message count holds at the same cutoff in a fair run. This is a message lower bound with unconstrained asynchronous scheduling. [Build the legal exponential-send prefix](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondSchedule.lean#L204) [Retain the lower bound in a fair execution](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondFair.lean#L55) [Lynch, MIT Class 9](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/269e879b44c60a699f32f129f2a67779_MIT6_852JF09_lec09.pdf#page=42)

<a id="section-15-24"></a>

## 15.4 · Exponential elapsed time

After the diamond prefix fills the sink FIFO, the scheduler always serves another enabled task before servicing that FIFO. A uniform bound on actual event count makes this extension finite. Its final state has no enabled task, so the run is fair. [Bound every stop-free finite schedule](../DistributedAlgorithms/IOA/AsyncBellmanFordQuiescence.lean#L107) [Construct a finite priority suffix](../DistributedAlgorithms/IOA/FinitePrioritySchedule.lean#L39)

Fix a positive local send deadline ℓ and a positive head-delivery deadline d. Assign time zero to the prefix and advance the clock by d at each designated delivery in the suffix. Other events use the current time. At each positive time advance, other task classes are disabled. Each waiting period therefore satisfies its own cap, including waits that start in the original prefix. The designated FIFO drains its initial **2^k** packets, so this admissible clock gives terminal time at least **2^k d**. [Check every task cap](../DistributedAlgorithms/IOA/FinitePriorityClock.lean#L65) [Witness exponential elapsed time](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondClock.lean#L106)

<a id="section-15-25"></a>

## 15.4 · Shortest-distance deadlines

Assume a local send deadline ℓ and a FIFO head-delivery deadline d. Each directed port has two queues, one at the source and one in transit, whose combined occupancy is bounded by the number C of candidate estimates. A waiting value is sent within Cℓ and delivered within an additional Cd. Along a simple shortest path, this gives one interval C(ℓ+d) per edge. The maximum of the finite local cutoffs yields a common boundary by **(N−1)C(ℓ+d)**. Every reachable node stores its exact shortest distance from that boundary onward, and unreachable nodes remain unknown. [Bound both queues on a directed port](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L46) [Combine the send and delivery bounds](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L58) [Time an outgoing relaxation](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L41) [Bound weighted convergence time](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L91)

On a simple paired graph, a simple path can be represented by a vertex word padded by repeating its final vertex. There are at most **N^(N−1)** such words. With unit weights there are at most N candidate hop counts, and a root-to-node hop bound D replaces N−1 in the time calculation. Thus breadth-first distances converge by **D·N(ℓ+d)**. These deadlines describe the stored values. A completion-detection protocol is a separate obligation. [Apply the simple-graph count](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L151) [Bound BFS convergence by root hop distance](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L118) [Lynch, MIT Class 9](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/269e879b44c60a699f32f129f2a67779_MIT6_852JF09_lec09.pdf#page=36)

<a id="section-15-26"></a>

## 15.4 · Detecting completion

The root can detect completion by accounting for each work message until its acknowledgment returns. An idle nonroot keeps its first incoming port as its temporary detector parent and withholds that acknowledgment. It releases the parent only when its local work queues and outgoing work debt are empty. Other work receives queue their acknowledgments immediately. Work and acknowledgments share the physical FIFOs. [Inspect the actual endpoint transitions](../DistributedAlgorithms/IOA/AsyncBellmanFordDetector.lean#L59) [Maintain the exact port balance](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorAccounting.lean#L73) [Keep engagement parents acyclic](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorTree.lean#L72)

A real report requires zero debt and no waiting work at the root. That guard, together with the engagement relation, proves that the network has no queued work or work in flight. Erasing the detector yields a fair terminal execution of the original algorithm, so all stored distances are correct at the report. [Show actual report safety](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorTree.lean#L158) [Erase acknowledgments while preserving work](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorProjection.lean#L150) [Certify shortest distances at the actual report](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorReport.lean#L122)

The accounting reserve bounds actual control traffic by the finite underlying work count. After the final event, fairness disables every task. Any still-engaged leaf could return its acknowledgment, so there are no retained parents. The root must already have reported, and its latch allows only one such output. The theorem concerns the root’s actual report. [Bound actual control overhead](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorEventBudget.lean#L224) [Prove fair completion exactly once](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorLiveness.lean#L164) [Rule out a second report](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorLatch.lean#L148) [Dijkstra and Scholten, diffusing computations](https://www.cs.utexas.edu/~EWD/transcriptions/EWD06xx/EWD687.html)

<a id="section-15-27"></a>

## 15.4 · Layered breadth-first search

A given root grows the BFS tree one hop layer at a time on a finite paired graph. In phase h, the root sends a phase announcement through the current tree. Nodes at depth h search their neighbors, skipping the incoming parent’s reverse port. Every other participating node waits for its children. A first search fixes a parent, and positive replies register the corresponding child ports. [Start a local phase](../DistributedAlgorithms/IOA/AsyncLayeredBFSModel.lean#L70) [Inspect actual endpoint actions](../DistributedAlgorithms/IOA/AsyncLayeredBFSModel.lean#L144) [Deliver a tagged probe at most once](../DistributedAlgorithms/IOA/AsyncLayeredBFSProbeBudget.lean#L252)

An interior node completes only after the required return from each child. The root’s completion therefore covers the old frontier. The actual searches discover exactly the next minimum-hop ball and preserve reciprocal parent registration. The discovery flag detects whether that ball expanded. [Cover the old tree by the root barrier](../DistributedAlgorithms/IOA/AsyncLayeredBFSTreeBarrier.lean#L64) [Verify the invariant at every root close](../DistributedAlgorithms/IOA/AsyncLayeredBFSAllLayers.lean#L127) [Test whether the next layer is empty](../DistributedAlgorithms/IOA/AsyncLayeredBFSDiscoveryFlag.lean#L347)

In an initialized stop-free weakly fair execution, every queued frame is eventually sent and received. The proof descends the tree to discharge each phase’s waits, then uses the finite node set to force an actual root finish. The root finish certifies every stored minimum-hop distance. Its notification reaches every reachable endpoint, which outputs its parent once. Every actual output comes from a reachable endpoint. [Deliver each queued frame under weak fairness](../DistributedAlgorithms/IOA/AsyncLayeredBFSDelivery.lean#L197) [Finish every begun root phase](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairPhase.lean#L37) [Force finite-graph termination](../DistributedAlgorithms/IOA/AsyncLayeredBFSRootTermination.lean#L39) [Deliver the terminal decision to the tree](../DistributedAlgorithms/IOA/AsyncLayeredBFSFinishBroadcast.lean#L117) [Prove fair layered BFS end to end](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutput.lean#L240)

The next section bounds the actual network sends. [Lynch, MIT Class 9](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/269e879b44c60a699f32f129f2a67779_MIT6_852JF09_lec09.pdf#page=37)

<a id="section-15-28"></a>

## 15.4 · Layered BFS message bound

A source stores only one depth, so an outgoing port can send at most one search across all phases. Every search answer is charged to a delivery on the paired reverse port. Thus exploration costs at most two sends per directed port. [Send at most one search across all phases](../DistributedAlgorithms/IOA/AsyncLayeredBFSSearchCost.lean#L20) [Charge actual answers to search deliveries](../DistributedAlgorithms/IOA/AsyncLayeredBFSAnswerCost.lean#L105) [Bound all search and answer messages](../DistributedAlgorithms/IOA/AsyncLayeredBFSExplorationCost.lean#L64)

Phase announcements and finish notifications use final parent-tree ports. Child returns use their reverses. Each tree port contributes at most one message in each direction per phase and one downward finish notification. The root’s terminal phase index H is its eccentricity in the reachable component. [Locate downward control on final tree edges](../DistributedAlgorithms/IOA/AsyncLayeredBFSControlSupport.lean#L148) [Locate returns on the reverse tree ports](../DistributedAlgorithms/IOA/AsyncLayeredBFSControlSupport.lean#L161) [Count physical parent ports](../DistributedAlgorithms/IOA/AsyncLayeredBFSFinalTree.lean#L50) [Identify the last phase as root eccentricity](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseLimit.lean#L27)

If E counts directed ports and N counts processes, then every prefix of a stop-free weakly fair execution contains at most **2E + (2(H+1)+1)(N−1)** actual network sends. The formula includes the phase that detects an empty next layer and includes final notifications. The next section bounds elapsed time. The hybrid section verifies the search performed inside one wider block. [Bound every prefix of actual network sends](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L183) [Derive communication cost from the actual termination phase](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L229)

<a id="section-15-29"></a>

## 15.4 · Layered BFS elapsed time

Use a stop-free weakly fair execution on a finite paired network with an admissible event clock. Let Δ bound the time from any waiting frame to its matching delivery, and let ℓ bound the local begin and complete commands. A frontier needs two service intervals for the actual search and reply. An interior node collects the returns of its registered children. A phase of index h costs at most **ℓ + (h+1)(2Δ+ℓ)** from the boundary where the root is ready to begin. [Specify a deadline for every waiting occurrence](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontierClock.lean#L15) [Bound frontier search and reply time](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontierClock.lean#L68) [Collect all child returns by a common cutoff](../DistributedAlgorithms/IOA/AsyncLayeredBFSInteriorClock.lean#L16) [Include the root’s next begin command](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClockBound.lean#L129)

Let H be the root eccentricity and m = H+1 the number of completed phases, including the final empty-layer check. The actual root termination event has time at most **m(m+1)Δ + m(m+3)ℓ/2**. If the output deadline is also ℓ, the parent report of a node at depth k takes at most **kΔ + ℓ** beyond the root bound. [Define the full series of phase deadlines](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L28) [Time each actual root phase completion](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L41) [Bound actual root termination time](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L82) [Time terminal notification along the parent path](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutputClock.lean#L15) [Bound every reachable parent report](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutputClock.lean#L131)

To derive Δ, give the local send task deadline ℓₛ and every actual send a matching FIFO delivery within d on the wire. At most Q = 2(H+1)+3 frames can be waiting in any local port queue. Each queued occurrence consumes a distinct future send from the per-port message budget. Thus **Δ = Qℓₛ + d**, including queueing before the send. [Specify a per-frame wire cap](../DistributedAlgorithms/IOA/AsyncLayeredBFSLocalClock.lean#L89) [Derive a uniform local FIFO length bound](../DistributedAlgorithms/IOA/AsyncLayeredBFSQueueClock.lean#L92) [Derive the waiting-frame deadline](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontierClock.lean#L22) [Derive all parent report deadlines from the wire cap](../DistributedAlgorithms/IOA/AsyncLayeredBFSQueueClock.lean#L127)

For a fixed execution clock and fixed Δ that admit arbitrarily small local begin and complete deadlines, the root bound specializes to **(H+1)(H+2)Δ**. This is the quadratic dependence on the network radius seen from the root in [Lynch’s lecture, slides 38–39](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/269e879b44c60a699f32f129f2a67779_MIT6_852JF09_lec09.pdf#page=38). [Recover the ideal-local-time bound](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L100)

<a id="section-15-30"></a>

## 15.4 · A bounded asynchronous BFS block

Start with the exact BFS ball through radius a, with empty physical channels and empty local queues before seeding. A block of width w explores up to radius a+w. Only its old frontier seeds advertisements. A search received with the current block tag updates the tentative distance and parent exactly when its candidate is inside the new interval and improves the stored value. The receiver advertises the new label immediately when another hop fits. Searches within a block have no barrier at each hop. [Seed the search from the old frontier](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L44) [Improve the tentative distance on receive](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L49) [Use actual endpoint and FIFO transitions](../DistributedAlgorithms/IOA/AsyncHybridBFSWork.lean#L69) [Retain old parents and distances throughout the search](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkSteps.lean#L99)

Each accepted estimate spends one potential improvement. That pays for at most one new waiting frame on each outgoing port. Counting actual sends that leave these queues gives at most **wE exploration sends** in every prefix, with E counting directed ports. The accounting includes pending search messages and physical FIFO traffic. [Bound waiting frames plus possible improvements](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L139) [Charge actual port events to the block width](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkBudget.lean#L61) [Bound actual exploration sends by ports times width](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkBudget.lean#L157)

In a stop-free weakly fair execution on a finite topology, the event bound gives a constant suffix and fairness forces all search queues to empty. At the drained boundary every stored label has a rooted walk, and each relevant edge has delivered its source label or already obtained an equal or better estimate. Together these facts give exact minimum-hop distances through radius a+w. Each newly discovered node’s actual stored parent port leads from a node one hop closer to the root. [Prove walk witnesses along the actual execution](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkSafety.lean#L166) [Use fairness to rule out a stalled nonempty queue](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkQuiet.lean#L41) [Preserve each current label’s delivery obligation](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkComplete.lean#L137) [Verify exact distances and the new shortest parents together](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkParents.lean#L93)

The block starts from the old snapshot with its search seeds already in the queues. The next section shows what the root’s completion report certifies when the search uses actual start messages. The bound here counts the search traffic inside the block.

<a id="section-15-31"></a>

## 15.4 · What the hybrid BFS root report certifies

The controller starts one block from an exact old ball with a registered shortest-path parent tree. The root starts the old tree with wake messages. Wakes and search messages are both work. A receive either queues an acknowledgment immediately or makes an idle nonroot withhold that acknowledgment until its own work is complete. Temporary engagement ports are separate from shortest-path parents. [Move delivered work to a withheld or queued acknowledgment](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCreditSteps.lean#L194) [Release the withheld acknowledgment](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCreditSteps.lean#L284) [Keep the engagement relation acyclic](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTree.lean#L40)

For each outgoing port, the outstanding count is the sum of work in transit, one credit if the target is engaged through that port, queued acknowledgments on the reverse port, and acknowledgments still in transit on that reverse port. This equality holds at every boundary of a stop-free execution. At a real root report, all wake and search work has drained and every old-tree node has started. [Account for every outstanding work item](../DistributedAlgorithms/IOA/AsyncHybridBFSControlAccounting.lean#L36) [Certify that all wake and search work has drained](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTree.lean#L113) [Track each wake until its tree child starts](../DistributedAlgorithms/IOA/AsyncHybridBFSControlWake.lean#L131) [Prove the old tree started before the report](../DistributedAlgorithms/IOA/AsyncHybridBFSControlWake.lean#L195)

Erase the control frames, and temporarily project each unstarted frontier node’s seed as if it were already queued. For positive block width, that seed is one search on every outgoing port. The root’s begin command materializes its seed if it is on the frontier, and a matching wake materializes the seed for another frontier node. Every retained search step is a legal FIFO search step. At the root report all seeds have materialized and the projected local queues and link FIFOs are empty, so the drained search proof applies to the physical state. It gives exact minimum-hop distances through the new radius, preserves old parents, and validates the incoming port stored by each new node. [Filter control frames while preserving FIFO order](../DistributedAlgorithms/IOA/AsyncHybridBFSControlErasure.lean#L122) [Project the entire physical FIFO step](../DistributedAlgorithms/IOA/AsyncHybridBFSControlErasure.lean#L169) [Project the prefix preceding the report](../DistributedAlgorithms/IOA/AsyncHybridBFSControlReport.lean#L48) [Remove virtual seeds and certify the projected queues empty](../DistributedAlgorithms/IOA/AsyncHybridBFSControlReport.lean#L90) [Certify the exact expanded ball and actual parents at the report](../DistributedAlgorithms/IOA/AsyncHybridBFSControlReport.lean#L112)

This theorem establishes safety of a report if it occurs. The next section proves eventual reporting under weak fairness.

<a id="section-15-32"></a>

## 15.4 · Why the hybrid BFS block eventually reports

The controller starts with empty link FIFOs, zero outstanding credit, and all pending wake flags clear. For a block of width w on a finite network with E directed ports, the work projection preserves each actual search send, so there are at most wE such sends in any prefix. Each port can send at most one wake. Each acknowledgment sent on a reverse port is charged to a work delivery, and each delivery is charged to a work send. These bounds count actual events even when payloads repeat. [Bound actual controller search messages](../DistributedAlgorithms/IOA/AsyncHybridBFSControlSearchCost.lean#L86) [Charge at most one wake to a port](../DistributedAlgorithms/IOA/AsyncHybridBFSControlWakeCost.lean#L95) [Count actual frame occurrences by class](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTraffic.lean#L27) [Charge acknowledgments to actual work](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTraffic.lean#L200)

There is a common boundary after which no communication occurs. A begin, release, or report after that boundary consumes a local control opportunity. So the stop-free path eventually has a constant suffix. Weak fairness disables every task in that state. The engagement relation is acyclic, so any remaining engagement has a leaf with an enabled release. Once the engagements are gone, an unstarted or unreported root has an enabled command. The report command can set the initially clear latch only once. [Find a suffix with no link events](../DistributedAlgorithms/IOA/AsyncHybridBFSControlExhaustion.lean#L90) [Exhaust the remaining local control commands](../DistributedAlgorithms/IOA/AsyncHybridBFSControlLiveness.lean#L97) [Rule out an unfinished quiet suffix](../DistributedAlgorithms/IOA/AsyncHybridBFSControlQuiet.lean#L254) [Prove a real root report in every fair execution](../DistributedAlgorithms/IOA/AsyncHybridBFSControlLiveness.lean#L108)

Starting from exact old distances and old shortest-path parent ports, the real report certifies the expanded ball and the shortest parent ports of new nodes, while preserving the old parent ports. This is the eventual result for one block. Registration of the new ports, repeated blocks, and end-to-end communication and time bounds for that repetition are separate obligations. [Reach an actual report with correct distances and parents](../DistributedAlgorithms/IOA/AsyncHybridBFSControlLiveness.lean#L118)

<a id="section-15-33"></a>

## 15.4 · Register the next block’s parent tree

Each actual parent correction comes from the incoming port of a search receipt. When a child changes its parent, it queues a withdrawal to the previous parent and an attachment to the new one. The notices travel on reverse ports. [Trace each corrected parent to its physical search receipt](../DistributedAlgorithms/IOA/AsyncHybridBFSParentUpdates.lean#L82) [Queue the withdrawal and the new registration](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistration.lean#L23) [Update a locally stored child flag](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistration.lean#L36)

For one port, apply its notices in this order: in transit first, then locally waiting. Starting from the receiver’s current child flag, the notices predict the child’s current parent choice. Sending and receiving preserve this prediction. Once choices stop, fairness drains both queues, so the actual child flags are reciprocal. [Preserve the predicted flag through an actual transition](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationSafety.lean#L40) [Drain the notice queues under weak fairness](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationDrain.lean#L156) [Read reciprocal child flags after both queues drain](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationSafety.lean#L156)

A legal registration execution replays the actual parent corrections from the search block and drains fairly with the recorded parent map. The two executions supply the exact next labels and reciprocal flags. For positive block width, a report with no new discovery certifies that the old ball is the full root-reachable component. [Replay the actual parent changes as local choices](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationBridge.lean#L25) [Fairly drain the registration replay](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationBridge.lean#L158) [Supply the next snapshot from two actual executions](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationBridge.lean#L200) [Read the full result from a positive-width report with no growth](../DistributedAlgorithms/IOA/AsyncHybridBFSBlockProgress.lean#L37)

The replay uses a separate registration execution. Integrating registration messages with search, implementing repeated blocks, and proving global communication and time bounds remain open.

<a id="section-15-34"></a>

## 15.1.2 · Linear time for Hirschberg–Sinclair

Summing geometric radii across doubled phases limits the maximum identifier's total per-side hops to at most 5n and total successor launches to at most 2n. Under explicit IOA task-deadline caps on sends, deliveries, phase advances, and announcements, `hs_maximum_announces_within_linear_time` proves announcement within (5n)Δ + (⌈log₂ n⌉ + 1)ℓ.

<a id="section-15-35"></a>

## 15.2 · Shared-FIFO election without diameter knowledge

The tagged broadcast-ack election protocol refines onto one single physical FIFO channel and one delivery task per directed edge (`AsyncBroadcastAckSharedFIFO.lean`). Weak fairness of the physical network projects to the logical election streams (`shared_fair_projects`), preserving unique maximum election (`shared_elects_unique_maximum`).

<a id="section-15-36"></a>

## 15.4 · Global shortest-distance notification

Extending root completion detection with post-detection `Frame.notify` flooding (`AsyncBellmanFordNotifyLiveness.lean`) ensures that every reachable node—both root and non-root—announces its exact shortest-path distance once (`fair_all_reachable_announce_exact_distance`), while unreachable nodes never announce.

<a id="section-15-37"></a>

## 15.4 · Multi-epoch hybrid BFS and parallel critical-path time

Tagged multi-round epochs compose single-block search, registration, root closure, and terminal finish dissemination (`fair_hybrid_bfs_correct`, `fair_hybrid_total_sends_hop_bound`). Per-port traffic bounds (`work ≤ 2w + 1`, `ack ≤ 2w + 1`, and global FIFO occupancy `≤ 4w + 2` in `global_transit_length_le`) combine with `WireFlushCap` (`wire_flush_cap_of_fifo_cap`) and four-phase parallel critical-path folding (`AsyncHybridBFSEpochParallelTime.lean`) to eliminate |E| from the elapsed-time bound. Composing across ⌈H/w⌉ + 1 epochs with parallel terminal dissemination (`H(ℓ + wireD) + ℓ`) yields `fair_hybrid_bfs_parallel_elapsed_bound_of_fifo_cap` directly from concrete local task and FIFO head-delivery caps (`wireD = (4w + 2) · d_wire`).

<a id="section-15-38"></a>

## 15.5 · Gallager–Humblet–Spira minimum spanning tree and leader election

The executable GHS (1983) Appendix protocol models all seven packet classes (`Connect`, `Initiate`, `Test`, `Accept`, `Reject`, `Report`, `ChangeRoot`) over per-process FIFO inboxes/outboxes and per-directed-port FIFO channels with tail-requeue deferral. Global inductive closure of the seven-component wave-boundary invariant proves unconditional MST safety (`branch_graph_le_mst_global`). Under weak fairness on a finite connected graph with distinct edge weights, every live woken execution reaches exact MST agreement. At positive completed rank, the unique logical core determines its larger-UID endpoint (`fair_execution_reaches_mst_and_core_leader_global`). The election extension uses actual Report deliveries tagged with the sender UID. Once a core endpoint halts, it can select the larger endpoint UID using its local parent port. The extension disseminates that UID under weak task fairness. All processes learn the same UID and its owner announces exactly once (`ObservableElection.elects_final_core`). A woken singleton announces its own UID (`ObservableElection.elects_singleton`). The extension adds at most P sends across the directed ports and one UID field to each existing Report packet (`ObservableElection.Run.extra_sends_le`). The timed bound below applies to the base GHS protocol. Every non-halted finite prefix has at most 5N⌊log₂ N⌋ + N + 2(N - 1) + 2|Port| physical packets (`physical_packets_le_five_n_log_n_of_no_halt_global`). With an admissible clock and concrete send, handler, and wire task caps, the elapsed bound from startup is B + (⌊log₂ N⌋ + 1)(4P + 2N² + 8N + 10)Δ, where N counts nodes, P counts directed ports, and Δ is `StaticHopCap N P ell ellH d`. Writing Q for `GlobalPacketBound N P`, the hop cap is (P + 1)ℓ + (Q + 1)d + (Q + 1)((P + 1)ℓ + ℓH), with Q = 4P(⌊log₂ N⌋ + 2) + 2(N - 1) + 2P + N(⌊log₂ N⌋ + 1). Here B bounds the timestamps of actual external wake inputs for every process. Simultaneous launch uses B = 0, with serialized inputs sharing timestamp zero. A single initiator can wake peers through handled packets. For that schedule the awake-cut theorem applies once every process is awake, with its time measured from that cut.

<a id="section-15-39"></a>

## 15.6–15.7 · Sources and verified variants

Primary sources include Le Lann (1977) and Chang–Roberts (1979) for §15.1.1; Hirschberg–Sinclair (1980) for §15.1.2; Peterson (1982) for §15.1.3; Burns (TR-91, 1980) for §15.1.4; Segall (1983) for §15.3; Bellman (1958), Ford (1956), and Awerbuch–Gallager (1985, 1987) for §15.4; Gallager–Humblet–Spira (1983), Welch–Lamport–Lynch (1988), and Nancy Lynch's MIT 6.852 lecture notes for §15.5. All safety, liveness, message, and operational elapsed-time bounds for §§15.1–15.5 are verified directly from concrete IOA task and FIFO head-delivery caps; direct printed-text comparison of minor §15.5.8 response-model variations is noted transparently, and standalone exercises are deferred.

<a id="asynchronous-lcr-election"></a>

## §15.1.1 · Asynchronous LCR · How does a maximum identifier return without synchronized rounds?

Track each identifier through a node's pending queue and the next link. The route invariant proves safety, while weak fairness and finite queue positions prove eventual announcement.

#### incoming

A larger identifier joins the outgoing FIFO at an active node. A searching receiver that sees its own identifier becomes chosen.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRModel.lean#L28)

```lean
/-- A larger ID joins the outbound queue. A returning own ID selects a
searching node. The reported state is a one-shot announcement latch. -/
def incoming (own v : Nat) (s : Local) : Local :=
  if s.status = .stopped then s
  else if own < v then {s with pending := s.pending ++ [v]}
  else if own = v ∧ s.status = .searching then {s with status := .chosen}
  else s
```

#### TagPath

At an outgoing queue or channel source, the carried identifier has advanced less than one lap. All nodes strictly between its origin and the current offset, including the node at a positive current offset, have smaller identifiers.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L13)

```lean
/-- An ID at an outbound queue or at its link's source has passed every
intermediate process on a strict clockwise prefix of its own lap. -/
def TagPath (uid : Fin n → Nat) (value : Nat) (atNode : Fin n) : Prop :=
  ∃ origin k, k < n ∧ uid origin = value ∧ advance origin k = atNode ∧
    ∀ j, 0 < j → j ≤ k → uid (advance origin j) < value
```

#### tag_advance

A strict comparison authorizes forwarding and also excludes returning to the identifier’s own origin at this step.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L23)

```lean
theorem tag_advance {v : Nat} {e : Fin n} (tag : TagPath uid v e)
    (larger : uid (advance e 1) < v) : TagPath uid v (advance e 1) := by
  obtain ⟨origin, k, bound, id, pos, path⟩ := tag
  have next : advance origin (k + 1) = advance e 1 := by rw [← advance_add, pos]
  have within : k + 1 < n := by
    by_contra! long
    have lap : k + 1 = n := by omega
    rw [lap, advance_lap] at next
    rw [← next, id] at larger
    exact (Nat.lt_irrefl _ larger)
  refine ⟨origin, k+1, within, id, next, ?_⟩
  intro j positive before
  by_cases old : j ≤ k
  · exact path j positive old
  · rw [show j = k+1 by omega, next]
    exact larger
```

#### returning_is_maximum

Distinct identifiers identify the origin with the receiver. The final hop closes a lap, and every other site had a smaller identifier.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L40)

```lean
theorem returning_is_maximum (distinct : Function.Injective uid) {e : Fin n}
    (tag : TagPath uid (uid (advance e 1)) e) : LCR.IsMaximum uid (advance e 1) := by
  obtain ⟨origin, k, bound, id, pos, path⟩ := tag
  have same := distinct id
  have next : advance origin (k + 1) = origin := by rw [← advance_add, pos, ← same]
  have lap : k + 1 = n := by
    by_contra neq
    exact before_lap_ne origin (by omega) (by omega) next
  intro j
  by_cases equal : j = origin
  · rw [equal, same]
  · obtain ⟨distance, positive, proper, reached⟩ := reaches_before_lap origin j equal
    have lower := path distance positive (by omega)
    rw [reached] at lower
    exact lower.le
```

#### announces_maximum

The invariant holds at each actual transition boundary. Any announcement requires the process to be chosen.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L157)

```lean
theorem announces_maximum (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {k : Nat} {i : Fin n} {t : Config n} (event : r.events.get? k = some (.respond i (), t)) :
    LCR.IsMaximum uid i := by
  have chosen := (respond_node (run.2 k (.respond i ()) t event)).1
  exact ((ring_safe distinct).stateAt run k).1 i |>.2 (Or.inl chosen)
```

#### announce_once

Once reported, a node stays reported or becomes stopped. Neither state enables another announcement.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRSafety.lean#L164)

```lean
/-- Every process announces at most once, even if a stop follows. -/
theorem announce_once {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {j k : Nat} {i : Fin n} {s t : Config n}
    (first : r.events.get? j = some (.respond i (), s))
    (second : r.events.get? k = some (.respond i (), t)) : j = k := by
  have impossible {a b : Nat} {u v : Config n} (order : a < b)
      (early : r.events.get? a = some (.respond i (), u))
      (late : r.events.get? b = some (.respond i (), v)) : False := by
    let terminal (w : Config n) := (node w i).status = .reported ∨ (node w i).status = .stopped
    have after : terminal (r.stateAt (a + 1)) := by
      rw [Path.poststate early]
      exact Or.inl (congrArg Local.status (respond_node (run.2 _ _ _ early)).2)
    have stable {s' label t'} (move : (network uid).step s' label t') (hs : terminal s') :
        terminal t' := by
      rcases status_step i move with same | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨searching, _⟩
      · dsimp [terminal] at *
        rwa [same]
      · exact Or.inr h
      · exact Or.inl h
      · rcases hs with h | h <;> rw [h] at searching <;> cases searching
    have held := Path.preserves_from run.2 stable order after
    have other := (respond_node (run.2 _ _ _ late)).1
    rcases held with h | h <;> rw [h] at other <;> cases other
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact (impossible lt first second).elim
  · exact eq
  · exact (impossible gt second first).elim
```

#### pending_eventually_sent

Under weak fairness, successive head sends exhaust the finite predecessors of a waiting queue occurrence. New appends go behind it.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRLiveness.lean#L128)

```lean
/-- An occurrence at queue index p is sent after the finitely many heads
ahead of it. Other processes may interleave and incoming IDs may append. -/
theorem pending_eventually_sent {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {i : Fin n}
    {a p : Nat} {v : Nat} (waiting : (node (r.stateAt a) i).pending[p]? = some v) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.send i v, t) := by
  induction p generalizing a with
  | zero =>
    have nonempty : (node (r.stateAt a) i).pending ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨m,t,send⟩, quiet⟩ := first_send_after run live nonempty
    have pref := pending_until_send run.1.2 le quiet
    obtain ⟨extra, ext⟩ := pref
    have before : 0 < (node (r.stateAt a) i).pending.length :=
      (List.getElem?_eq_some_iff.mp waiting).1
    have head := (send_node (run.1.2 j (.send i m) t send)).2.1
    rw [head] at ext
    have same : m = v := by
      have entry := congrArg (fun (xs : List Nat) => xs[0]?) ext
      rw [List.getElem?_append_left before, waiting] at entry
      exact (Option.some.inj entry).symm
    exact ⟨j, le, t, same ▸ send⟩
  | succ p ih =>
    have nonempty : (node (r.stateAt a) i).pending ≠ [] := by
      intro empty
      simp [empty] at waiting
    obtain ⟨j, le, ⟨m,t,send⟩, quiet⟩ := first_send_after run live nonempty
    obtain ⟨extra, ext⟩ := pending_until_send run.1.2 le quiet
    have before := (List.getElem?_eq_some_iff.mp waiting).1
    have head := (send_node (run.1.2 j (.send i m) t send)).2.1
    have next : (node (r.stateAt (j+1)) i).pending[p]? = some v := by
      rw [Path.poststate send]
      have entry := congrArg (fun (xs : List Nat) => xs[p+1]?) (ext.trans head)
      rw [List.getElem?_append_left before, waiting] at entry
      exact entry.symm
    obtain ⟨k, larger, u, hit⟩ := ih next
    exact ⟨k, by omega, u, hit⟩
```

#### maximum_eventually_announces

In a failure-free fair path, each link delivers the maximum and every other node forwards it. A chosen maximum eventually takes its own announcement step.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRLiveness.lean#L203)

```lean
/-- Under failure-free weak fairness, the maximum announces after its
identifier travels through the ring and returns. -/
theorem maximum_eventually_announces {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : LCR.IsMaximum uid top) :
    ∃ k, AnnounceAt r top k := by
  by_contra! noAnnouncement
  have neverReported (k : Nat) : (node (r.stateAt k) top).status ≠ .reported := by
    induction k with
    | zero =>
      have start : node r.start top = ⟨[uid top], .searching⟩ := run.1.1 (.inl top)
      change (node r.start top).status ≠ .reported
      simp [start]
    | succ k ih =>
      cases h : r.events.get? k with
      | none => simpa [Path.stateAt, h] using ih
      | some pair =>
        rcases pair with ⟨a,t⟩
        rw [Path.poststate h]
        rcases status_step top (run.1.2 _ _ _ h) with same | ⟨_, status⟩ | ⟨rfl, _, _⟩ | ⟨_, status⟩
        · rwa [same]
        · simp [status]
        · exact (noAnnouncement k t h).elim
        · simp [status]
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨a, waiting⟩ := relay_maximum distinct run live maximal (n-1) (by omega)
  obtain ⟨j, _, s, send⟩ := member_eventually_sent run live waiting
  obtain ⟨k, _, t, delivered, _⟩ := PointToPoint.network_send_eventually_received
    (endpoints uid) (processTasks uid) r (advance top (n-1)) run send
  have nodeUpdate := receive_node (run.1.2 _ _ _ delivered)
  rw [advance_add, show n-1+1=n by omega, advance_lap] at nodeUpdate
  have selects : (node (r.stateAt (k+1)) top).status = .chosen := by
    rw [Path.poststate delivered, nodeUpdate]
    have active := never_stopped run.1 live top k
    have unreported := neverReported k
    cases prior : (node (r.stateAt k) top).status <;> simp_all [incoming]
  have stable (l : Nat) (after : k + 1 ≤ l) : (node (r.stateAt l) top).status = .chosen := by
    induction after with
    | refl => exact selects
    | @step i _ ih =>
      cases h : r.events.get? i with
      | none => simpa [Path.stateAt, h] using ih
      | some pair =>
        rcases pair with ⟨a,t⟩
        rw [Path.poststate h]
        rcases status_step top (run.1.2 _ _ _ h) with same | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨_, selected⟩
        · exact same.trans ih
        · exact (live i top t h).elim
        · exact (noAnnouncement i t h).elim
        · exact selected
  rcases run.2 (announceTask uid top) with acts | off
  · obtain ⟨l, _, event⟩ := acts (k+1)
    obtain ⟨u, hit⟩ := announce_occurs_iff.1 event
    exact noAnnouncement l u hit
  · obtain ⟨l, le, disabled⟩ := off (k+1)
    exact disabled (announce_enabled (stable l le))
```

<a id="async-lcr-message-bound"></a>

## §15.1.1 · Counting asynchronous LCR sends · How can we count messages without rounds?

Give each identifier a budget based on its rank. Follow the credit from a node's outgoing queue into a FIFO link and through a delivery, then sum over the whole network.

#### total_rank_budget

An identifier gets one unit for its own first send and one for each smaller identifier. Summing over a strict total order of n identifiers gives n(n+1)/2.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L15)

```lean
theorem total_rank_budget {n : Nat} (uid : Fin n → Nat) (distinct : Function.Injective uid) :
    (∑ i, (smallerCount uid i + 1)) = n * (n + 1) / 2 := by
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => uid p.1 < uid p.2)
  have pairCount : pairs.card = n.choose 2 := by
    let : LinearOrder (Fin n) := LinearOrder.lift' uid distinct
    have h := Fintype.card_product_filter_lt (α := Fin n)
    rw [Fintype.card_fin] at h
    exact h
  have fiber (i : Fin n) :
      (pairs.filter (fun p => p.2 = i)).card = smallerCount uid i := by
    let put : Fin n ↪ Fin n × Fin n := ⟨fun j => (j,i), fun _ _ h => congrArg Prod.fst h⟩
    have image : pairs.filter (fun p => p.2 = i) =
        (Finset.univ.filter (fun j => uid j < uid i)).map put := by
      ext ⟨j,k⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨less, rfl⟩
        exact ⟨j, by simp [less], rfl⟩
      · rintro ⟨a, ha, eq⟩
        change (a,i) = (j,k) at eq
        have first : a = j := congrArg Prod.fst eq
        have second : i = k := congrArg Prod.snd eq
        subst j
        subst k
        exact ⟨ha, rfl⟩
    rw [image, Finset.card_map]
    rfl
  have sum : (∑ i, smallerCount uid i) = pairs.card := by
    simp_rw [← fiber]
    simpa using Finset.sum_card_fiberwise_eq_card_filter pairs Finset.univ Prod.snd
  rw [Finset.sum_add_distrib, sum, pairCount, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one]
  cases n with
  | zero => decide
  | succ k =>
    rw [Nat.choose_two_right]
    have expand : (k+1) * (k+1+1) = (k+1) * k + 2 * (k+1) := by
      rw [show k+1+1=k+2 by omega, Nat.mul_add, Nat.mul_comm (k+1) 2]
    rw [expand]
    simp only [Nat.add_sub_cancel]
    omega
```

#### send_consumes_one

The message shifts from the node's outgoing queue to its directed link. Its remaining credit drops by exactly one.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L119)

```lean
theorem send_consumes_one {uid : Fin n → Nat} (distinct : Function.Injective uid)
    {i : Fin n} {v : Nat} (tag : TagPath uid v i) :
    pendingFuel uid i v = wireFuel uid i v + 1 := by
  obtain ⟨origin, k, inside, h, reaches, between⟩ := tag
  have rank := offset_le_smaller (uid := uid) (origin := origin) inside
    (fun j lo hi => h.symm ▸ between j lo hi)
  have offset := tagOffset_eq distinct inside h reaches between
  have count : smallerCount uid origin = lowerCount uid v := by
    unfold smallerCount lowerCount
    rw [h]
  rw [count] at rank
  simp only [pendingFuel, wireFuel, offset]
  omega
```

#### forwarding_preserves_fuel

The identifier advances one position and keeps the same credit when it is appended to the next node's outgoing queue.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L133)

```lean
theorem forwarding_preserves_fuel {uid : Fin n → Nat} (distinct : Function.Injective uid)
    {i : Fin n} {v : Nat} (tag : TagPath uid v i) (larger : uid (advance i 1) < v) :
    pendingFuel uid (advance i 1) v = wireFuel uid i v := by
  obtain ⟨origin, k, inside, h, reaches, between⟩ := tag
  have next : advance origin (k + 1) = advance i 1 := by rw [← advance_add, reaches]
  have bound : k + 1 < n := by
    by_contra! wrong
    have lap : k + 1 = n := by omega
    rw [lap, advance_lap] at next
    rw [← next, h] at larger
    omega
  have onward (j : Nat) (positive : 0 < j) (before : j ≤ k+1) :
      uid (advance origin j) < v := by
    by_cases earlier : j ≤ k
    · exact between j positive earlier
    · rwa [show j=k+1 by omega, next]
  have there := tagOffset_eq distinct bound h next onward
  have here := tagOffset_eq distinct inside h reaches between
  simp only [pendingFuel, wireFuel, there, here]
  omega
```

#### potential

The total includes both the outgoing queues at nodes and messages waiting in the network links.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L165)

```lean
/-- Credits for every occurrence in every outbound and in-transit queue. -/
noncomputable def potential (uid : Fin n → Nat) (s : Config n) : Nat :=
  (∑ i, nodeCredit uid s i) + ∑ i, linkCredit uid s i
```

#### sends_add_potential_le

A send moves one unit from the remaining credit to the send count. Receiving either preserves or reduces the credit; the other actions leave the queues' credit unchanged.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L264)

```lean
/-- One unit is charged for each actual send, and no other action increases
the total credit. Applies at every boundary of any initialized execution. -/
theorem sends_add_potential_le (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (k : Nat) :
    PointToPoint.sendCount r k + potential uid (r.stateAt k) ≤ n * (n+1) / 2 := by
  induction k with
  | zero =>
    change 0 + potential uid r.start ≤ n * (n+1) / 2
    rw [initial_potential distinct run.1, Nat.zero_add]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [PointToPoint.sendCount, Word.count_succ, Path.stateAt, hit] using ih
    | some event =>
      rcases event with ⟨action, t⟩
      have step := run.2 k action t hit
      have safe := (ring_safe distinct).stateAt run k
      rw [Path.poststate hit]
      cases action with
      | invoke _ x | internal _ x => exact x.elim
      | send e v =>
        rw [PointToPoint.sendCount_at_send hit]
        have credit := send_potential distinct safe step
        omega
      | receive e v =>
        have credit := receive_potential distinct safe step
        simp only [PointToPoint.sendCount, Word.count_succ, hit,
          Option.bind_some, Option.isSome_none, Bool.false_eq_true, ite_false,
          Nat.add_zero] at *
        omega
      | respond i u =>
        cases u
        have credit := respond_potential step
        simpa [PointToPoint.sendCount, Word.count_succ, hit, credit] using ih
      | stop i =>
        have credit := stop_potential step
        simpa [PointToPoint.sendCount, Word.count_succ, hit, credit] using ih
```

#### sends_le_triangular

Even with stops or an unfair schedule, the count of actual sends is at most n(n+1)/2 for distinct identifiers.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L301)

```lean
/-- The asynchronous send count is bounded by the same triangular expression
as in the synchronous analysis. No fairness or absence-of-stops premise is used. -/
theorem sends_le_triangular (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (k : Nat) :
    PointToPoint.sendCount r k ≤ n * (n+1) / 2 :=
  (Nat.le_add_right ..).trans (sends_add_potential_le distinct run k)
```

#### eventually_no_sends

A bounded natural-number send count reaches a largest value. Any later send would increase it.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRMessages.lean#L308)

```lean
/-- The bound also rules out infinitely many send events in an infinite path. -/
theorem eventually_no_sends (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) :
    ∃ first, ∀ j ≥ first, ∀ i v s, r.events.get? j ≠ some (.send i v, s) := by
  classical
  let count := PointToPoint.sendCount r
  let reached := fun k => ∃ j, count j = k
  have bound (j : Nat) : count j ≤ n * (n+1) / 2 := sends_le_triangular distinct run j
  obtain ⟨first, highest⟩ := Nat.findGreatest_spec (P := reached) (bound 0) ⟨0, rfl⟩
  have largest (j : Nat) : count j ≤ count first := by
    rw [highest]
    exact Nat.le_findGreatest (P := reached) (bound j) ⟨j, rfl⟩
  refine ⟨first, ?_⟩
  intro j le i v s hit
  have mono : count first ≤ count j :=
    Word.rank_mono _ le
  have next : count (j+1) = count j + 1 := PointToPoint.sendCount_at_send hit
  have last := largest (j+1)
  omega
```

<a id="async-lcr-linear-time"></a>

## §15.1.1 · Asynchronous timing · Why does election take linear time even when messages queue?

On each FIFO link, the earlier messages have traveled a shorter distance. Their service can overlap the previous hop of the message we are tracking.

#### outgoing_history_balance

The sent identifiers followed by the pending queue equal the local identifier followed by every forwarded receipt.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRHistory.lean#L138)

```lean
/-- Each endpoint sends a prefix of its own ID followed by the actual
deliveries it forwarded. Stops are excluded in this accounting identity. -/
theorem outgoing_history_balance {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) (i : Fin n) (k : Nat) :
    payloadHistory r (sentOn i) k ++ (node (r.stateAt k) i).pending =
      uid i :: payloadHistory r (forwardedTo uid i) k := by
  induction k with
  | zero =>
    have init : node r.start i = ⟨[uid i], .searching⟩ := run.1 (.inl i)
    simp [payloadHistory,Path.stateAt,init]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa [payloadHistory,Path.stateAt,event] using ih
    | some pair =>
      rcases pair with ⟨a,t⟩
      rw [Path.poststate event]
      have move := run.2 k a t event
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | stop d => exact (live k d t event).elim
      | respond d u =>
        cases u
        have same : (node t i).pending = (node (r.stateAt k) i).pending := by
          by_cases eq : i = d
          · subst d
            rw [(respond_node move).2]
          · rw [other_node move eq]
        simpa [payloadHistory,sentOn,forwardedTo,event,same] using ih
      | send e v =>
        by_cases same : e = i
        · subst e
          rw [(send_node move).2.1] at ih
          simpa [payloadHistory,sentOn,forwardedTo,event,List.append_assoc] using ih
        · rw [other_node move (Ne.symm same)]
          simpa [payloadHistory,sentOn,forwardedTo,event,same] using ih
      | receive e v =>
        by_cases there : advance e 1 = i
        · subst i
          rw [receive_node move]
          have active := never_stopped run live (advance e 1) k
          by_cases bigger : uid (advance e 1) < v
          · simpa [payloadHistory,sentOn,forwardedTo,event,incoming,active,bigger,List.append_assoc]
              using congrArg (fun xs : List Nat => xs ++ [v]) ih
          · by_cases chosen : uid (advance e 1) = v ∧
                (node (r.stateAt k) (advance e 1)).status = .searching <;>
              simpa [payloadHistory,sentOn,forwardedTo,event,incoming,active,bigger,chosen] using ih
        · rw [other_node move (Ne.symm there)]
          simpa [payloadHistory,sentOn,forwardedTo,event,there] using ih
```

#### link_history_balance

The received identifiers followed by those in transit equal the identifiers sent on the link.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRHistory.lean#L101)

```lean
/-- The link delivers a prefix of its actual send history at each global cut. -/
theorem link_history_balance {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (e : Fin n) (k : Nat) :
    payloadHistory r (receivedOn e) k ++ queue (r.stateAt k) e =
      payloadHistory r (sentOn e) k := by
  induction k with
  | zero =>
    have empty : queue r.start e = [] := run.1 (.inr e)
    simp [payloadHistory, Path.stateAt, empty]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa [payloadHistory, Path.stateAt, event] using ih
    | some pair =>
      rcases pair with ⟨a,t⟩
      rw [Path.poststate event]
      have move := run.2 k a t event
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | respond | stop =>
        rw [other_queue move rfl]
        simpa [payloadHistory,receivedOn,sentOn,event] using ih
      | send d v =>
        by_cases same : d = e
        · subst d
          rw [send_queue move]
          simpa [payloadHistory,receivedOn,sentOn,event,List.append_assoc] using
            congrArg (fun xs : List Nat => xs ++ [v]) ih
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [payloadHistory,receivedOn,sentOn,event,same] using ih
      | receive d v =>
        by_cases same : d = e
        · subst d
          rw [receive_queue move] at ih
          simpa [payloadHistory,receivedOn,sentOn,event,List.append_assoc] using ih
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [payloadHistory,receivedOn,sentOn,event,same] using ih
```

#### sends_ordered

On each edge, later sends carry identifiers that have already traveled farther from their origins.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRHistory.lean#L239)

```lean
/-- In a failure-free run, sends on each edge are ordered by increasing
clockwise distance from their respective origins. -/
theorem sends_ordered (distinct : Function.Injective uid) {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) (k : Nat) (edge : Fin n) :
    OrderedOffsets uid edge (payloadHistory r (sentOn edge) k) := by
  have atOffset (d : Nat) : OrderedOffsets uid (advance top d)
      (payloadHistory r (sentOn (advance top d)) k) := by
    induction d with
    | zero =>
      rw [advance_zero]
      have bal := outgoing_history_balance run live top k
      rw [no_forwards_from_max distinct run maximal] at bal
      exact List.Pairwise.sublist (List.IsPrefix.sublist ⟨_, bal⟩) (by simp)
    | succ d ih =>
      let e := advance top d
      let i := advance top (d+1)
      have prevEq : prev i = e := prev_forward top d
      have next : advance e 1 = i := advance_add top d 1
      have received : OrderedOffsets uid e (payloadHistory r (receivedOn e) k) :=
        List.Pairwise.sublist (List.IsPrefix.sublist ⟨_, link_history_balance run e k⟩) ih
      have forwarded : payloadHistory r (forwardedTo uid i) k =
          (payloadHistory r (receivedOn e) k).filter (fun v => decide (uid i < v)) := by
        rw [forward_history, prevEq]
      have moved {v : Nat} (h : v ∈ payloadHistory r (forwardedTo uid i) k) :
          tagOffset uid v i = tagOffset uid v e + 1 := by
        rw [forwarded, List.mem_filter] at h
        have larger : uid i < v := of_decide_eq_true h.2
        have tag := receive_history_tag distinct run h.1
        rw [← next]
        exact offset_after_forward distinct tag (next ▸ larger)
      have pair : OrderedOffsets uid e (payloadHistory r (forwardedTo uid i) k) := by
        rw [forwarded]
        exact List.Pairwise.filter _ received
      have all : OrderedOffsets uid i (uid i :: payloadHistory r (forwardedTo uid i) k) := by
        refine List.pairwise_cons.mpr ⟨?_, List.Pairwise.imp_of_mem ?_ pair⟩
        · intro v h
          rw [own_offset distinct i, moved h]
          omega
        · intro v w hm hn order
          rw [moved hm, moved hn]
          exact Nat.succ_lt_succ order
      exact List.Pairwise.sublist
        (List.IsPrefix.sublist ⟨_, outgoing_history_balance run live i k⟩) all
  by_cases same : edge = top
  · simpa [same] using atOffset 0
  · obtain ⟨d,_,_,eq⟩ := reaches_before_lap top edge same
    simpa [eq] using atOffset d
```

#### receives_ordered

Link FIFO makes the receive history a prefix of the send history.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRHistory.lean#L288)

```lean
theorem receives_ordered (distinct : Function.Injective uid) {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) (k : Nat) (e : Fin n) :
    OrderedOffsets uid e (payloadHistory r (receivedOn e) k) :=
  List.Pairwise.sublist (List.IsPrefix.sublist ⟨_, link_history_balance run e k⟩)
    (sends_ordered distinct run live maximal k e)
```

#### ready_after_entry

The queue is nonempty at the later of the target's arrival and the previous removal.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRHistory.lean#L361)

```lean
/-- Once all earlier removals have occurred and the target has entered, the
queue is enabled continuously until its observed removal. -/
theorem ready_after_entry {r : Path (Config n) (Act n)} {select : Act n → Option Nat}
    {ins buffer : Nat → List Nat} (balance : ∀ k, payloadHistory r select k ++ buffer k = ins k)
    (monotone : ∀ a b, a ≤ b → ins a <+: ins b) {a b k v : Nat}
    (le : a ≤ k) (entered : b ≤ k)
    (quiet : ∀ j ≥ a, j < k → ¬ SelectedEvent r select j)
    (entry : (ins b)[(payloadHistory r select k).length]? = some v) :
    buffer (max a b) ≠ [] := by
  have last : max a b ≤ k := max_le le entered
  have constant := unchanged_history last (fun j lo hi => quiet j (le_trans (Nat.le_max_left ..) lo) hi)
  have retained := entry_of_prefix (monotone b (max a b) (Nat.le_max_right ..)) entry
  intro empty
  rw [← balance (max a b), empty, List.append_nil, constant,
    List.getElem?_eq_none le_rfl] at retained
  contradiction
```

#### event_deadlines

At zero-based offset h, each actual send completes by h(l+d)+l, and each delivery completes by (h+1)(l+d).

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRTime.lean#L142)

```lean
/-- Actual send and delivery times, indexed by the distance of their payload
from its origin. This exposes the overlap of queued work on successive hops. -/
theorem event_deadlines (distinct : Function.Injective uid)
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) {bound : (tasks uid).Task → Option Duration}
    (clock : r.Admissible (tasks uid) bound time) {l d : Duration}
    (sendBound : ∀ i, bound (sendTask uid i) = some l)
    (receiveBound : ∀ i, bound (arrivalTask uid i) = some d) (h : Nat) :
    SendBy uid r time l d h ∧ ReceiveBy uid r time l d h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    have sends : SendBy uid r time l d h := by
      intro k e v t hit offset
      obtain ⟨a, le, previous, quiet⟩ := after_last_selected r (sentOn e) k
      obtain ⟨b, entered, inserted, entry⟩ :=
        send_entry_time distinct run live clock.origin (fun j hj => (ih j hj).2) hit offset
      have aTime : time a ≤ h • (l.val+d.val) := by
        rcases previous with rfl | ⟨j,rfl,selected⟩
        · rw [clock.origin]
          exact zero_le
        · exact prev_send_time distinct run live maximal (fun u hu => (ih u hu).1)
            hit offset (show j < k from le) selected
      have pref (x y : Nat) (along : x ≤ y) :
          uid e :: payloadHistory r (forwardedTo uid e) x <+:
            uid e :: payloadHistory r (forwardedTo uid e) y := by
        obtain ⟨extra, same⟩ := payloadHistory_prefix r (forwardedTo uid e) along
        exact ⟨extra, by rw [← same]; rfl⟩
      have ready := ready_after_entry (outgoing_history_balance run live e)
        pref le entered quiet entry
      obtain ⟨j, begins, sent, due, first⟩ :=
        first_send_deadline run live clock (sendBound e) ready
      have exactTime : j = k := by
        by_cases earlier : j < k
        · exact (no_send_selected (quiet j (le_trans (Nat.le_max_left ..) begins) earlier) sent).elim
        by_cases later : k < j
        · exact (first k (max_le le entered) later ⟨v,t,hit⟩).elim
        omega
      subst j
      exact due.trans (add_le_add (at_max_boundary aTime inserted) le_rfl)
    refine ⟨sends, ?_⟩
    intro k e v t hit offset
    obtain ⟨a, le, previous, quiet⟩ := after_last_selected r (receivedOn e) k
    obtain ⟨j, before, label, s, sendEvent, select, ordinal⟩ :=
      payload_origin k (receive_rank_entry run hit)
    have same := sent_label select
    subst label
    have inserted := sends j e v s sendEvent offset
    have entry :
        (payloadHistory r (sentOn e) (j+1))[(payloadHistory r (receivedOn e) k).length]? = some v := by
      rw [← ordinal]
      exact appended_at_rank sendEvent select
    have aTime : time a ≤ h • (l.val+d.val)+l.val := by
      rcases previous with rfl | ⟨b,rfl,selected⟩
      · rw [clock.origin]
        exact zero_le
      · exact (prev_receive_time distinct run live maximal (fun i hi => (ih i hi).2)
          hit offset (show b < k from le) selected).trans (le_add_right le_rfl)
    have ready := ready_after_entry (link_history_balance run e)
      (fun x y h => payloadHistory_prefix r (sentOn e) h) le before quiet entry
    obtain ⟨b, begins, arrived, due, first⟩ :=
      first_receive_deadline run clock (receiveBound e) ready
    have exactTime : b = k := by
      by_cases earlier : b < k
      · exact (no_receive_selected (quiet b (le_trans (Nat.le_max_left ..) begins) earlier) arrived).elim
      by_cases later : k < b
      · exact (first k (max_le le before) later ⟨v,t,hit⟩).elim
      omega
    subst b
    calc
      time (k+1) ≤ time (max a (j+1)) + d.val := due
      _ ≤ (h • (l.val+d.val)+l.val) + d.val :=
        add_le_add (at_max_boundary aTime inserted) le_rfl
      _ = (h+1) • (l.val+d.val) := by rw [succ_nsmul, add_assoc]
```

#### maximum_announces_by

A fair, stop-free run on an admissible clock delivers the returning maximum by n(l+d), then the maximum announces within one local deadline l.

[Lean source](../DistributedAlgorithms/IOA/AsyncLCRTime.lean#L241)

```lean
/-- In the failure-free clock model the maximum makes its announcement by
n times the combined send and delivery deadline, plus one local deadline. -/
theorem maximum_announces_by (distinct : Function.Injective uid)
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) {bound : (tasks uid).Task → Option Duration}
    (clock : r.Admissible (tasks uid) bound time) {l d : Duration}
    (sendBound : ∀ i, bound (sendTask uid i) = some l)
    (receiveBound : ∀ i, bound (arrivalTask uid i) = some d)
    (announceBound : bound (announceTask uid top) = some l) :
    ∃ j, AnnounceAt r top j ∧ time (j+1) ≤ n • (l.val+d.val) + l.val := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  let e := advance top (n-1)
  obtain ⟨a,waiting⟩ := relay_maximum distinct run live maximal (n-1) (by omega)
  obtain ⟨p, _, s, send⟩ := member_eventually_sent run live waiting
  obtain ⟨k, _, t, delivered, _⟩ := PointToPoint.network_send_eventually_received
    (endpoints uid) (processTasks uid) r e run send
  have rank : tagOffset uid (uid top) e = n-1 := by
    apply tagOffset_eq distinct (origin := top) (by omega) rfl rfl
    intro j positive proper
    exact lt_of_le_of_ne (maximal _)
      (fun same => before_lap_ne top positive (by omega) (distinct same))
  have arrival := (event_deadlines distinct run.1 live maximal clock sendBound receiveBound
    (n-1)).2 k e (uid top) t delivered rank
  rw [show n-1+1=n by omega] at arrival
  have here : advance e 1 = top := by
    change advance (advance top (n-1)) 1 = top
    rw [advance_add, show n-1+1=n by omega, advance_lap]
  have update := receive_node (run.1.2 _ _ _ delivered)
  rw [here] at update
  have selected : (node (r.stateAt (k+1)) top).status = .chosen ∨
      (node (r.stateAt (k+1)) top).status = .reported := by
    have active := never_stopped run.1 live top k
    rw [Path.poststate delivered, update]
    cases old : (node (r.stateAt k) top).status <;> simp_all [incoming]
  rcases selected with chosen | reported
  · obtain ⟨j, _, announced, byTime⟩ :=
      chosen_announce_deadline run.1 live clock announceBound chosen
    exact ⟨j,announced,byTime.trans (add_le_add arrival le_rfl)⟩
  · obtain ⟨j, earlier, announced⟩ := reported_has_announcement run.1 top (k+1) reported
    exact ⟨j,announced,(clock.mono (show j+1 ≤ k+1 from earlier)).trans
      (arrival.trans (le_add_right le_rfl))⟩
```

<a id="async-hs-announcement-safety"></a>

## §15.1.2 · Asynchronous Hirschberg–Sinclair · Why does a returning outbound probe certify the largest identifier?

Follow a probe through independent left and right FIFO links. A full lap gives evidence that all other identifiers are smaller.

#### incoming

A receipt applies the comparison rule and appends any outgoing packet to its direction's queue.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSModel.lean#L59)

```lean
/-- Process one received packet. Election is latched separately from reporting. -/
def incoming (own : Nat) (s : Local) (packet : Packet) : Local :=
  if s.stopped then s
  else
    let (search, out) := HS.receive own s.search packet
    {s with search := {search with announced := false}, pending := appendOut s.pending out}
```

#### localStep

Each port sends its own queue head. Phase advancement waits for both replies, and announcing has a separate one-shot flag.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSModel.lean#L73)

```lean
/-- The endpoint uses its own identifier, incoming packet and local queues. -/
def localStep (uid : Fin n → Nat) (i : Fin n) (s : Local) : Act n → Local → Prop
  | .send (j, side) packet, t =>
      j = i ∧ s.stopped = false ∧
        ∃ rest, s.pending side = packet :: rest ∧
          t = {s with pending := Function.update s.pending side rest}
  | .receive e packet, t => topology.target e = i ∧ t = incoming (uid i) s packet
  | .internal j _, t =>
      j = i ∧ s.stopped = false ∧ ready s ∧ t = nextPhase (uid i) s
  | .respond j _, t =>
      j = i ∧ s.stopped = false ∧ s.search.elected = true ∧ s.reported = false ∧
        t = {s with reported := true}
  | .stop j, t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x, _ => nomatch x
```

#### ProbeAt

A queued outbound probe identifies its origin, its direction, its remaining budget, and the smaller identifiers it has already passed.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSSafety.lean#L15)

```lean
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
```

#### network_invariant

The same route evidence follows the packet through both local and network FIFO queues.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSSafety.lean#L235)

```lean
theorem network_invariant (distinct : Function.Injective uid) :
    (network uid).IsInvariant (Invariant uid) :=
  Automaton.isInvariant_of_step (fun _ => initial_invariant) (fun _ inv actual => by
    have localSafe := local_invariant_step distinct actual inv
    exact ⟨fun i => (localSafe i).1, queue_invariant_step actual inv,
      fun i => (localSafe i).2⟩)
```

#### announces_maximum

A returning outbound probe must have made a full lap. Its route evidence compares its identifier with every other process.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSSafety.lean#L242)

```lean
/-- An actual announcement comes from a process with a maximum identifier.
Safety holds on any initialized execution, even when a process stops. -/
theorem announces_maximum (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {k : Nat} {i : Fin n} {t : Config n} (hit : r.events.get? k = some (.respond i (), t)) :
    ∀ j, uid j ≤ uid i :=
  ((network_invariant distinct).stateAt run k).2.2 i (respond_node (run.2 k _ _ hit)).2.1
```

#### unique_announcement

Pairwise distinct identifiers force any two announcers to be the same process. The reported flag then forces the same event position.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSSafety.lean#L303)

```lean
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
```

<a id="async-hs-fair-election"></a>

## §15.1.2 · Fair asynchronous election · What makes the largest identifier announce without synchronized phases?

Follow each of its probes on the actual FIFO links. Fairness advances a short phase once both replies are back, and an outbound probe that completes a lap triggers election.

#### pending_eventually_delivered

Each send on the same port removes one head. New packets append behind the tracked occurrence, and link fairness supplies an actual later delivery.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L211)

```lean
theorem pending_eventually_delivered {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {e : Edge n}
    {a : Nat} {packet : Packet} (waiting : packet ∈ (node (r.stateAt a) e.1).pending e.2) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e packet, t) := by
  obtain ⟨i, index⟩ := List.mem_iff_getElem?.1 waiting
  obtain ⟨sent, after, s, occurred⟩ := pending_eventually_sent run live (e := e) index
  obtain ⟨k, later, t, delivered, _⟩ := PointToPoint.network_send_eventually_received
    (endpoints uid) (processTasks uid) r e run occurred
  exact ⟨k, by omega, t, delivered⟩
```

#### maximum_short_probe_replies

The maximum's probe reaches the prescribed radius and switches to a reverse-direction reply, which returns regardless of the intervening nodes' phases.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L309)

```lean
/-- At a short radius a launched maximum probe obtains a matching return packet,
regardless of the states or phase counters of intermediate processes. -/
theorem maximum_short_probe_replies {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side} (short : 2^phase < n)
    (launched : Packet.out (uid top) phase dir (2^phase-1) ∈ (node (r.stateAt a) top).pending dir) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some
      (.receive (HS.directedOffset top dir 1, dir.reverse) (.reply (uid top) phase dir), t) := by
  have pos := Nat.two_pow_pos phase
  obtain ⟨k, after, t, received⟩ :=
    maximum_probe_hop distinct run live maximal launched (2^phase-1) (by omega) (by omega)
  have dest : topology.target (HS.directedOffset top dir (2^phase-1),dir) =
      HS.directedOffset top dir (2^phase) := by
    change HS.route (HS.directedOffset top dir (2^phase-1)) dir = _
    rw [HS.directedOffset_forward _ _ _ (by omega), show 2^phase-1+1 = 2^phase by omega]
  have active := never_stopped run.1 live (HS.directedOffset top dir (2^phase)) k
  have notOwn : uid top ≠ uid (HS.directedOffset top dir (2^phase)) :=
    fun eq => HS.directedOffset_ne top dir _ pos short (distinct eq.symm)
  have larger : ¬ uid top < uid (HS.directedOffset top dir (2^phase)) :=
    Nat.not_lt_of_ge (maximal _)
  have update := receive_node (run.1.2 _ _ _ received)
  rw [dest] at update
  have pending : Packet.reply (uid top) phase dir ∈
      (node (r.stateAt (k+1)) (HS.directedOffset top dir (2^phase))).pending dir.reverse := by
    rw [Path.poststate received, update]
    simp [incoming, active, HS.receive, notOwn, larger, appendOut]
  have waiting : Packet.reply (uid top) phase dir ∈
      (node (r.stateAt (k+1)) (HS.directedOffset top dir (2^phase-1+1))).pending dir.reverse := by
    rw [show 2^phase-1+1 = 2^phase by omega]
    exact pending
  obtain ⟨j, later, u, returned⟩ := reply_returns distinct run live (2^phase-1) (by omega) waiting
  exact ⟨j, by omega, u, returned⟩
```

#### maximum_long_probe_elects

A radius at least the ring size lets the maximum receive its own outbound probe. A return at exactly the radius is still an election.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L256)

```lean
/-- In a phase with radius at least the ring size, the maximum sees its
outbound probe come back, before it can become a reply. -/
theorem maximum_long_probe_elects {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {a phase : Nat} {dir : HS.Side} (long : n ≤ 2^phase)
    (launched : Packet.out (uid top) phase dir (2^phase-1) ∈ (node (r.stateAt a) top).pending dir) :
    ∃ k ≥ a, (node (r.stateAt k) top).search.elected = true := by
  have proper : n-1 < n := by have := NeZero.ne n; omega
  obtain ⟨k, after, t, received⟩ :=
    maximum_probe_hop distinct run live maximal launched (n-1) proper (by omega)
  have dest : topology.target (HS.directedOffset top dir (n-1), dir) = top := by
    change HS.route (HS.directedOffset top dir (n-1)) dir = top
    rw [HS.directedOffset_forward _ _ _ proper, show n-1+1 = n by omega]
    cases dir <;> simp [HS.directedOffset]
  have update := receive_node (run.1.2 _ _ _ received)
  rw [dest] at update
  refine ⟨k+1, by omega, ?_⟩
  rw [Path.poststate received, update]
  simp [incoming, never_stopped run.1 live top k, HS.receive]
```

#### phase_step

Acknowledgements stay set in the same phase. A phase transition increments once and enqueues both new probes.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L343)

```lean
/-- Within one phase, positive acknowledgments and election latch.
Advancing exactly one phase enqueues both new outbound probes. -/
theorem phase_step {s t : Config n} {a : Act n} (actual : (network uid).step s a t)
    (i : Fin n) :
    ((node t i).search.phase = (node s i).search.phase ∧
      ((node s i).search.leftAck = true → (node t i).search.leftAck = true) ∧
      ((node s i).search.rightAck = true → (node t i).search.rightAck = true) ∧
      ((node s i).search.elected = true → (node t i).search.elected = true)) ∨
    (a = .internal i () ∧ (node s i).search.elected = false ∧
      (node t i).search.phase = (node s i).search.phase + 1 ∧
      ∀ d, Packet.out (uid i) (node t i).search.phase d (2^(node t i).search.phase-1) ∈
        (node t i).pending d) := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node actual other]
    exact Or.inl ⟨rfl, id, id, id⟩
  · have who : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | stop i =>
      simp only [affectedNode]
      rw [stop_node actual]
      exact Or.inl ⟨rfl, id, id, id⟩
    | send e p =>
      obtain ⟨i,d⟩ := e
      obtain ⟨_,_,_,changed⟩ := send_node actual
      simp only [affectedNode]
      rw [changed]
      exact Or.inl ⟨rfl, id, id, id⟩
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node actual).2.2.2]
      exact Or.inl ⟨rfl, id, id, id⟩
    | internal i u =>
      cases u
      obtain ⟨_, ⟨leftAck, rightAck, unelected⟩, changed⟩ := advance_node actual
      simp only [affectedNode]
      refine Or.inr ⟨True.intro,unelected,?_,?_⟩
      · simp [changed, nextPhase, HS.finish, leftAck, rightAck, unelected]
      · intro d
        cases d <;>
          simp [changed, nextPhase, HS.finish, leftAck, rightAck, unelected, appendOut, HS.probes]
    | receive e p =>
      simp only [affectedNode]
      rw [receive_node actual]
      apply Or.inl
      unfold incoming
      split
      · exact ⟨rfl, id, id, id⟩
      · cases p with
        | out identifier k d remaining =>
          simp only [HS.receive]
          split
          · exact ⟨rfl,id,id,fun _ => rfl⟩
          · split
            · exact ⟨rfl,id,id,id⟩
            · split <;> exact ⟨rfl,id,id,id⟩
        | reply identifier k d =>
          simp only [HS.receive]
          split
          · split
            · cases d
              · exact ⟨rfl,fun _ => rfl,id,id⟩
              · exact ⟨rfl,id,fun _ => rfl,id⟩
            · exact ⟨rfl,id,id,id⟩
          · exact ⟨rfl,id,id,id⟩
```

#### short_phase_progress

The two replies occur in the same phase if advancement has yet to occur. Both acknowledgements then persist, making the phase transition continuously enabled until advancement or election.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L551)

```lean
/-- A launched short phase either leads to election or launches the next one.
The two actual return events are joined at a common path boundary. -/
theorem short_phase_progress {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {phase a : Nat} (short : 2^phase < n) (launched : launchedAt (uid := uid) r top phase a) :
    (∃ k, (node (r.stateAt k) top).search.elected = true) ∨
      ∃ k, launchedAt (uid := uid) r top (phase+1) k := by
  classical
  by_cases finished : ∃ k, (node (r.stateAt k) top).search.elected = true
  · exact Or.inl finished
  right
  suffices past : ∃ j ≥ a, phase < (node (r.stateAt j) top).search.phase by
    obtain ⟨j, after, advanced⟩ := past
    exact successor_launch run.1 launched.1 after advanced
  by_contra! noAdvance
  have same (j : Nat) (later : a ≤ j) : (node (r.stateAt j) top).search.phase = phase := by
    have monotone := phase_mono run.1 top later
    have first := launched.1
    have upper := noAdvance j later
    omega
  obtain ⟨j, afterj, leftState, leftHit⟩ :=
    maximum_short_probe_replies distinct run live maximal short (launched.2 .left)
  obtain ⟨k, afterk, rightState, rightHit⟩ :=
    maximum_short_probe_replies distinct run live maximal short (launched.2 .right)
  have leftAck := return_ack run.1 live (same j afterj) leftHit
  have rightAck := return_ack run.1 live (same k afterk) rightHit
  let boundary := max (j+1) (k+1)
  have after : a ≤ boundary := by
    exact le_trans (by omega : a ≤ j+1) (Nat.le_max_left ..)
  have readyAfter (m : Nat) (later : boundary ≤ m) : ready (node (r.stateAt m) top) := by
    have left := ack_stays_or_advances run.1
      (le_trans (Nat.le_max_left (j+1) (k+1)) later) leftAck.1 leftAck.2
    have right := ack_stays_or_advances run.1
      (le_trans (Nat.le_max_right (j+1) (k+1)) later) rightAck.1 rightAck.2
    have cap := noAdvance m (le_trans after later)
    refine ⟨left.resolve_left (Nat.not_lt_of_ge cap), right.resolve_left (Nat.not_lt_of_ge cap), ?_⟩
    cases test : (node (r.stateAt m) top).search.elected
    · rfl
    · exact (finished ⟨m,test⟩).elim
  rcases run.2 (advanceTask uid top) with occurs | disabled
  · obtain ⟨m, later, happens⟩ := occurs boundary
    obtain ⟨t, change⟩ := advance_occurs happens
    rcases phase_step (run.1.2 _ _ _ change) top with ⟨unchanged,_,_,_⟩ | ⟨_,_,next,_⟩
    · have readyNow := (advance_node (run.1.2 _ _ _ change)).2
      obtain ⟨⟨lAck, rAck, unelected⟩, update⟩ := readyNow
      simp [update, nextPhase, HS.finish, lAck, rAck, unelected] at unchanged
    · have before := same m (le_trans after later)
      have atNext := same (m+1) (by omega)
      rw [Path.poststate change] at atNext
      omega
  · obtain ⟨m, later, off⟩ := disabled boundary
    exact off (advance_enabled (never_stopped run.1 live top m) (readyAfter m later))
```

#### maximum_eventually_announces

There is a phase with sufficient radius. After election, an already reported state witnesses an earlier announcement, and a still-unreported process must announce by task fairness.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L694)

```lean
/-- In every failure-free fair execution with distinct identifiers, the
maximum eventually performs its actual announcement output. -/
theorem maximum_eventually_announces {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top) :
    ∃ j, AnnounceAt r top j := by
  obtain ⟨a, elected⟩ := maximum_eventually_elected distinct run live maximal
  rcases run.2 (announceTask uid top) with occurs | off
  · obtain ⟨j, _, hit⟩ := occurs a
    exact ⟨j,announce_occurs hit⟩
  · obtain ⟨j, larger, disabled⟩ := off a
    cases report : (node (r.stateAt j) top).reported
    · exact (disabled (announce_enabled (never_stopped run.1 live top j)
        (elected_stays run.1 larger elected) report)).elim
    · obtain ⟨k, _, earlier⟩ := reported_has_announcement run.1 report
      exact ⟨k,earlier⟩
```

#### elects_unique_maximum

In an initialized fair execution without stops and with distinct identifiers, the maximum process performs an announcement that is unique in the trace.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSLiveness.lean#L711)

```lean
/-- Exactly one output announces a leader on a fair execution without stops. -/
theorem elects_unique_maximum {r : Path (Config n) (Act n)}
    (distinct : Function.Injective uid) (run : r.IsFairExecution (tasks uid))
    (live : NoStops r) {top : Fin n} (maximal : ∀ i, uid i ≤ uid top) :
    ∃ j, AnnounceAt r top j ∧ ∀ i k, AnnounceAt r i k → i = top ∧ k = j := by
  obtain ⟨j,t,spoke⟩ := maximum_eventually_announces distinct run live maximal
  refine ⟨j,⟨t,spoke⟩,?_⟩
  rintro i k ⟨s,also⟩
  exact unique_announcement distinct run.1 also spoke
```

<a id="async-hs-message-bound"></a>

## §15.1.2 · Counting asynchronous sends · Why do doubled radii still give only logarithmically many linear-cost phases?

Use the replies to bound how many nodes can start each phase. Then charge every actual hop to the credit created at a phase launch.

#### reply_invariant

A positive reply records that the probe passed smaller identifiers throughout its radius. It can originate only at a radius shorter than a full lap.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSReplyEvidence.lean#L187)

```lean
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
```

#### advance_has_qualification

The two acknowledgements certify the preceding radius in both directions from the advancing process.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSReplyEvidence.lean#L302)

```lean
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
```

#### successors_card_bound

Rightward arcs of length 2^k+1 for different phase-k+1 launchers are disjoint. Otherwise the two launchers' opposite-direction comparisons contradict each other.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSReplyEvidence.lean#L383)

```lean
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
```

#### launchBudget_le

Each initial process gets four hop credits. Each later phase adds at most 8n credits across all actual launchers.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSReplyEvidence.lean#L446)

```lean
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
```

#### sending_spends_one

The link credit of a packet is one less than its waiting credit. Reception and forwarding never add extra credit.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSReplyEvidence.lean#L523)

```lean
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
```

#### sends_add_potential_le

The send count plus remaining credit on all queues is bounded by the actual launches in the finite prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSMessages.lean#L334)

```lean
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
```

#### sends_le_logarithmic

At most 4n + 8n ceil(log₂ n) sends occur in a prefix. The theorem applies without a fairness premise and allows stops.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSMessages.lean#L383)

```lean
/-- At most O(n log n) actual sends occur, including prefixes of unfair
executions and executions in which processes stop. -/
theorem sends_le_logarithmic (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid)) (k : Nat) :
    PointToPoint.sendCount r k ≤ 4*n + 8*n*Nat.clog 2 n := by
  exact (Nat.le_add_right ..).trans ((sends_add_potential_le distinct run
    (Nat.le_pow_clog (by decide) n) k).trans
      (launchBudget_le distinct run (Nat.clog 2 n) k))
```

<a id="async-peterson-streams"></a>

## §15.1.3 · Peterson's FIFO histories · How can one check an actual execution against proposed FIFO streams?

Compare each process with a local evaluator after the same number of internal actions. The two versions agree on the comparison state and the ordering of every input and output.

#### perform

An active process forwards its first FIFO read, then compares that value with its current candidate and its second read.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonModel.lean#L35)

```lean
/-- The active receiver forwards its first arrival and uses the second
arrival for comparison. A relay forwards every arrival in FIFO order. -/
def perform (s : Local) : Control → Option Local
  | .first =>
    match s.stage, s.incoming with
    | .first candidate, firstSeen :: tail =>
      let status := if firstSeen = candidate ∧ s.status = .searching then .chosen else s.status
      some {s with
        stage := .second candidate firstSeen
        status := status
        incoming := tail
        outgoing := s.outgoing ++ [firstSeen]}
    | _, _ => none
  | .second =>
    match s.stage, s.incoming with
    | .second candidate firstSeen, secondSeen :: tail =>
      some {s with stage := .compare candidate firstSeen secondSeen, incoming := tail}
    | _, _ => none
  | .advance =>
    match s.stage with
    | .compare candidate firstSeen secondSeen =>
      if max candidate secondSeen < firstSeen then
        some {s with stage := .first firstSeen, outgoing := s.outgoing ++ [firstSeen]}
      else none
    | _ => none
  | .retire =>
    match s.stage with
    | .compare candidate firstSeen secondSeen =>
      if firstSeen ≤ max candidate secondSeen then some {s with stage := .relay} else none
    | _ => none
  | .relay =>
    match s.stage, s.incoming with
    | .relay, head :: tail =>
      some {s with incoming := tail, outgoing := s.outgoing ++ [head]}
    | _, _ => none
```

#### link_history_balance

On each link the delivery history followed by the queued packets equals the original send history.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonHistory.lean#L238)

```lean
/-- A link's delivered prefix followed by its pending FIFO is exactly
the send history of that same link. -/
theorem link_history_balance {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (e : Fin n) (k : Nat) :
    history r (receiveOn e) k ++ queue (r.stateAt k) e = history r (sendOn e) k := by
  induction k with
  | zero => simp [history,Path.stateAt,initial_queue run.1]
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => simpa [history,Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      have move := run.2 k a t hit
      cases a with
      | respond | stop | invoke | internal =>
        rw [other_queue move rfl]
        simpa [history,receiveOn,sendOn,hit] using prior
      | send d v =>
        by_cases same : d = e
        · subst d
          rw [send_queue move]
          simpa [history,receiveOn,sendOn,hit,List.append_assoc] using
            congrArg (fun xs : List Nat => xs ++ [v]) prior
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [history,receiveOn,sendOn,hit,same] using prior
      | receive d v =>
        by_cases same : d = e
        · subst d
          rw [receive_queue move] at prior
          simpa [history,receiveOn,sendOn,hit,List.append_assoc] using prior
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [history,receiveOn,sendOn,hit,same] using prior
```

#### local_replay

A local control action has the same result when the evaluator already holds the missing suffix of the input.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonHistory.lean#L99)

```lean
/-- Supplying the future input early preserves the result of every actual
internal action. Being elected or already reported has the same effect on
subsequent internal actions. -/
theorem local_replay {sent future : List Nat} {s reference t : Local} {c : Control}
    (agrees : FrameAgreement sent future s reference) (executed : perform s c = some t) :
    c = nextControl reference ∧ ∃ next,
      perform reference c = some next ∧ FrameAgreement sent future t next := by
  obtain ⟨mode,outbox,inbox,searching⟩ := agrees
  cases c with
  | first =>
    cases current : s.stage <;> cases input : s.incoming <;> simp [perform,current,input] at executed
    rename_i own head tail
    subst t
    have refMode : reference.stage = .first own := mode.symm.trans current
    have refInput : reference.incoming = head :: (tail ++ future) := by rw [← inbox,input]; rfl
    let refStatus := if head = own ∧ reference.status = .searching then .chosen else reference.status
    refine ⟨by simp [nextControl,refMode], {reference with
      stage := .second own head
      status := refStatus
      incoming := tail ++ future
      outgoing := reference.outgoing ++ [head]}, ?_, ?_⟩
    · simp [perform,refMode,refInput,refStatus]
    · refine ⟨rfl, ?_, rfl, ?_⟩
      · rw [← outbox, List.append_assoc]
      · by_cases same : head = own
        · by_cases old : s.status = .searching
          · have ref := searching.mp old
            simp [refStatus,same,old,ref]
          · have ref : reference.status ≠ .searching := fun yes => old (searching.mpr yes)
            simp [refStatus,same,old,ref]
        · simpa [refStatus,same] using searching
  | second =>
    cases current : s.stage <;> cases input : s.incoming <;> simp [perform,current,input] at executed
    rename_i own middle head tail
    subst t
    have refMode : reference.stage = .second own middle := mode.symm.trans current
    have refInput : reference.incoming = head :: (tail ++ future) := by rw [← inbox,input]; rfl
    refine ⟨by simp [nextControl,refMode], {reference with
      stage := .compare own middle head
      incoming := tail ++ future}, ?_, ⟨rfl,outbox,rfl,searching⟩⟩
    simp [perform,refMode,refInput]
  | advance =>
    cases current : s.stage <;> simp [perform,current] at executed
    rename_i own middle other
    obtain ⟨⟨largerOwn,largerOther⟩,rfl⟩ := executed
    have refMode : reference.stage = .compare own middle other := mode.symm.trans current
    have wins : max own other < middle := max_lt largerOwn largerOther
    refine ⟨by simp [nextControl,refMode,wins], {reference with
      stage := .first middle
      outgoing := reference.outgoing ++ [middle]}, ?_, ⟨rfl,?_,inbox,searching⟩⟩
    · simp [perform,refMode,wins]
    · rw [← outbox, List.append_assoc]
  | retire =>
    cases current : s.stage <;> simp [perform,current] at executed
    rename_i own middle other
    obtain ⟨loses,rfl⟩ := executed
    have refMode : reference.stage = .compare own middle other := mode.symm.trans current
    have losesMax : middle ≤ max own other := le_max_iff.mpr loses
    refine ⟨by simp [nextControl,refMode,Nat.not_lt.mpr losesMax], {reference with stage := .relay},
      ?_, ⟨rfl,outbox,inbox,searching⟩⟩
    simp [perform,refMode,losesMax]
  | relay =>
    cases current : s.stage <;> cases input : s.incoming <;> simp [perform,current,input] at executed
    rename_i head tail
    subst t
    have refMode : reference.stage = .relay := mode.symm.trans current
    have refInput : reference.incoming = head :: (tail ++ future) := by rw [← inbox,input]; rfl
    refine ⟨by simp [nextControl,refMode], {reference with
      incoming := tail ++ future
      outgoing := reference.outgoing ++ [head]}, ?_, ⟨refMode.symm,?_,rfl,searching⟩⟩
    · simp [perform,refMode,refInput]
    · rw [← outbox, List.append_assoc]
```

#### stream_conformance

A closed stream family determines a corresponding evaluator frame for each process after its own actual control actions.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonHistory.lean#L318)

```lean
/-- Every legal failure-free execution stays within any closed stream
certificate. The claim refers to the actual history at each cutoff. -/
theorem stream_conformance {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (noStops : NoStops r) (k : Nat) :
    ∀ i, FrameConforms uid cert r i k := by
  induction k with
  | zero =>
    intro i
    refine ⟨cert.stream (prev i),rfl,?_⟩
    unfold actualFrame
    change FrameAgreement [] _ (node r.start i) {initial (uid i) with incoming := _}
    rw [initial_node run.1]
    exact ⟨rfl,rfl,rfl,Iff.rfl⟩
  | succ k inductionStep =>
    intro i
    cases hit : r.events.get? k with
    | none =>
      simpa [FrameConforms,actualFrame,Path.stateAt,history,hit] using inductionStep i
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      obtain ⟨future,remaining,agrees⟩ := inductionStep i
      unfold FrameConforms
      rw [Path.poststate hit]
      cases a with
      | invoke _ x => exact x.elim
      | stop p => exact (noStops k p t hit).elim
      | send p v =>
        by_cases same : p = i
        · subst p
          obtain ⟨_,tail,head,changed⟩ := send_node move
          refine ⟨future,?_,?_⟩
          · simpa [history,receiveOn,hit] using remaining
          · have frameSame : actualFrame uid cert r i (k+1) = actualFrame uid cert r i k := by
              simp [actualFrame,history,internalAt,hit]
            rw [frameSame,changed]
            refine ⟨agrees.stage,?_,agrees.incoming,agrees.unselected⟩
            simpa [history,hit,sendOn,List.append_assoc,head] using agrees.outgoing
        · have localSame := other_node move (show i ≠ affectedNode (.send p v) from Ne.symm same)
          refine ⟨future,?_,?_⟩
          · simpa [history,receiveOn,hit] using remaining
          · simpa [actualFrame,history,internalAt,sendOn,hit,same,localSame] using agrees
      | receive e v =>
        have frameSame : actualFrame uid cert r i (k+1) = actualFrame uid cert r i k := by
          simp [actualFrame,history,internalAt,hit]
        by_cases recipient : advance e 1 = i
        · subst i
          have link : prev (advance e 1) = e := by simp
          rw [link] at remaining
          obtain ⟨later,rfl⟩ := future_head run (receive_queue move) remaining (inductionStep e)
          refine ⟨later,?_,?_⟩
          · simpa [history,receiveOn,hit,link,List.append_assoc] using remaining
          · rw [frameSame,receive_node move,never_stopped run noStops (advance e 1) k]
            simp only [Bool.false_eq_true,ite_false,history,hit,Option.bind_some,sendOn,
              Option.toList_none,List.append_nil]
            refine ⟨agrees.stage,agrees.outgoing,?_,agrees.unselected⟩
            simpa [List.append_assoc] using agrees.incoming
        · have link : e ≠ prev i := fun same => recipient (previous_link.2 same)
          rw [frameSame,other_node move (Ne.symm recipient)]
          exact ⟨future,by simpa [history,receiveOn,hit,link] using remaining,
            by simpa [history,sendOn,hit] using agrees⟩
      | internal p c =>
        by_cases same : p = i
        · subst p
          obtain ⟨chosen,next,refMove,frame⟩ := local_replay agrees (internal_node move).2
          have frameIs : actualFrame uid cert r i (k+1) = next := by
            have increment : (history r (internalAt i) (k+1)).length =
                (history r (internalAt i) k).length+1 := by simp [history,hit,internalAt]
            unfold actualFrame
            rw [increment,referenceFrame]
            change (perform (actualFrame uid cert r i k)
              (nextControl (actualFrame uid cert r i k))).getD (actualFrame uid cert r i k) = next
            simp [← chosen,refMove]
          rw [frameIs]
          exact ⟨future,by simpa [history,receiveOn,hit] using remaining,
            by simpa [history,sendOn,hit] using frame⟩
        · rw [other_node move (Ne.symm same)]
          exact ⟨future,by simpa [history,receiveOn,hit] using remaining,
            by simpa [actualFrame,history,internalAt,sendOn,hit,same] using agrees⟩
      | respond p u =>
        cases u
        have frameSame : actualFrame uid cert r i (k+1) = actualFrame uid cert r i k := by
          simp [actualFrame,history,internalAt,hit]
        rw [frameSame]
        by_cases same : p = i
        · subst p
          obtain ⟨_,selected,reported⟩ := respond_node move
          rw [reported]
          refine ⟨future,by simpa [history,receiveOn,hit] using remaining, ?_⟩
          simp only [history,hit,Option.bind_some,sendOn,Option.toList_none,List.append_nil]
          refine ⟨agrees.stage,agrees.outgoing,agrees.incoming,?_⟩
          have ref : (actualFrame uid cert r i k).status ≠ .searching := by
            intro unselected
            have prior := agrees.unselected.mpr unselected
            rw [selected] at prior
            contradiction
          simp [ref]
        · rw [other_node move (Ne.symm same)]
          exact ⟨future,by simpa [history,receiveOn,hit] using remaining,
            by simpa [history,sendOn,hit] using agrees⟩
```

#### announcer_reference_selected

An actual announcer has passed a matching first read in its reference evaluator.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonHistory.lean#L426)

```lean
/-- An actual announcement implies that the reference evaluator at that
process has reached a matching first read. -/
theorem announcer_reference_selected {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    {i : Fin n} {j : Nat} {t : Config n} (hit : r.events.get? j = some (.respond i (),t)) :
    (actualFrame uid cert r i j).status ≠ .searching := by
  intro referenceSearches
  obtain ⟨_,_,agrees⟩ := stream_conformance (cert := cert) run live j i
  have actual := agrees.unselected.mpr referenceSearches
  have elected := (respond_node (run.2 _ _ _ hit)).2.1
  rw [elected] at actual
  contradiction
```

#### send_count_le_stream_lengths

Each actual send occurs on exactly one edge. The total count is bounded by the sum of the corresponding certified stream lengths.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonHistory.lean#L469)

```lean
/-- The lengths of a closed stream certificate bound every initialized
failure-free execution's actual send count. -/
theorem send_count_le_stream_lengths {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) (k : Nat) :
    PointToPoint.sendCount r k ≤ ∑ i, (cert.stream i).length := by
  rw [send_count_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (sends_refine_stream (cert := cert) run live i k).length_le
```

<a id="peterson-phase-contraction"></a>

## §15.1.3 · Contracting the active cycle · Why can an abstract phase retain at most half its active positions?

Each survivor adopts its predecessor's candidate and excludes that predecessor. The largest candidate moves to its successor and stays in the cycle.

#### survivors_halve

A surviving position's predecessor fails the same comparison. Distinct survivors have distinct discarded predecessors.

[Lean source](../DistributedAlgorithms/PetersonPhase.lean#L46)

```lean
/-- Each surviving position has a distinct dropped predecessor. -/
theorem survivors_halve : 2 * (survivors value).card ≤ n := by
  let prevs := (survivors value).map (predecessor : Fin n ≃ Fin n).toEmbedding
  have disjoint : Disjoint (survivors value) prevs := by
    apply Finset.disjoint_left.mpr
    intro i first second
    obtain ⟨j, inSurvivors, rfl⟩ := Finset.mem_map.mp second
    exact no_adjacent value ((mem_survivors value j).1 inSurvivors)
      ((mem_survivors value (predecessor j)).1 first)
  have area := Finset.card_le_univ ((survivors value) ∪ prevs)
  rw [Finset.card_union_of_disjoint disjoint] at area
  simp only [prevs, Finset.card_map, Fintype.card_fin] at area
  omega
```

#### maximum_survives

In a phase with at least two distinct active candidates, the successor of the maximum's holder retains and adopts that maximum.

[Lean source](../DistributedAlgorithms/PetersonPhase.lean#L67)

```lean
/-- The greatest value always survives contraction, at the next active
position in the previous cycle. -/
theorem maximum_survives (two : 2 ≤ n) (unique : Function.Injective value)
    {top : Fin n} (maximal : ∀ i, value i ≤ value top) :
    ∃ i ∈ survivors value, value (predecessor i) = value top := by
  let i := (predecessor : Fin n ≃ Fin n).symm top
  have atTop : predecessor i = top := (predecessor : Fin n ≃ Fin n).apply_symm_apply top
  have ne : i ≠ top := by
    intro eq
    exact predecessor_ne two top (by simpa [eq] using atTop)
  have strict (j : Fin n) (different : j ≠ top) : value j < value top :=
    lt_of_le_of_ne (maximal j) (fun equal => different (unique equal))
  refine ⟨i,(mem_survivors value i).2 ?_,congrArg value atTop⟩
  unfold keeps
  rw [atTop]
  exact ⟨strict i ne,strict (predecessor top) (predecessor_ne two top)⟩
```

<a id="async-peterson-message-bound"></a>

## §15.1.3 · Building the phase streams · Why are there only logarithmically many phases of messages?

Build the two passages for each phase from the active positions, then apply the finite stream certificate to any actual schedule.

#### layoutOfActive

The first passage takes the nearest active predecessor's own value. In the second passage the active source forwards its first incoming value.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L290)

```lean
/-- Trace both passages back to the nearest active process. This constructs
the two coherent FIFO words of a phase from any nonempty active set. -/
noncomputable def layoutOfActive (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) : PhaseLayout n where
  active := active
  first i := (active (activeSource active nonempty i)).getD 0
  second i := (active (activeSource active nonempty (prev (activeSource active nonempty i)))).getD 0
  firstActive i own here := by
    rw [source_of_active nonempty (i := i) (by simp [here]),here]
    rfl
  secondActive i own here := by
    rw [source_of_active nonempty (i := i) (by simp [here])]
  firstRelay i relay := by rw [source_of_relay nonempty relay]
  secondRelay i relay := by rw [source_of_relay nonempty relay]
```

#### physical_phase_halves

The previous active position is injective on active nodes. Each survivor has a distinct discarded predecessor.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L461)

```lean
theorem physical_phase_halves {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none) :
    2 * (activePositions (layoutOfActive active nonempty).next).card ≤ (activePositions active).card := by
  let kept := activePositions (layoutOfActive active nonempty).next
  let dropped := kept.image (previousActive active nonempty)
  have card : dropped.card = kept.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb same
    exact previous_active_injective nonempty
      (next_adoption nonempty (mem_active.mp ha)).1
      (next_adoption nonempty (mem_active.mp hb)).1 same
  have separate : Disjoint kept dropped := by
    apply Finset.disjoint_left.mpr
    intro i keptI dropI
    obtain ⟨j,keptJ,rfl⟩ := Finset.mem_image.mp dropI
    have pair := (next_adoption nonempty (mem_active.mp keptJ)).2.2.2
    have other := (next_adoption nonempty (mem_active.mp keptI)).2.2.1
    omega
  have contained : kept ∪ dropped ⊆ activePositions active := by
    intro i member
    rcases Finset.mem_union.mp member with stays | discarded
    · exact mem_active.mpr (next_adoption nonempty (mem_active.mp stays)).1
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp discarded
      exact mem_active.mpr (previous_active nonempty j)
  have packing := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint separate,card] at packing
  exact (by omega : 2*kept.card ≤ (activePositions active).card)
```

#### phase_chain_exists

With multiple active nodes the maximum candidate survives and the set shrinks by at least half. The final single-active phase retires into the all-relay layout.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L602)

```lean
/-- Every nonempty active ring with distinct candidate values has a finite
terminating phase chain. If m is a covering exponent for the active count,
there are at most m contractions followed by one terminal phase. -/
theorem phase_chain_exists (active : Fin n → Option Nat) (nonempty : ∃ i, active i ≠ none)
    (unique : distinctCandidates active) (m : Nat) (bound : (activePositions active).card ≤ 2^m) :
    ∃ blocks, PhaseChain active blocks (fun _ => none) ∧ blocks.length ≤ m+1 := by
  induction m generalizing active with
  | zero =>
    have witnessed := nonempty
    obtain ⟨top,present⟩ := witnessed
    have one : (activePositions active).card ≤ 1 := by simpa using bound
    have only (i : Fin n) (here : active i ≠ none) : i = top :=
      Finset.card_le_one.mp one i (mem_active.mpr here) top (mem_active.mpr present)
    let phase := layoutOfActive active nonempty
    have ends : phase.next = fun _ => none := sole_phase_retires nonempty only
    have tail : PhaseChain phase.next [] (fun _ => none) := by rw [ends]; exact .nil _
    exact ⟨[phase],.cons phase nonempty unique rfl tail,by simp⟩
  | succ m ind =>
    let phase := layoutOfActive active nonempty
    have witnessed := nonempty
    obtain ⟨someNode,someActive⟩ := witnessed
    obtain ⟨top,found,maximal⟩ := Finset.exists_max_image (activePositions active)
      (candidateValue active) ⟨someNode,mem_active.mpr someActive⟩
    by_cases another : ∃ i, i ≠ top ∧ active i ≠ none
    · obtain ⟨other,different,otherActive⟩ := another
      obtain ⟨winner,kept⟩ := next_retains_value nonempty unique (mem_active.mp found)
        (fun i here => maximal i (mem_active.mpr here)) otherActive different
      have nextNonempty : ∃ i, phase.next i ≠ none := ⟨winner,by simp [phase,kept]⟩
      have packed := physical_phase_halves nonempty
      rw [pow_succ] at bound
      have nextBound : (activePositions phase.next).card ≤ 2^m := by
        change 2 * (activePositions phase.next).card ≤ (activePositions active).card at packed
        omega
      obtain ⟨blocks,tail,le⟩ := ind phase.next nextNonempty (next_distinct nonempty unique) nextBound
      exact ⟨phase::blocks,.cons phase nonempty unique rfl tail,by simp; omega⟩
    · have only (i : Fin n) (here : active i ≠ none) : i = top := by
        by_contra different
        exact another ⟨i,different,here⟩
      have ends : phase.next = fun _ => none := sole_phase_retires nonempty only
      have tail : PhaseChain phase.next [] (fun _ => none) := by rw [ends]; exact .nil _
      exact ⟨[phase],.cons phase nonempty unique rfl tail,by simp⟩
```

#### evaluate_phase_block

The reference inputs at a process describe both passages through the ring. A relay copies both, and an active endpoint forwards the first and decides whether to adopt it.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L154)

```lean
theorem evaluate_phase_block (phase : PhaseLayout n) (i : Fin n) {s : Local} {past : List Nat}
    (start : AtPhaseBoundary (phase.active i) past s) :
    ∃ trace t,
      ControlRun (withMoreInput s (phase.linkBlock (prev i))) trace t ∧
      AtPhaseBoundary (phase.next i) (past ++ phase.linkBlock i) t ∧
      (t.status = .searching ↔ s.status = .searching ∧ ¬ phase.matchesAt i) := by
  cases active : phase.active i with
  | none =>
    have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .relay := by
      simpa [withMoreInput,active,phaseMode] using start.mode
    have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
        phase.first (prev i) :: phase.second (prev i) :: [] := by
      simp [withMoreInput,start.incoming,PhaseLayout.linkBlock]
    obtain ⟨t,ready,relay,outbox,status,produced⟩ := relay_phase_block mode input
    refine ⟨_,t,ready,⟨?_,outbox,?_⟩,?_⟩
    · simpa [PhaseLayout.next,phaseMode,active] using relay
    · simpa [withMoreInput,start.outgoing,active,PhaseLayout.next,PhaseLayout.linkBlock,
        phase.firstRelay i active,phase.secondRelay i active] using produced
    · simp [status,withMoreInput,PhaseLayout.matchesAt,active]
  | some own =>
    have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .first own := by
      simpa [withMoreInput,active,phaseMode] using start.mode
    have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
        phase.first (prev i) :: phase.second (prev i) :: [] := by
      simp [withMoreInput,start.incoming,PhaseLayout.linkBlock]
    obtain ⟨t,ready,inbox,status,decision⟩ := active_phase_block mode input
    have searching : t.status = .searching ↔ s.status = .searching ∧ ¬ phase.matchesAt i := by
      by_cases sameValue : phase.first (prev i) = own
      · by_cases prior : s.status = .searching <;>
          simp [status,withMoreInput,PhaseLayout.matchesAt,active,sameValue,prior]
      · simp [status,withMoreInput,PhaseLayout.matchesAt,active,sameValue,Ne.symm sameValue]
    refine ⟨_,t,ready,?_,searching⟩
    by_cases keeps : max own (phase.second (prev i)) < phase.first (prev i)
    · rw [ite_eq_left keeps] at decision
      have next : phase.next i = some (phase.first (prev i)) := by
        simp only [PhaseLayout.next,active,Option.bind_some,keeps,ite_true]
      constructor
      · simpa [next,phaseMode] using decision.1
      · exact inbox
      · simpa [withMoreInput,start.outgoing,active,next,PhaseLayout.linkBlock,
          phase.firstActive i own active,phase.secondActive i own active,
          List.append_assoc] using decision.2
    · rw [ite_eq_right keeps] at decision
      have next : phase.next i = none := by
        simp only [PhaseLayout.next,active,Option.bind_some,keeps,ite_false]
      constructor
      · simpa [next,phaseMode] using decision.1
      · exact inbox
      · simpa [withMoreInput,start.outgoing,active,next,PhaseLayout.linkBlock,
          phase.firstActive i own active,phase.secondActive i own active,
          List.append_assoc] using decision.2
```

#### certificate_of_phase_chain

Local blocks can be concatenated using the future input suffix. If the chain ends with all nodes in relay mode and empty inboxes, the proposed streams bound every local evaluation.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L583)

```lean
/-- A complete contracting sequence of cyclic layouts gives a closed stream
certificate for the actual asynchronous protocol. -/
def certificate_of_phase_chain (uid : Fin n → Nat) {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) :
    StreamCertificate uid where
  stream := streamOf blocks
  closed i k := by
    have start : AtPhaseBoundary (some (uid i)) [] (initial (uid i)) := ⟨rfl,rfl,rfl⟩
    obtain ⟨trace,t,localRun,finished⟩ := chain.evaluate i start
    have permitted : ControlRun (referenceFrame (uid i) (streamOf blocks (prev i)) 0) trace t := by
      simpa [referenceFrame,withMoreInput,initial] using localRun
    have reached : referenceFrame (uid i) (streamOf blocks (prev i)) trace.length = t := by
      simpa using permitted.reference_replay
    apply reference_output_of_terminal (uid i) (streamOf blocks (prev i)) (streamOf blocks i) trace.length
    · rw [reached]
      simp [nextControl,perform,finished.mode,phaseMode,finished.incoming]
    · rw [reached]
      simpa using finished.outgoing
```

#### sends_le_logarithmic

In every initialized failure-free prefix with distinct initial identifiers, at most two sends per edge are needed per certified phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L768)

```lean
/-- The actual number of sends in any failure-free initialized execution
is bounded by two sends per edge per abstract phase. -/
theorem sends_le_logarithmic {uid : Fin n → Nat} (unique : Function.Injective uid)
    {r : IOA.Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    (live : NoStops r) (k : Nat) :
    IOA.PointToPoint.sendCount r k ≤ 2*n*(Nat.clog 2 n+1) := by
  have nonempty : ∃ i : Fin n, (some (uid i) : Option Nat) ≠ none :=
    ⟨⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩,by simp⟩
  have distinct : distinctCandidates (fun i => some (uid i)) := by
    intro i j _ _ equal
    exact unique equal
  have count : (activePositions (fun i => some (uid i))).card = n := by simp [activePositions]
  obtain ⟨blocks,chain,le⟩ := phase_chain_exists (fun i => some (uid i)) nonempty distinct
    (Nat.clog 2 n) (by rw [count]; exact Nat.le_pow_clog (by decide) n)
  exact (sends_le_phase_chain chain run live k).trans (Nat.mul_le_mul_left _ le)
```

<a id="async-peterson-fair-election"></a>

## §15.1.3 · Fair election and the maximum candidate · Why must a fair Peterson execution announce the final candidate?

A quiet state must already contain both passages of every phase. The only matching first read is the terminal holder's read of the maximum candidate.

#### eventually_no_events

The certificate bounds sends, matching FIFO deliveries, and internal actions. The announcement latch bounds local outputs.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonProgress.lean#L168)

```lean
/-- With terminal stream certificates, every stop-free execution contains
only finitely many actual events. Fairness will force its final state to
have no enabled task. -/
theorem eventually_no_events {r : Path (Config n) (Act n)} {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (certEnds : TerminalCertificate uid cert) :
    ∃ k, ∀ j ≥ k, r.events.get? j = none := by
  classical
  have cutoff (i : Fin n) :
      ∃ k, ∀ j ≥ k, ∀ t,
        (∀ v, r.events.get? j ≠ some (.send i v,t)) ∧
        (∀ v, r.events.get? j ≠ some (.receive i v,t)) ∧
        (∀ c, r.events.get? j ≠ some (.internal i c,t)) ∧
        r.events.get? j ≠ some (.respond i (),t) := by
    have sent (j : Nat) := (sends_refine_stream (cert := cert) run live i j).length_le
    have delivered (j : Nat) : (history r (receiveOn i) j).length ≤ (cert.stream i).length := by
      have sums := congrArg List.length (link_history_balance run i j)
      rw [List.length_append] at sums
      have bound := sent j
      omega
    obtain ⟨a,noSend⟩ := eventually_no_event_with r (sendOn i) (cert.stream i).length sent
    obtain ⟨b,noReceive⟩ := eventually_no_event_with r (receiveOn i) (cert.stream i).length delivered
    obtain ⟨c,noInternal⟩ := eventually_no_internal_at run live certEnds i
    obtain ⟨d,noReport⟩ := eventually_no_report run i
    refine ⟨a+b+c+d,?_⟩
    intro j past t
    exact ⟨fun v hit => noSend j (by omega) (.send i v) t v hit (by simp [sendOn]),
      fun v hit => noReceive j (by omega) (.receive i v) t v hit (by simp [receiveOn]),
      fun action => noInternal j (by omega) action t, noReport j (by omega) t⟩
  let cut (i : Fin n) := (cutoff i).choose
  let last := Finset.univ.sup cut
  refine ⟨last,?_⟩
  intro j after
  cases hit : r.events.get? j with
  | none => rfl
  | some event =>
    obtain ⟨a,t⟩ := event
    have past (i : Fin n) : cut i ≤ j := le_trans
      (Finset.le_sup (f := cut) (Finset.mem_univ i)) after
    exfalso
    cases a with
    | invoke _ x => exact x.elim
    | stop i => exact live j i t hit
    | send i v => exact ((cutoff i).choose_spec j (past i) t).1 v hit
    | receive i v => exact ((cutoff i).choose_spec j (past i) t).2.1 v hit
    | internal i c => exact ((cutoff i).choose_spec j (past i) t).2.2.1 c hit
    | respond i u =>
      cases u
      exact ((cutoff i).choose_spec j (past i) t).2.2.2 hit
```

#### eventually_quiescent

After the final event the state is constant. An enabled task would remain enabled, contradicting weak fairness.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonProgress.lean#L227)

```lean
/-- Every fair failure-free execution reaches a quiescent state. This
asserts that the state has no enabled task and remains constant. -/
theorem eventually_quiescent {r : Path (Config n) (Act n)} {cert : StreamCertificate uid}
    (fair : r.IsFairExecution (tasks uid)) (live : NoStops r)
    (certEnds : TerminalCertificate uid cert) :
    ∃ k, (∀ j ≥ k, r.stateAt j = r.stateAt k) ∧
      ∀ task, ¬ (tasks uid).Enabled task (r.stateAt k) := by
  obtain ⟨k,cut⟩ := eventually_no_events fair.1 live certEnds
  refine ⟨k,fun _ later => state_stays_after cut later,?_⟩
  intro task enabled
  rcases fair.2 task with occurs | disabled
  · obtain ⟨j,later,a,t,hit,_⟩ := occurs k
    rw [cut j later] at hit
    contradiction
  · obtain ⟨j,later,off⟩ := disabled k
    rw [state_stays_after cut later] at off
    exact off enabled
```

#### quiescent_local_plan

If a plan were unfinished at a quiet cut, its next action would be a comparison. A comparison is enabled even with an empty inbox.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L37)

```lean
/-- With the supplied input already delivered, any finite plan of local
actions has been realized by a quiescent cut. Its outputs have been sent,
and any selection made by the plan has been reported. -/
theorem quiescent_local_plan {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last)) (i : Fin n)
    {supplied : List Nat} (delivered : supplied <+: history r (receiveOn (prev i)) last)
    {trace : List Control} {t : Local}
    (plan : ControlRun (withMoreInput (initial (uid i)) supplied) trace t) :
    t.outgoing <+: history r (sendOn i) last ∧
      (t.status ≠ .searching → (node (r.stateAt last) i).status = .reported) := by
  obtain ⟨more,arrived⟩ := delivered
  obtain ⟨future,remaining,agrees⟩ := stream_conformance (cert := cert) run live last i
  let tail := more ++ future
  have suppliedWithTail : supplied ++ tail = cert.stream (prev i) := by
    simpa [tail,← List.append_assoc,arrived] using remaining
  have reload : withMoreInput (withMoreInput (initial (uid i)) supplied) tail =
      referenceFrame (uid i) (cert.stream (prev i)) 0 := by
    simp [withMoreInput,initial,referenceFrame,suppliedWithTail]
  have quiet := quiescent_shape (fun j => never_stopped run live j last) disabled i
  let steps := (history r (internalAt i) last).length
  have planRuns : trace.length ≤ steps := by
    by_contra! missed
    obtain ⟨prior,middle,ctrl,next,count,priorRun,move⟩ := plan.frontier missed
    have extended := priorRun.withMoreInput tail
    rw [reload] at extended
    have frame : actualFrame uid cert r i last = withMoreInput middle tail := by
      have replay := extended.reference_replay (k := 0)
      simpa [actualFrame,steps,count] using replay
    have inbox := agrees.incoming
    rw [quiet.2.2.1,List.nil_append,frame] at inbox
    have empty : middle.incoming = [] := by
      have lengths := congrArg List.length inbox
      change future.length = (middle.incoming ++ (more ++ future)).length at lengths
      simp only [List.length_append] at lengths
      apply List.length_eq_zero_iff.mp
      omega
    obtain ⟨a,b,c,comparison⟩ := perform_needs_input_or_comparison move empty
    have mode := agrees.stage
    rw [frame] at mode
    obtain ⟨command,t,actual⟩ := compare_has_action (mode.trans comparison)
    rw [quiet.2.2.2.1 command] at actual
    contradiction
  have extended := plan.withMoreInput tail
  rw [reload] at extended
  have replay : referenceFrame (uid i) (cert.stream (prev i)) trace.length = withMoreInput t tail := by
    simpa using extended.reference_replay (k := 0)
  have agreesOutput := agrees.outgoing
  rw [quiet.1,List.append_nil] at agreesOutput
  refine ⟨?_,?_⟩
  · have produced := reference_output_mono (uid i) (cert.stream (prev i)) planRuns
    rw [replay] at produced
    change t.outgoing <+: (actualFrame uid cert r i last).outgoing at produced
    rwa [← agreesOutput] at produced
  · intro selected
    have notSearching : (node (r.stateAt last) i).status ≠ .searching := by
      intro searching
      have earlier := reference_unselected_before (uid i) (cert.stream (prev i))
        planRuns (agrees.unselected.mp searching)
      rw [replay] at earlier
      exact selected earlier
    cases status : (node (r.stateAt last) i).status
    · exact (notSearching status).elim
    · exact (quiet.2.2.2.2 status).elim
    · rfl
```

#### quiescent_first_passage

The planned actions using previously delivered phases produce each active candidate. Relay segments then carry those candidates around the ring.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L155)

```lean
/-- The first passage starts at active nodes' pre-queued candidates and
extends through each backward relay segment. -/
theorem quiescent_first_passage {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last))
    (phase : PhaseLayout n) (nonempty : ∃ i, phase.active i ≠ none)
    {past : Fin n → List Nat} (plans : PhasePlans uid phase.active past)
    (sent : ∀ i, past i <+: history r (sendOn i) last) (i : Fin n) :
    past i ++ [phase.first i] <+: history r (sendOn i) last := by
  suffices ∀ d e, activeDistance phase.active nonempty e = d →
      past e ++ [phase.first e] <+: history r (sendOn e) last by
    exact this _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i distance
    obtain ⟨trace,s,before,start⟩ := plans i
    cases atNode : phase.active i with
    | some own =>
      have delivered : past (prev i) <+: history r (receiveOn (prev i)) last := by
        rw [quiescent_received_eq_sent run live disabled]
        exact sent _
      have output := (quiescent_local_plan (cert := cert) run live disabled i delivered before).1
      simpa [start.outgoing,atNode,phase.firstActive i own atNode] using output
    | none =>
      have smaller : activeDistance phase.active nonempty (prev i) < d := by
        have eq := activeDistance_relay nonempty atNode
        omega
      have inbound := ih (activeDistance phase.active nonempty (prev i)) smaller (prev i) rfl
      rw [← quiescent_received_eq_sent run live disabled] at inbound
      have mode : s.stage = .relay := by simpa [phaseMode,atNode] using start.mode
      obtain ⟨t,after,produced⟩ :=
        simulate_first_relay (value := phase.first (prev i)) mode start.incoming
      have output := (quiescent_local_plan (cert := cert) run live disabled i inbound
        (splice_plan before after)).1
      simpa [produced,start.outgoing,atNode,phase.firstRelay i atNode] using output
```

#### quiescent_second_passage

An active process's first read forwards the first incoming candidate. Relay segments complete the second passage.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L192)

```lean
/-- After the first passage, active nodes have their first read and the
second passage again extends through each relay segment. -/
theorem quiescent_second_passage {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last))
    (phase : PhaseLayout n) (nonempty : ∃ i, phase.active i ≠ none)
    {past : Fin n → List Nat} (plans : PhasePlans uid phase.active past)
    (first : ∀ i, past i ++ [phase.first i] <+: history r (sendOn i) last) (i : Fin n) :
    past i ++ phase.linkBlock i <+: history r (sendOn i) last := by
  suffices ∀ d e, activeDistance phase.active nonempty e = d →
      past e ++ phase.linkBlock e <+: history r (sendOn e) last by
    exact this _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i distance
    obtain ⟨trace,s,before,start⟩ := plans i
    cases atNode : phase.active i with
    | some own =>
      have mode : s.stage = .first own := by simpa [phaseMode,atNode] using start.mode
      obtain ⟨t,after,produced⟩ :=
        simulate_first_read (value := phase.first (prev i)) mode start.incoming
      have inbound := first (prev i)
      rw [← quiescent_received_eq_sent run live disabled] at inbound
      have output := (quiescent_local_plan (cert := cert) run live disabled i inbound
        (splice_plan before after)).1
      simpa [produced,start.outgoing,atNode,PhaseLayout.linkBlock,List.append_assoc,
        phase.firstActive i own atNode,phase.secondActive i own atNode] using output
    | none =>
      have smaller : activeDistance phase.active nonempty (prev i) < d := by
        have eq := activeDistance_relay nonempty atNode
        omega
      have inbound := ih (activeDistance phase.active nonempty (prev i)) smaller (prev i) rfl
      rw [← quiescent_received_eq_sent run live disabled] at inbound
      have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .relay := by
        simpa [phaseMode,atNode,withMoreInput] using start.mode
      have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
          phase.first (prev i) :: phase.second (prev i) :: [] := by
        simp [withMoreInput,PhaseLayout.linkBlock,start.incoming]
      obtain ⟨t,after,_,_,_,produced⟩ := relay_phase_block mode input
      have output := (quiescent_local_plan (cert := cert) run live disabled i inbound
        (splice_plan before after)).1
      simpa [produced,start.outgoing,atNode,withMoreInput,PhaseLayout.linkBlock,
        phase.firstRelay i atNode,phase.secondRelay i atNode] using output
```

#### quiescent_realizes_streams

After both passages of a phase the next local comparison plan has all required inputs. Iteration gives the entire stream on every edge.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L252)

```lean
/-- A stop-free quiescent execution has transmitted the entire certified
stream. This excludes early deadlock during either passage of a phase. -/
theorem quiescent_realizes_streams {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last)) {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) (i : Fin n) :
    history r (sendOn i) last = streamOf blocks i := by
  have complete := quiescent_phase_chain (cert := certificate_of_phase_chain uid chain)
    run live disabled chain phasePlans_init (past := fun _ => []) (fun _ => ⟨_,rfl⟩) i
  have sound := sends_refine_stream (cert := certificate_of_phase_chain uid chain) run live i last
  apply sound.eq_of_length_le
  exact complete.length_le
```

#### unique_maximum_match

When more than one process is active, its previous active position is different. Distinctness prevents a match. The terminal holder has the original maximum.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonPhases.lean#L681)

```lean
/-- The terminal phase is the only phase where a first read can match.
Its last active node holds the original maximum candidate value. -/
theorem PhaseChain.unique_maximum_match {active final : Fin n → Option Nat}
    {blocks : List (PhaseLayout n)} (chain : PhaseChain active blocks final)
    (empty : final = fun _ => none) (maximum : Nat)
    (present : ∃ i, active i = some maximum)
    (upper : ∀ i, active i ≠ none → candidateValue active i ≤ maximum) :
    ∃ leader, (∃ p ∈ blocks, p.matchesAt leader) ∧
      ∀ i p, p ∈ blocks → p.matchesAt i → i = leader ∧ p.active i = some maximum := by
  induction chain with
  | nil active =>
    obtain ⟨i,here⟩ := present
    rw [empty] at here
    contradiction
  | @cons phase rest final nonempty distinct canonical chain ind =>
    obtain ⟨top,presentTop⟩ := present
    have topActive : phase.active top ≠ none := by rw [presentTop]; simp
    by_cases another : ∃ j, j ≠ top ∧ phase.active j ≠ none
    · obtain ⟨other,notTop,otherActive⟩ := another
      have topValue : candidateValue phase.active top = maximum := by
        simp [candidateValue,presentTop]
      have preserve := next_retains_value nonempty distinct topActive
        (fun j there => topValue.symm ▸ upper j there) otherActive notTop
      have successorPresent : ∃ i, phase.next i = some maximum := by
        obtain ⟨i,retained⟩ := preserve
        exact ⟨i,by simpa [← canonical,topValue] using retained⟩
      have successorUpper (i : Fin n) (there : phase.next i ≠ none) :
          candidateValue phase.next i ≤ maximum := by
        have atCanonical : (layoutOfActive phase.active nonempty).next i ≠ none := by
          simpa [← canonical] using there
        have elected := (next_adoption nonempty atCanonical).2.1
        have valueEq : candidateValue phase.next i =
            candidateValue phase.active (previousActive phase.active nonempty i) := by
          simp [candidateValue,← canonical] at elected ⊢
          rw [elected]
          rfl
        rw [valueEq]
        exact upper _ (previous_active nonempty i)
      obtain ⟨leader,⟨selected,member,hit⟩,only⟩ := ind empty successorPresent successorUpper
      refine ⟨leader,⟨selected,List.mem_cons_of_mem _ member,hit⟩,?_⟩
      intro i p inList matchesHere
      rcases List.mem_cons.mp inList with same | later
      · subst p
        have hitCanonical : (layoutOfActive phase.active nonempty).matchesAt i := by
          simpa [← canonical] using matchesHere
        have sole := matching_position_only nonempty distinct hitCanonical
        exact (notTop ((sole other otherActive).trans (sole top topActive).symm)).elim
      · exact only i p later matchesHere
    · have sole (i : Fin n) (there : phase.active i ≠ none) : i = top := by
        by_contra bad
        exact another ⟨i,bad,there⟩
      have now := only_position_matches nonempty topActive sole
      have stops : phase.next = fun _ => none := by
        simpa [← canonical] using sole_phase_retires nonempty sole
      have noTail := chain.empty_of_no_active stops
      subst rest
      refine ⟨top,⟨phase,by simp,by simpa [← canonical] using now⟩,?_⟩
      intro i p inList matchThere
      have same : p = phase := by simpa using inList
      subst p
      have activeI : phase.active i ≠ none := by
        rw [matchThere]
        simp
      have eq : i = top := sole i activeI
      subst i
      exact ⟨rfl,presentTop⟩
```

#### election_correct

The same process is the only possible announcer on a legal stop-free schedule. Every fair stop-free schedule supplies its actual output.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonElection.lean#L317)

```lean
/-- A common selecting node holds the original maximum. It is the sole
possible announcer in legal failure-free executions and it announces on
every fair failure-free execution. -/
theorem election_correct (uid : Fin n → Nat) (distinct : Function.Injective uid)
    {top : Fin n} (maximum : ∀ i, uid i ≤ uid top) :
    ∃ leader blocks, PhaseChain (fun i => some (uid i)) blocks (fun _ => none) ∧
      (∃ phase ∈ blocks, phase.matchesAt leader ∧ phase.active leader = some (uid top)) ∧
      (∀ r : Path (Config n) (Act n), r.IsExecution (network uid) → NoStops r →
        ∀ i k t, r.events.get? k = some (.respond i (),t) → i = leader) ∧
      (∀ r : Path (Config n) (Act n), r.IsFairExecution (tasks uid) → NoStops r →
        ∃ k t, r.events.get? k = some (.respond leader (),t) ∧
          ∀ i j s, r.events.get? j = some (.respond i (),s) → i = leader ∧ j = k) := by
  have nonempty : ∃ i, (some (uid i) : Option Nat) ≠ none := ⟨top,by simp⟩
  have unique : distinctCandidates (fun i => some (uid i)) := by
    intro i j _ _ same
    exact distinct same
  have count : (activePositions (fun i => some (uid i))).card = n := by simp [activePositions]
  obtain ⟨blocks,chain,_⟩ := phase_chain_exists _ nonempty unique (Nat.clog 2 n)
    (by rw [count]; exact Nat.le_pow_clog (by decide) n)
  obtain ⟨leader,⟨phase,member,selected⟩,only⟩ := chain.unique_maximum_match rfl (uid top)
    ⟨top,rfl⟩ (fun i _ => maximum i)
  have safety (r : Path (Config n) (Act n)) (run : r.IsExecution (network uid)) (live : NoStops r)
      (i : Fin n) (k : Nat) (t : Config n) (hit : r.events.get? k = some (.respond i (),t)) :
      i = leader := by
    obtain ⟨p,inChain,matchThere⟩ := announcement_matches_phase run live chain hit
    exact (only i p inChain matchThere).1
  refine ⟨leader,blocks,chain,⟨phase,member,selected,(only leader phase member selected).2⟩,safety,?_⟩
  intro r run live
  obtain ⟨k,t,spoke⟩ := phase_match_eventually_announces run live chain ⟨phase,member,selected⟩
  refine ⟨k,t,spoke,?_⟩
  intro i j s other
  have same := safety r run.1 live i j s other
  subst i
  exact ⟨rfl,announce_once run.1 other spoke⟩
```

<a id="async-peterson-linear-time"></a>

## §15.1.3 · Linear time under task deadlines · Why does the elapsed time grow only linearly with ring size?

Bound the causal distance to a matching first read, then charge actual control, send and delivery occurrences.

#### physical_marks_separated

Two adjacent active positions cannot both survive. The proof uses the strict comparison at each surviving process.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTimeGeometry.lean#L197)

```lean
/-- The transition used by the real Peterson FIFO certificate preserves
the subset and spacing needed for the lifted route bound. -/
theorem physical_marks_separated (origin : Fin n) {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none)
    (more : ∃ i, (layoutOfActive active nonempty).next i ≠ none) :
    (physicalMarks origin active nonempty).Separated
      (physicalMarks origin (layoutOfActive active nonempty).next more) := by
  refine ⟨fun p kept => (survivor_inequalities nonempty kept).1,?_⟩
  intro p kept before
  change (layoutOfActive active nonempty).next
    (backwardsLift origin ((physicalMarks origin active nonempty).next p)) ≠ none at before
  rw [physical_marks_next_node] at before
  have far := (survivor_inequalities nonempty kept).2.2
  have near := (survivor_inequalities nonempty before).2.1
  exact (Nat.not_lt_of_ge far.le) near
```

#### timed_next_delivery_rank

Once the send occurred and preceding deliveries reached their rank, FIFO conservation guarantees a queue head.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTimedServices.lean#L428)

```lean
/-- A delivery occurrence is due once its send and all previous
deliveries have happened. The balance equation supplies a queue head
without assuming any per-message scheduling rule. -/
theorem timed_next_delivery_rank (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time) {e : Fin n} {rank : Nat} {limit : ℝ≥0} {d : Duration}
    (deadline : bound (timedDeliveryTask uid e) = some d)
    (previous : CountBy r time (receiveOn e) rank limit)
    (sent : CountBy r time (sendOn e) (rank+1) limit) :
    CountBy r time (receiveOn e) (rank+1) (limit+d.val) := by
  obtain ⟨a,byLimit,receiveRank,sendRank⟩ := common_count_cut previous sent
  by_cases already : rank+1 ≤ (history r (receiveOn e) a).length
  · exact ⟨a,byLimit.trans le_self_add,already⟩
  have ready : queue (r.stateAt a) e ≠ [] := by
    intro empty
    have lengthEq := congrArg List.length (link_history_balance run e a)
    simp only [empty,List.append_nil] at lengthEq
    omega
  obtain ⟨j,after,⟨v,t,received⟩,due,first⟩ := timed_delivery_service run clock deadline ready
  have exactCount := length_after_first_selection (receiveOn e) (v := v) after (by
    intro k lo hi label state p hit selected
    cases label with
    | receive atEdge msg =>
      have same : atEdge = e := by
        by_contra different
        simp [receiveOn,different] at selected
      subst atEdge
      exact first k lo hi ⟨msg,state,hit⟩
    | invoke | respond | stop | internal | send => simp [receiveOn] at selected) received
    (by simp [receiveOn])
  exact ⟨j+1,due.trans (add_le_add byLimit le_rfl),by rw [exactCount]; omega⟩
```

#### timed_next_control_rank

The delivered prefix and the preceding local control rank supply the next action’s readiness.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTimedServices.lean#L531)

```lean
/-- A next local control occurrence is due when its predecessor
occurrences and its necessary input prefix have happened. A compare
does not wait for a new receive. -/
theorem timed_next_control_rank {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (clock : r.Admissible (tasks uid) bound time) {i : Fin n} {rank : Nat} {limit : ℝ≥0} {d : Duration}
    (deadline : bound (timedControlTask uid i) = some d)
    (previous : CountBy r time (internalAt i) rank limit)
    (arrivals : CountBy r time (receiveOn (prev i))
      (referenceInputsNeeded (uid i) (cert.stream (prev i)) rank) limit) :
    CountBy r time (internalAt i) (rank+1) (limit+d.val) := by
  obtain ⟨a,byLimit,controlRank,inputRank⟩ := common_count_cut previous arrivals
  by_cases already : rank+1 ≤ (history r (internalAt i) a).length
  · exact ⟨a,byLimit.trans le_self_add,already⟩
  have exactRank : (history r (internalAt i) a).length = rank := by omega
  have exactFrame : actualFrame uid cert r i a =
      referenceFrame (uid i) (cert.stream (prev i)) rank := by simp [actualFrame,exactRank]
  have accounting := reference_inputs_accounted (cert := cert) run live i a
  obtain ⟨_,_,agreement⟩ := stream_conformance (cert := cert) run live a i
  have ready : ControlReady (node (r.stateAt a) i) := by
    unfold ControlReady
    rw [agreement.stage,exactFrame]
    rw [exactFrame] at accounting
    cases mode : (referenceFrame (uid i) (cert.stream (prev i)) rank).stage
    case compare => trivial
    all_goals
      have nextInput :
          (cert.stream (prev i)).length - (referenceFrame (uid i) (cert.stream (prev i)) rank).incoming.length + 1 ≤
            (history r (receiveOn (prev i)) a).length := by
        simpa [referenceInputsNeeded,mode] using inputRank
      intro empty
      simp only [empty,List.length_nil,Nat.add_zero] at accounting
      omega
  obtain ⟨j,after,⟨cmd,t,executed⟩,due,first⟩ := timed_control_service run live clock deadline ready
  have exactCount := length_after_first_selection (internalAt i) (v := cmd) after (by
    intro k lo hi label state p hit selected
    cases label with
    | internal atNode cmd =>
      have same : atNode = i := by
        by_contra different
        simp [internalAt,different] at selected
      subst atNode
      exact first k lo hi ⟨cmd,state,hit⟩
    | invoke | respond | stop | receive | send => simp [internalAt] at selected) executed
    (by simp [internalAt])
  exact ⟨j+1,due.trans (add_le_add byLimit le_rfl),by rw [exactCount]; omega⟩
```

#### ranked_phase_prerequisites

Every phase uses two incoming ranks. The local frame gives the precise production count after each read.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTimedRanks.lean#L130)

```lean
/-- The phase-relative first and second receive prerequisites and the
production ranks of both passages. The compare action needs no third
receive at an active process. -/
theorem ranked_phase_prerequisites {uid : Fin n → Nat} {past future : List (PhaseLayout n)}
    {phase : PhaseLayout n}
    (chain : PhaseChain (fun x => some (uid x)) (past ++ phase::future) (fun _ => none))
    (i : Fin n) :
    let p := (phaseControlHistory past i).length
    let input := streamOf (past ++ phase::future) (prev i)
    referenceInputsNeeded (uid i) input p = 2*past.length+1 ∧
      referenceInputsNeeded (uid i) input (p+1) = 2*past.length+2 ∧
      (referenceFrame (uid i) input p).outgoing.length = 2*past.length+(phase.active i).toList.length ∧
      (referenceFrame (uid i) input (p+1)).outgoing.length =
        2*past.length+(phase.active i).toList.length+1 ∧
      (referenceFrame (uid i) input (p+2)).outgoing.length = 2*past.length+2 ∧
      (phase.active i ≠ none → referenceInputsNeeded (uid i) input (p+2) = 2*past.length+2) ∧
      (phase.matchesAt i → (referenceFrame (uid i) input (p+1)).status ≠ .searching) := by
  let p := (phaseControlHistory past i).length
  let input := streamOf (past ++ phase::future) (prev i)
  let s := referenceFrame (uid i) input p
  let x := phase.first (prev i)
  let y := phase.second (prev i)
  let remaining := streamOf future (prev i)
  obtain ⟨mode,_,produced⟩ := reference_at_ranked_phase chain i
  have incoming : s.incoming = x :: y :: remaining := rfl.trans (by
    have h := (reference_at_ranked_phase chain i).2.1
    simpa [s,p,input,x,y,remaining,streamOf,PhaseLayout.linkBlock] using h)
  have total : input.length = 2*past.length+2+remaining.length := by
    dsimp [input,remaining]
    rw [stream_of_length,stream_of_length]
    simp only [List.length_append,List.length_cons]
    omega
  have outLen : s.outgoing.length = 2*past.length+(phase.active i).toList.length := by
    change s.outgoing = _ at produced
    rw [produced,List.length_append,stream_of_length]
  change referenceInputsNeeded (uid i) input p = _ ∧ _ ∧ s.outgoing.length = _ ∧ _
  cases activity : phase.active i with
  | none =>
    have relay : s.stage = .relay := by simpa [s,p,input,activity,phaseMode] using mode
    let s1 : Local := {s with incoming := y::remaining,outgoing := s.outgoing ++ [x]}
    let s2 : Local := {s1 with incoming := remaining,outgoing := s1.outgoing ++ [y]}
    have first : referenceFrame (uid i) input (p+1) = s1 := by
      change (perform s (nextControl s)).getD s = s1
      simp [nextControl,perform,relay,incoming,s1]
    have second : referenceFrame (uid i) input (p+2) = s2 := by
      rw [show p+2 = (p+1)+1 by omega,referenceFrame,first]
      simp [nextControl,perform,relay,s1,s2]
    rw [activity] at outLen
    refine ⟨?_,?_,outLen,?_,?_,by simp,by simp [PhaseLayout.matchesAt,activity]⟩
    · change input.length - s.incoming.length + (match s.stage with | .compare .. => 0 | _ => 1) = _
      simp [relay,incoming,total]
      omega
    · change input.length - (referenceFrame (uid i) input (p+1)).incoming.length +
        (match (referenceFrame (uid i) input (p+1)).stage with | .compare .. => 0 | _ => 1) = _
      rw [first]
      simp [s1,total,relay]
      omega
    · rw [first]
      simp [s1,outLen]
    · rw [second]
      simp [s2,s1,outLen]
  | some own =>
    have activeNow : s.stage = .first own := by simpa [s,p,input,activity,phaseMode] using mode
    let s1 : Local := {s with
      stage := .second own x
      incoming := y::remaining
      outgoing := s.outgoing ++ [x]
      status := if x=own ∧ s.status = .searching then .chosen else s.status}
    let s2 : Local := {s1 with stage := .compare own x y,incoming := remaining}
    have first : referenceFrame (uid i) input (p+1) = s1 := by
      change (perform s (nextControl s)).getD s = s1
      simp [nextControl,perform,activeNow,incoming,s1]
    have second : referenceFrame (uid i) input (p+2) = s2 := by
      rw [show p+2 = (p+1)+1 by omega,referenceFrame,first]
      simp [nextControl,perform,s1,s2]
    rw [activity] at outLen
    refine ⟨?_,?_,outLen,?_,?_,?_,?_⟩
    · change input.length - s.incoming.length + (match s.stage with | .compare .. => 0 | _ => 1) = _
      simp [activeNow,incoming,total]
      omega
    · change input.length - (referenceFrame (uid i) input (p+1)).incoming.length +
        (match (referenceFrame (uid i) input (p+1)).stage with | .compare .. => 0 | _ => 1) = _
      rw [first]
      simp [s1,total]
      omega
    · rw [first]
      simp [s1,outLen]
    · rw [second]
      simp [s2,s1,outLen]
    · intro _
      change input.length - (referenceFrame (uid i) input (p+2)).incoming.length +
        (match (referenceFrame (uid i) input (p+2)).stage with | .compare .. => 0 | _ => 1) = _
      rw [second]
      simp [s2,total]

    · intro matched
      change phase.active i = some x at matched
      rw [activity] at matched
      have equal : x = own := (Option.some.inj matched).symm
      rw [first]
      by_cases searching : s.status = .searching <;> simp [s1,equal,searching]
```

#### length_le

The active-marker envelope bounds spatial travel. Each physical hop, preceding FIFO rank or lower local layer uses a finite part of the path budget.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTimingGraph.lean#L212)

```lean
theorem length_le (walk : TimingWalk marks a b length)
    (separated : ∀ k, k+1 ≤ a.phase → (marks k).Separated (marks (k+1))) :
    length ≤ 4*(4*n+a.passage)+3 := by
  have position := (b.offset_le_envelope marks).trans ((walk.envelope_le separated).trans
    ((a.envelope_le_four marks).trans ((marks a.phase).four_within_turns a.offset)))
  exact dependency_steps_of_displacement (n := n) walk.ranked position
```

#### timing_deadline_of_service

Induction on the remaining path length charges one service bound for each stage of the prerequisite graph.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTimingGraph.lean#L221)

```lean
/-- Charge one service bound to each event on the longest prerequisite
path. Validity can restrict the graph to a finite prefix of phases. -/
theorem timing_deadline_of_service {marks : TimingMarks n} {valid : TimingEvent → Prop}
    {ready : TimingEvent → ℝ≥0 → Prop} (cost : ℝ≥0)
    (inherits : ∀ {a b}, TimingDependency marks a b → valid a → valid b)
    (service : ∀ a, valid a → ∀ t,
      (∀ b, TimingDependency marks a b → ready b t) → ready a (t+cost))
    {event : TimingEvent} (legal : valid event)
    (separated : ∀ k, k+1 ≤ event.phase → (marks k).Separated (marks (k+1))) :
    ready event ((↑(4*(4*n+event.passage)+3+1) : ℝ≥0)*cost) := by
  suffices bounded : ∀ d a, valid a →
      (∀ b length, TimingWalk marks a b length → length ≤ d) →
      ready a ((↑(d+1) : ℝ≥0)*cost) from
    bounded _ event legal (fun _ _ walk => walk.length_le separated)
  intro d
  induction d with
  | zero =>
    intro a validA bound
    simpa using service a validA 0 (fun b edge =>
      False.elim (by have := bound b 1 (.step edge (.empty b)); omega))
  | succ d ih =>
    intro a validA bound
    have done := service a validA (↑(d+1)*cost) (fun b edge =>
      ih b (inherits edge validA) (fun c length walk =>
        Nat.le_of_succ_le_succ (bound c (length+1) (.step edge walk))))
    simpa [Nat.cast_add,add_mul] using done
```

#### election_within_linear_time

With no stops and the stated local and channel task deadlines, the matching first read leads to the unique announcement by 29n(ℓ + d).

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTime.lean#L268)

```lean
/-- For the unidirectional FIFO Peterson network with distinct IDs and no
stops, the unique announcement occurs within a linear deadline. Each
local task has service bound ell and each link has delivery bound delay.
The selected candidate is the original maximum, possibly at another node. -/
theorem election_within_linear_time (uid : Fin n → Nat) (distinct : Function.Injective uid)
    {top : Fin n} (maximum : ∀ i, uid i ≤ uid top)
    {r : Path (Config n) (Act n)} {bound : (tasks uid).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network uid)) (live : NoStops r) (clock : r.Admissible (tasks uid) bound time)
    {ell delay : Duration}
    (sends : ∀ i, bound (timedSendTask uid i) = some ell)
    (controls : ∀ i, bound (timedControlTask uid i) = some ell)
    (deliveries : ∀ i, bound (timedDeliveryTask uid i) = some delay)
    (outputs : ∀ i, bound (timedOutputTask uid i) = some ell) :
    ∃ leader j t, r.events.get? j = some (.respond leader (),t) ∧
      time (j+1) ≤ (↑(29*n) : ℝ≥0)*(ell.val+delay.val) ∧
      (∀ i k s, r.events.get? k = some (.respond i (),s) → i = leader ∧ k = j) ∧
      ∃ blocks, PhaseChain (fun i => some (uid i)) blocks (fun _ => none) ∧
        ∃ phase ∈ blocks, phase.matchesAt leader ∧ phase.active leader = some (uid top) := by
  have nonempty : ∃ i, (some (uid i) : Option Nat) ≠ none := ⟨top,by simp⟩
  have unique : distinctCandidates (fun i => some (uid i)) := by
    intro i j _ _ same
    exact distinct same
  have count : (activePositions (fun i => some (uid i))).card = n := by simp [activePositions]
  obtain ⟨phases,chain,phaseBound⟩ := phase_chain_exists _ nonempty unique (Nat.clog 2 n)
    (by rw [count]; exact Nat.le_pow_clog (by decide) n)
  obtain ⟨leader,⟨phase,member,selected⟩,only⟩ := chain.unique_maximum_match rfl (uid top)
    ⟨top,rfl⟩ (fun i _ => maximum i)
  obtain ⟨k,valid,atPhase⟩ := List.mem_iff_getElem.mp member
  let root : TimingEvent := ⟨k,0,.readFirst⟩
  have first := timing_deadline_of_service (n := n)
    (marks := chainMarks leader chain) (valid := fun e => e.phase < phases.length)
    (ready := timingReady phases leader r time) (ell.val+delay.val)
    (fun edge h => Nat.lt_of_le_of_lt edge.phase_le h)
    (physical_timing_service chain leader run live clock sends controls deliveries)
    (event := root) valid (fun _ h => chain_marks_separated leader chain (Nat.lt_of_le_of_lt h valid))
  let cost := ell.val+delay.val
  have firstRead : CountBy r time (internalAt leader) (phaseWork phases leader k+1)
      ((↑(4*(4*n+2*k)+4) : ℝ≥0)*cost) := by
    exact first
  have split := phase_split phases valid
  have cut := chain
  rw [← split] at cut
  have matchAt : phases[k].matchesAt leader := atPhase ▸ selected
  obtain ⟨j,t,hit,onTime⟩ := timed_ranked_phase_announcement cut run live clock
    matchAt (outputs leader) firstRead
  have logarithm := Nat.clog_le_of_le_pow (b := 2) (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
  have positive : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have countBound : 4*(4*n+2*k)+4+1 ≤ 29*n := by omega
  have castBound : (↑(4*(4*n+2*k)+4) : ℝ≥0)+1 ≤ ↑(29*n) := by exact_mod_cast countBound
  have timeBound : time (j+1) ≤ (↑(29*n) : ℝ≥0)*cost := by
    apply onTime.trans
    calc
      _ ≤ (↑(4*(4*n+2*k)+4) : ℝ≥0)*cost+cost := add_le_add_right le_self_add _
      _ = ((↑(4*(4*n+2*k)+4) : ℝ≥0)+1)*cost := by rw [add_mul,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right castBound zero_le
  refine ⟨leader,j,t,hit,timeBound,?_,phases,chain,phase,member,selected,(only _ _ member selected).2⟩
  intro i l s another
  obtain ⟨p,inChain,matched⟩ := announcement_matches_phase run live chain another
  have same := (only i p inChain matched).1
  subst i
  exact ⟨rfl,announce_once run another hit⟩
```

#### election_timeUntil_le

Uniqueness fixes the actual event position. The supremum over admissible clocks of the fair path satisfies the same deadline.

[Lean source](../DistributedAlgorithms/IOA/AsyncPetersonTime.lean#L330)

```lean
/-- The same unique occurrence satisfies the bound when time is measured
by the supremum over admissible clocks on the fixed fair execution. -/
theorem election_timeUntil_le (uid : Fin n → Nat) (distinct : Function.Injective uid)
    {top : Fin n} (maximum : ∀ i, uid i ≤ uid top)
    {r : Path (Config n) (Act n)} {bound : (tasks uid).Task → Option Duration}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r)
    (domain : Nonempty (r.Clock run bound))
    {ell delay : Duration}
    (sends : ∀ i, bound (timedSendTask uid i) = some ell)
    (controls : ∀ i, bound (timedControlTask uid i) = some ell)
    (deliveries : ∀ i, bound (timedDeliveryTask uid i) = some delay)
    (outputs : ∀ i, bound (timedOutputTask uid i) = some ell) :
    ∃ (leader : Fin n) (event : r.EventOccurrence) (t : Config n),
      r.events.get? event.val = some (.respond leader (),t) ∧
      r.timeUntil run bound domain event ≤
        (((↑(29*n) : ℝ≥0)*(ell.val+delay.val)) : ℝ≥0∞) := by
  obtain ⟨first⟩ := domain
  obtain ⟨leader,j,t,hit,_,only,_⟩ := election_within_linear_time uid distinct maximum
    run.1 live first.property sends controls deliveries outputs
  let event : r.EventOccurrence := ⟨j,by rw [hit]; rfl⟩
  refine ⟨leader,event,t,hit,?_⟩
  apply iSup_le
  intro clock
  obtain ⟨i,k,s,found,byTime,_,_⟩ := election_within_linear_time uid distinct maximum
    run.1 live clock.property sends controls deliveries outputs
  have pos := (only i k s found).2
  apply ENNReal.coe_le_coe.mpr
  change clock.val (j+1) ≤ _
  rwa [pos] at byTime
```

<a id="async-burns-open-line-replay"></a>

## §15.1.4 · Open lines and delayed boundary deliveries · How much of two executions survives when their lines are joined?

Postpone deliveries over both former cuts. The replay preserves each local history and still counts every actual send.

#### boundaryQuiet

Only deliveries on interior edges may occur. Sends on all edges still enter FIFO queues and count toward the cost.

[Lean source](../DistributedAlgorithms/IOA/BurnsRingModel.lean#L98)

```lean
def boundaryQuiet (internalEdge : Edge Node → Prop) : Act Node Message Private → Prop
  | .receive e _ => internalEdge e
  | .stop _ => False
  | _ => True
```

#### replay_step

Every retained delivery has the embedded recipient. Every send updates the queue of the embedded source and port.

[Lean source](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L149)

```lean
/-- An open-line step can be replayed verbatim inside a larger network.
Only enabled deliveries need their receiver preserved. -/
theorem replay_step (inj : Function.Injective f)
    (fits : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    {s t : Config Small State Message} {a : Act Small Message Private}
    (move : (network P target ids).step s a t) (allowed : boundaryQuiet inside a)
    (base : Config Large State Message) :
    (network P target' ids').step (overlay f s base) (mapAction f a) (overlay f t base) := by
  refine ⟨?_,?_⟩
  · intro absent
    apply move.1
    apply (familyRole_absent_iff _ _).2
    intro c
    rw [← role_on_image (P := P) (ids' := ids') (ids := ids) inj fits allowed c]
    exact (familyRole_absent_iff _ _).1 absent (mapComponent f c)
  · have participates (c : Component Small (Edge Small)) :
        Participates (PointToPoint.family (endpoints P target' ids') (mapComponent f c))
          (overlay f s base (mapComponent f c)) (mapAction f a) (overlay f t base (mapComponent f c)) := by
      have original := move.2 c
      rw [overlay_image inj,overlay_image inj]
      unfold Participates at original ⊢
      rw [role_on_image (P := P) (ids := ids) inj fits allowed c]
      simp_all [step_on_image (P := P) (ids := ids) (ids' := ids') inj fits allowed c]
    intro c
    cases c with
    | inl i =>
      by_cases image : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := image
        exact participates (.inl j)
      · unfold Participates
        rw [role_outside_node (P := P) (ids' := ids') fits allowed image]
        simp only [ite_true]
        change node (overlay f t base) i = node (overlay f s base) i
        rw [overlay_other_node s base image,overlay_other_node t base image]
    | inr e =>
      obtain ⟨i,d⟩ := e
      by_cases image : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := image
        exact participates (.inr (j,d))
      · unfold Participates
        rw [role_outside_edge (P := P) (target' := target') (ids' := ids') (a := a) image]
        simp only [ite_true]
        change queue (overlay f t base) (i,d) = queue (overlay f s base) (i,d)
        rw [overlay_other_queue s base image,overlay_other_queue t base image]
```

#### replay_execution

Lift the step argument over an entire legal prefix, with components outside the image unchanged.

[Lean source](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L194)

```lean
/-- Replaying the finite prefix preserves all sends, including delayed
sends at the boundary, and leaves the unoccupied part of the ring fixed. -/
theorem replay_execution (inj : Function.Injective f)
    (fits : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    {s t : Config Small State Message} {trace : List (Act Small Message Private)}
    (run : Execution (network P target ids) s trace t)
    (allowed : ∀ a ∈ trace, boundaryQuiet inside a) (base : Config Large State Message) :
    Execution (network P target' ids') (overlay f s base) (trace.map (mapAction f))
      (overlay f t base) := by
  induction run with
  | nil => exact .nil _
  | cons move _ prior =>
    exact .cons (replay_step inj fits move (allowed _ List.mem_cons_self) base)
      (prior (fun a mem => allowed a (List.mem_cons_of_mem _ mem)))
```

#### replay_disjoint_lines

After replaying one line, the components of the disjoint copy still have their initial states and queues.

[Lean source](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L286)

```lean
/-- Replay two disjoint initialized open lines consecutively. Deliveries on
their boundary links remain delayed while both send counts are retained. -/
theorem replay_disjoint_lines {Other : Type} [DecidableEq Other] {g : Other → Large}
    {otherTarget : Edge Other → Other} {otherIDs : Other → Nat} {otherInside : Edge Other → Prop}
    (injF : Function.Injective f) (injG : Function.Injective g) (disjoint : ∀ i j, f i ≠ g j)
    (fitsF : ∀ e, inside e → target' (mapEdge f e) = f (target e))
    (fitsG : ∀ e, otherInside e → target' (mapEdge g e) = g (otherTarget e))
    (idsF : ∀ i, ids' (f i) = ids i) (idsG : ∀ i, ids' (g i) = otherIDs i)
    {s t : Config Small State Message} {u v : Config Other State Message}
    {a : List (Act Small Message Private)} {b : List (Act Other Message Private)}
    (startsF : (network P target ids).initial s) (startsG : (network P otherTarget otherIDs).initial u)
    (first : Execution (network P target ids) s a t)
    (second : Execution (network P otherTarget otherIDs) u b v)
    (allowedF : ∀ e ∈ a, boundaryQuiet inside e)
    (allowedG : ∀ e ∈ b, boundaryQuiet otherInside e) :
    ∃ before after, (network P target' ids').initial before ∧
      Execution (network P target' ids') before (a.map (mapAction f) ++ b.map (mapAction g)) after ∧
        sends (a.map (mapAction f) ++ b.map (mapAction g)) = sends a + sends b := by
  obtain ⟨base,baseInit⟩ := (network P target' ids').initialized
  let mid := overlay f t (overlay g u base)
  have ready : overlay g u mid = mid := overlay_of_image injG (disjoint_overlay injG disjoint t u base)
  have prefixMove : Execution (network P target' ids') (overlay f s (overlay g u base))
      (a.map (mapAction f)) mid := replay_execution injF fitsF first allowedF _
  have suffixMove := replay_execution (ids' := ids') injG fitsG second allowedG mid
  rw [ready] at suffixMove
  exact ⟨_,_,overlay_initial injF idsF startsF (overlay_initial injG idsG startsG baseInit),
    append_execution prefixMove suffixMove,by simp [sends_append]⟩
```

#### close_two_lines

The two histories remain legal at their new positions. The send count is the sum of the original counts.

[Lean source](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L381)

```lean
/-- Close two open lines into a ring and retain both finite executions.
The two connections can carry sends immediately while their deliveries
are postponed past this prefix. -/
theorem close_two_lines {left : Fin m → Nat} {right : Fin n → Nat}
    {s t : Config (Fin m) State Message} {u v : Config (Fin n) State Message}
    {a : List (Act (Fin m) Message Private)} {b : List (Act (Fin n) Message Private)}
    (initialL : (network P ringTarget left).initial s)
    (initialR : (network P ringTarget right).initial u)
    (runL : Execution (network P ringTarget left) s a t)
    (runR : Execution (network P ringTarget right) u b v)
    (allowedL : ∀ action ∈ a, boundaryQuiet insideLine action)
    (allowedR : ∀ action ∈ b, boundaryQuiet insideLine action) :
    ∃ before after, (network P ringTarget (joinedIDs left right)).initial before ∧
      Execution (network P ringTarget (joinedIDs left right)) before
        (a.map (mapAction (Fin.castAdd n)) ++ b.map (mapAction (Fin.natAdd m))) after ∧
      sends (a.map (mapAction (Fin.castAdd n)) ++ b.map (mapAction (Fin.natAdd m))) =
        sends a + sends b := by
  apply replay_disjoint_lines (f := Fin.castAdd n) (g := Fin.natAdd m)
    _ _ blocks_disjoint fits_left fits_right _ _ initialL initialR runL runR allowedL allowedR
  · intro i j eq
    have values : i.val = j.val := congrArg (fun x : Fin (m+n) => x.val) eq
    exact Fin.ext values
  · intro i j eq
    have shifted : m+i.val = m+j.val := congrArg (fun x : Fin (m+n) => x.val) eq
    exact Fin.ext (by omega)
  · intro i
    simp [joinedIDs]
  · intro i
    simp [joinedIDs]
```

#### LineCost

The witness starts in an initialized configuration, delays outer-cut deliveries, and sends at least the specified number of messages.

[Lean source](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L453)

```lean
/-- An open-line prefix has real initialized FIFO steps and no deliveries
across its outer cut. Its cost counts every send, including at the cut. -/
def LineCost {k : Nat} [NeZero k] (P : Protocol State Message Private)
    (uid : Fin k → Nat) (cost : Nat) : Prop :=
  ∃ s t actions, (network P ringTarget uid).initial s ∧
    Execution (network P ringTarget uid) s actions t ∧
    (∀ action ∈ actions, boundaryQuiet insideLine action) ∧ cost ≤ sends actions
```

#### join_line_costs

The joined witness still delays outer-cut deliveries. Its send count is at least the sum of the two guaranteed costs.

[Lean source](../DistributedAlgorithms/IOA/BurnsLineReplay.lean#L461)

```lean
/-- Combining lines preserves open prefixes and adds their guaranteed costs. -/
theorem join_line_costs {left : Fin m → Nat} {right : Fin n → Nat} {x y : Nat}
    (first : LineCost P left x) (second : LineCost P right y) :
    LineCost P (joinedIDs left right) (x+y) := by
  obtain ⟨_,_,a,initialL,runL,allowedL,costL⟩ := first
  obtain ⟨_,_,b,initialR,runR,allowedR,costR⟩ := second
  obtain ⟨s,t,initial,run,count⟩ := close_two_lines initialL initialR runL runR allowedL allowedR
  exact ⟨s,t,_,initial,run,joined_boundary_quiet allowedL allowedR,
    count ▸ Nat.add_le_add costL costR⟩
```

<a id="burns-three-line-growth"></a>

## §15.1.4 · The three-line growth lemma · Why does at least one join force additional sends?

Each two-line ring has one winning window. Replaying the same windows in two different three-line orders makes three winners impossible.

#### clip_joined_half

Fewer sends than half the original width leave an empty and unused cut in each adjacent line. The intervening region can run independently.

[Lean source](../DistributedAlgorithms/IOA/BurnsSeamReplay.lean#L383)

```lean
/-- Two old lines of length `2*h` meet at the link between positions
`2*h-1` and `2*h`. Only that seam may have standing messages on interior
links. With fewer than `h` additional sends, extract a replayable region
containing the seam and confined to the two halves next to it. -/
theorem clip_joined_half {h : Nat} [NeZero (2*h*2)] {uid : Fin (2*h*2) → Nat}
    {s t : Config (Fin (2*h*2)) State Message}
    {trace : List (Act (Fin (2*h*2)) Message Private)}
    (run : Execution (network P ringTarget uid) s trace t)
    (openLine : ∀ a ∈ trace, boundaryQuiet insideLine a)
    (drained : ∀ e, insideLine e → cutIndex e ≠ 2*h-1 → queue s e = [])
    (few : sends trace < h) :
    ∃ left right, h-1 ≤ left ∧ left < 2*h-1 ∧ 2*h ≤ right ∧ right < 3*h ∧
      (∀ a ∈ trace, staysWithin (betweenCuts left right) ringTarget a) ∧
      (∀ base, Execution (network P ringTarget uid) (selectRegion (betweenCuts left right) s base)
        (trace.filter (fun a => betweenCuts left right (actionNode a)))
        (selectRegion (betweenCuts left right) t base)) := by
  obtain ⟨left,inLeft,quietLeft⟩ := some_cut_without_sends cutIndex trace (Finset.Ico (h-1) (2*h-1))
    (by rw [Nat.card_Ico]; omega)
  obtain ⟨right,inRight,quietRight⟩ := some_cut_without_sends cutIndex trace (Finset.Ico (2*h) (3*h))
    (by rw [Nat.card_Ico]; omega)
  obtain ⟨leftLo,leftHi⟩ := Finset.mem_Ico.mp inLeft
  obtain ⟨rightLo,rightHi⟩ := Finset.mem_Ico.mp inRight
  have localFragment : ∀ a ∈ trace, staysWithin (betweenCuts left right) ringTarget a := by
    intro a event
    cases a <;> try trivial
    case receive e msg =>
      by_contra crosses
      have inside : insideLine e := openLine (.receive e msg) event
      have labels := interior_crossing inside crosses
      have different : cutIndex e ≠ 2*h-1 := by omega
      have noSends : ∀ a ∈ trace, avoidsSend e a := by
        rcases labels with l | r
        · exact quietLeft e l
        · exact quietRight e r
      exact (empty_channel_no_delivery run (drained e inside different) noSends).1
        (.receive e msg) event rfl
  exact ⟨left,right,leftLo,leftHi,rightLo,rightHi,localFragment,replay_region run localFragment⟩
```

#### bounded_join_isolates_seam

After the fixed baseline, choose a suffix with maximal send count and drain all interior links. The prefix remains below the assumed limit.

[Lean source](../DistributedAlgorithms/IOA/BurnsSeamReplay.lean#L587)

```lean
/-- When the joined line cannot add half a line's width in new sends, it
has a continuation from the chosen baseline whose seam region can be
replayed separately. All interior queues are then empty, and the joined
open line admits no further sends while its outer cut stays closed. -/
theorem bounded_join_isolates_seam {h baselineCost : Nat} [NeZero (2*h*2)]
    {uid : Fin (2*h*2) → Nat} {s base : Config (Fin (2*h*2)) State Message}
    {prefixTrace : List (Act (Fin (2*h*2)) Message Private)}
    (initial : (network P ringTarget uid).initial s)
    (prefixRun : Execution (network P ringTarget uid) s prefixTrace base)
    (prefixLocal : ∀ a ∈ prefixTrace, boundaryQuiet insideLine a)
    (enough : baselineCost ≤ sends prefixTrace)
    (drained : ∀ e, insideLine e → cutIndex e ≠ 2*h-1 → queue base e = [])
    (bounded : ¬ LineCost P uid (baselineCost+h)) :
    ∃ (t : Config (Fin (2*h*2)) State Message) (trace : List (Act (Fin (2*h*2)) Message Private))
        (left right : Nat),
      Execution (network P ringTarget uid) base trace t ∧
      (∀ a ∈ trace, boundaryQuiet insideLine a) ∧ sends trace < h ∧
      h-1 ≤ left ∧ left < 2*h-1 ∧ 2*h ≤ right ∧ right < 3*h ∧
      (∀ a ∈ trace, staysWithin (betweenCuts left right) ringTarget a) ∧
      (∀ b, Execution (network P ringTarget uid) (selectRegion (betweenCuts left right) base b)
        (trace.filter (fun a => betweenCuts left right (actionNode a)))
        (selectRegion (betweenCuts left right) t b)) ∧
      (∀ e, insideLine e → queue t e = []) ∧
      ∀ {u b}, Execution (network P ringTarget uid) t b u →
        (∀ event ∈ b, boundaryQuiet insideLine event) → sends b = 0 := by
  obtain ⟨t,trace,run,allowed,total,empty,noMore⟩ :=
    saturate_after_prefix initial prefixRun prefixLocal bounded
  have few : sends trace < h := by omega
  obtain ⟨left,right,leftLo,leftHi,rightLo,rightHi,locality,replay⟩ :=
    clip_joined_half run allowed drained few
  exact ⟨t,trace,left,right,run,allowed,few,leftLo,leftHi,rightLo,rightHi,locality,replay,empty,
    fun extension legal => noMore extension legal⟩
```

#### replay_region_under_embedding

The replay preserves selected states and queues and the destination of each retained delivery. It leaves the background unchanged.

[Lean source](../DistributedAlgorithms/IOA/BurnsRegionTransport.lean#L98)

```lean
/-- Project a source execution to an isolated region and replay it in a
different network with the same start states and outgoing queues there.
Other states and queues are preserved, even at mapped but unselected nodes. -/
theorem replay_region_under_embedding (inj : Function.Injective f)
    {region : Small → Bool} {s t : Config Small State Message} {base : Config Large State Message}
    {a : List (Act Small Message Private)}
    (run : Execution (network P target uid) s a t)
    (locality : ∀ action ∈ a, staysWithin region target action)
    (receivers : ∀ e msg, .receive e msg ∈ a → region e.1 = true →
      target' (mapEdge f e) = f (target e))
    (noStop : ∀ i, .stop i ∉ a)
    (starts : ∀ c, region (componentNode c) = true →
      base (mapComponent f c) = imageState f c (s c)) :
    Execution (network P target' uid') base
      ((a.filter (fun act => region (actionNode act))).map (mapAction f))
      (overlayRegion f region t base) := by
  have projected := replay_region run locality (view f base)
  have agrees : ∀ act ∈ a.filter (fun act => region (actionNode act)),
      boundaryQuiet (fun e => target' (mapEdge f e) = f (target e)) act := by
    intro act inTrace
    obtain ⟨member,owns⟩ := List.mem_filter.mp inTrace
    cases act with
    | receive e msg => exact receivers e msg member owns
    | stop i => exact noStop i member
    | invoke _ x => exact x.elim
    | internal | respond | send => trivial
  have replay := replay_execution (P := P) (ids' := uid') inj (fun _ eq => eq) projected agrees base
  have start : overlayRegion f region s base = base := by
    apply overlay_of_image inj
    intro c
    cases picked : region (componentNode c) with
    | true =>
      have fit := starts c picked
      simpa only [selectRegion,picked,↓reduceIte] using fit
    | false =>
      have fit : base (mapComponent f c) = imageState f c (view f base c) := by
        cases c <;> rfl
      simpa only [selectRegion,picked,Bool.false_eq_true,↓reduceIte] using fit
  change Execution (network P target' uid') (overlayRegion f region s base) _
    (overlayRegion f region t base) at replay
  rwa [start] at replay
```

#### cyclic_baseline

The initialized ring reproduces all original states, send events, and announcements, with deliveries across the original cuts postponed.

[Lean source](../DistributedAlgorithms/IOA/BurnsCyclicBaseline.lean#L228)

```lean
/-- Arrange any finite number of independent open-line histories around a
ring. This constructs one initialized execution preserving exactly all
original events and every block's terminal process and FIFO states. -/
theorem cyclic_baseline (lines : Fin k → LineHistory P w) :
    ∃ trace : List (Act (Fin (w*k)) Message Private),
      (network P ringTarget (cyclicIDs lines)).initial (blockConfig (fun j => (lines j).initialState)) ∧
      Execution (network P ringTarget (cyclicIDs lines))
        (blockConfig (fun j => (lines j).initialState)) trace (blockConfig (fun j => (lines j).endState)) ∧
      sends trace = ∑ j : Fin k, sends (lines j).actions ∧
      (∀ a, a ∈ trace ↔ ∃ j, ∃ b ∈ (lines j).actions, mapAction (place j) b = a) := by
  obtain ⟨a,run,count,events⟩ := replay_blocks lines Finset.univ
  refine ⟨a,blocks_initialized lines,?_,count,?_⟩
  · have finish : activeBlocks lines Finset.univ = fun j => (lines j).endState := by
      funext j
      simp [activeBlocks]
    rwa [finish] at run
  · simpa only [Finset.mem_univ,true_and] using events
```

#### assemble_silent_destination

Every occupied baseline queue has an owner in a replayed region. The local send-blocking guarantee survives at updated and unchanged vertices.

[Lean source](../DistributedAlgorithms/IOA/BurnsSeamAssembly.lean#L163)

```lean
/-- After replay, every queue is empty if all updated queues are empty
and every initially occupied queue was updated. Local send-blocking
likewise holds if it holds for both updated and unchanged nodes. -/
theorem assemble_silent_destination {Index : Type} [Fintype Index] [DecidableEq Index]
    {base : Config Large State Message} (pieces : Index → SeamPiece P target' uid' base)
    (disjoint : ∀ i j, i ≠ j → ∀ v, (pieces i).owned v = true → (pieces j).owned v = false)
    (covered : ∀ e, queue base e ≠ [] → ∃ j, (pieces j).owned e.1 = true)
    (drained : ∀ j e, (pieces j).owned e.1 = true → queue (pieces j).finish e = [])
    (initialBlocked : ∀ i, ¬ CanSendLocally P (node base i))
    (blocked : ∀ j i, (pieces j).owned i = true → ¬ CanSendLocally P (node (pieces j).finish i)) :
    ∃ t trace, Execution (network P target' uid') base trace t ∧ NoStopsIn trace ∧
      (∀ a, a ∈ trace ↔ ∃ j, a ∈ (pieces j).trace) ∧
      (∀ j c, (pieces j).owned (componentNode c) = true → t c = (pieces j).finish c) ∧
      (∀ c, (∀ j, (pieces j).owned (componentNode c) = false) → t c = base c) ∧
      (∀ e, queue t e = []) ∧ (∀ i, ¬ CanSendLocally P (node t i)) := by
  classical
  obtain ⟨t,trace,run,stops,events,updated,untouched⟩ := assemble_seam_pieces pieces disjoint
  have notOwned (v : Large) (outside : ¬ ∃ j, (pieces j).owned v = true) :
      ∀ j, (pieces j).owned v = false := by
    intro j
    cases h : (pieces j).owned v
    · rfl
    · exact (outside ⟨j,h⟩).elim
  refine ⟨t,trace,run,stops,events,updated,untouched,?_,?_⟩
  · intro e
    by_cases active : ∃ j, (pieces j).owned e.1 = true
    · obtain ⟨j,picked⟩ := active
      have eq : queue t e = queue (pieces j).finish e := updated j (.inr e) picked
      exact eq.trans (drained j e picked)
    · have eq : queue t e = queue base e := untouched (.inr e) (notOwned e.1 active)
      rw [eq]
      by_contra old
      exact active (covered e old)
  · intro i
    by_cases active : ∃ j, (pieces j).owned i = true
    · obtain ⟨j,picked⟩ := active
      have eq : node t i = node (pieces j).finish i := updated j (.inl i) picked
      rw [eq]
      exact blocked j i picked
    · have eq : node t i = node base i := untouched (.inl i) (notOwned i active)
      rw [eq]
      exact initialBlocked i
```

#### close_bounded_seams

The joined prefix is initialized and stop-free. The final queues are empty and the nodes can make no autonomous send.

[Lean source](../DistributedAlgorithms/IOA/BurnsJoinedRings.lean#L138)

```lean
/-- Replaying one supplied bounded seam per adjacent pair on a common
cyclic baseline produces an actual initialized ring prefix. All queues
end empty and every endpoint's local state excludes further sends. -/
theorem close_bounded_seams (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h))
    (drained : ∀ j e, insideLine e → queue (lines j).endState e = [])
    (blocked : ∀ j i, ¬ CanSendLocally P (node (lines j).endState i))
    (witnesses : ∀ j, BoundedSeam P (consecutiveLines lines j)) :
    Nonempty (RecombinedRing enoughBlocks lines witnesses) := by
  obtain ⟨prefixTrace,initial,baseRun,_,events⟩ := cyclic_baseline lines
  let pieces := fun j => pieceFor enoughBlocks lines j (witnesses j)
  have covered (e : Edge (Fin (2*h*k)))
      (occupied : queue (blockConfig (fun j => (lines j).endState)) e ≠ []) :
      ∃ j, (pieces j).owned e.1 = true := by
    obtain ⟨j,p,middle,matchesNode⟩ := nonempty_baseline_queue_owned_by_seam
      (Nat.pos_of_ne_zero (NeZero.ne (2*h))) lines drained occupied
    exact ⟨j,(piece_owns_iff enoughBlocks lines (witnesses j)).mpr
      ⟨p,matchesNode,middle_seam_in_clip (witnesses j).leftHi (witnesses j).rightLo middle⟩⟩
  obtain ⟨t,tail,extension,tailStops,tailEvents,updated,untouched,empty,done⟩ :=
    assemble_silent_destination pieces (piece_window_disjoint enoughBlocks lines witnesses) covered
      (fun j => piece_queues_empty enoughBlocks lines j (witnesses j))
      (baseline_nodes_blocked lines blocked)
      (fun j => piece_nodes_blocked enoughBlocks lines j (witnesses j))
  have prefixStops : NoStopsIn prefixTrace := fun i hit =>
    baseline_keeps_outer_cut lines (fun a member => (events a).mp member) (.stop i) hit
  have combinedStops : NoStopsIn (prefixTrace ++ tail) := by
    intro i occurs
    exact (List.mem_append.mp occurs).elim (prefixStops i) (tailStops i)
  exact ⟨⟨t,prefixTrace,tail,initial,append_run baseRun extension,combinedStops,empty,done,
    baseline_announcements lines events,tailEvents,updated,untouched⟩⟩
```

#### unique_candidate_after_recombination

A candidate either announced already or can announce after its own local actions. Two candidates would give two distinct announcements in a single fair extension.

[Lean source](../DistributedAlgorithms/IOA/BurnsSilentOutput.lean#L454)

```lean
/-- At a recombined state with empty queues and locally blocked endpoints,
the set of candidates determined by the past and by autonomous future
announcements has exactly one process in a correct ring. Fairness is
used through a genuine stop-free extension of the given prefix. -/
theorem unique_candidate_after_recombination {s base : Config (Fin n) State Message}
    {prefixTrace : List (Act (Fin n) Message Private)}
    (partition : TaskPartition (network P ringTarget uid))
    (live : ∀ r, r.IsFairExecution partition → StopFree r →
      ∃ i k u, r.events.get? k = some (.respond i (),u))
    (safe : ∀ r, r.IsFairExecution partition → StopFree r →
      ∀ i j k l u v, r.events.get? k = some (.respond i (),u) →
        r.events.get? l = some (.respond j (),v) → i = j)
    (initial : (network P ringTarget uid).initial s)
    (run : Execution (network P ringTarget uid) s prefixTrace base) (stops : NoStopsIn prefixTrace)
    (empty : ∀ e, queue base e = []) (blocked : ∀ i, ¬ CanSendLocally P (node base i)) :
    ∃! i, Candidate P base prefixTrace i := by
  obtain ⟨i,present⟩ := has_candidate partition live initial run stops empty blocked
  exact ⟨i,present,fun _ other => candidates_same_process partition safe initial run stops other present⟩
```

#### unique_elected_window

The winning candidate of a closed ring belongs to a unique window. Its candidacy depends on the ordered pair’s original histories and seam execution.

[Lean source](../DistributedAlgorithms/IOA/BurnsJoinedRings.lean#L280)

```lean
/-- Fair election chooses exactly one seam window of a recombined ring.
The winning window is described entirely by its ordered pair witness. -/
theorem unique_elected_window (enoughBlocks : 2 ≤ k)
    (lines : Fin k → LineHistory P (2*h))
    (witnesses : ∀ j, BoundedSeam P (consecutiveLines lines j))
    (closed : RecombinedRing enoughBlocks lines witnesses)
    (partition : TaskPartition (network P ringTarget (cyclicIDs lines)))
    (live : ∀ r, r.IsFairExecution partition → StopFree r →
      ∃ i m u, r.events.get? m = some (.respond i (),u))
    (safe : ∀ r, r.IsFairExecution partition → StopFree r →
      ∀ i j m n u v, r.events.get? m = some (.respond i (),u) →
        r.events.get? n = some (.respond j (),v) → i = j) :
    ∃! j, ∃ p : Fin (2*h*2), h ≤ p.val ∧ p.val < 3*h ∧
      windowCandidate (consecutiveLines lines j) (witnesses j) p := by
  obtain ⟨i,current,unique⟩ := unique_candidate_after_recombination partition live safe
    closed.initial closed.run closed.noStops closed.empty closed.blocked
  let positive := Nat.pos_of_ne_zero (NeZero.ne (2*h))
  obtain ⟨j,p,lower,upper,placed⟩ := cyclic_windows_cover (offset := h) positive (by omega) i
  have boundP : p.val < 3*h := by omega
  have observed := (candidate_from_ordered_pair enoughBlocks lines witnesses closed j p lower boundP).mp
    (placed.symm ▸ current)
  refine ⟨j,⟨p,lower,boundP,observed⟩,?_⟩
  rintro other ⟨q,qLo,qHi,otherObserved⟩
  have otherCandidate := (candidate_from_ordered_pair enoughBlocks lines witnesses
    closed other q qLo qHi).mpr otherObserved
  have mapped := (unique _ otherCandidate).trans placed.symm
  have expansion := Nat.mul_le_mul_left (2*h) enoughBlocks
  exact cyclic_seam_windows_disjoint positive (by omega) qLo (by omega) lower (by omega) mapped
```

#### bounded_seams_impossible

Three two-line elections require three winning orientations in total. The two orientations of the three-line ring admit only one each.

[Lean source](../DistributedAlgorithms/IOA/BurnsThreeLineJoin.lean#L107)

```lean
/-- Six ordered joins cannot all have a bounded seam. Each two-line ring
needs a winning orientation. The two three-line orientations permit at
most one winner each, contrary to the three two-line choices. -/
theorem bounded_seams_impossible
    (elects : SolvesRingElection P)
    (separate : Function.Injective (fun x : Fin 3 × Fin (2*h) => (lines x.1).uid x.2))
    (drained : ∀ j e, insideLine e → queue (lines j).endState e = [])
    (blocked : ∀ j i, ¬ CanSendLocally P (node (lines j).endState i)) : False := by
  let win := DirectedWindow lines seams
  have winners {k : Nat} [NeZero k] [NeZero (2*h*k)] (large : 2 ≤ k)
      (order : Fin k → Fin 3) (inj : Function.Injective order) :
      ∃! j, win (order j) (order (advance j 1)) :=
    cyclic_order_winner lines seams elects large separate drained blocked order inj
  have two (i j : Fin 3) (different : i ≠ j) : win i j ∨ win j i := by
    let order : Fin 2 → Fin 3 := Fin.cases i (fun _ => j)
    have shapes (x : Fin 2) : x = 0 ∨ x = 1 := by
      by_cases same : x.val = 0
      · exact Or.inl (Fin.ext same)
      · have := x.isLt
        exact Or.inr (Fin.ext (by omega))
    have inj : Function.Injective order := by
      intro a b eq
      rcases shapes a with rfl | rfl <;> rcases shapes b with rfl | rfl
      · rfl
      · exact (different eq).elim
      · exact (different eq.symm).elim
      · rfl
    obtain ⟨slot,chosen,_⟩ := winners (by decide) order inj
    rcases shapes slot with rfl | rfl
    · exact Or.inl chosen
    · exact Or.inr chosen
  have limit (order : Fin 3 → Fin 3) (inj : Function.Injective order)
      {a b : Fin 3} (different : a ≠ b) :
      ¬(win (order a) (order (advance a 1)) ∧ win (order b) (order (advance b 1))) := by
    rintro ⟨first,second⟩
    obtain ⟨slot,_,sole⟩ := winners (by decide) order inj
    exact different ((sole a first).trans (sole b second).symm)
  let backward : Fin 3 → Fin 3 := Fin.rev
  have backwardInj : Function.Injective backward := fun _ _ eq => by
    have back := congrArg Fin.rev eq
    simpa [backward] using back
  exact no_three_pair_choices _ _ _ _ _ _
    (two 0 1 (by decide)) (two 1 2 (by decide)) (two 2 0 (by decide))
    (limit id Function.injective_id (a := 0) (b := 1) (by decide))
    (limit id Function.injective_id (a := 1) (b := 2) (by decide))
    (limit id Function.injective_id (a := 2) (b := 0) (by decide))
    (limit backward backwardInj (a := 1) (b := 0) (by decide))
    (limit backward backwardInj (a := 0) (b := 2) (by decide))
    (limit backward backwardInj (a := 2) (b := 1) (by decide))
```

#### three_line_join

From three ID-disjoint lines of width 2h with send cost at least c each, one ordered join has cost at least 2c+h.

[Lean source](../DistributedAlgorithms/IOA/BurnsThreeLineJoin.lean#L193)

```lean
/-- The operational three-line lemma for Burns's message lower bound.
Among three pairwise ID-disjoint even lines each permitting `cost` sends,
one ordered join permits at least twice that cost plus half the width. -/
theorem three_line_join (elects : SolvesRingElection P)
    (ids : Fin 3 → Fin (2*h) → Nat)
    (distinct : Function.Injective (fun x : Fin 3 × Fin (2*h) => ids x.1 x.2))
    (cost : Nat) (runs : ∀ j, LineCost P (ids j) cost) :
    ∃ a b : Fin 3, a ≠ b ∧ LineCost P (pairedIDs (ids a) (ids b)) (2*cost+h) := by
  classical
  by_contra! bounded
  have noJoin (a b : Fin 3) (ne : a ≠ b) :
      ¬ LineCost P (pairedIDs (ids a) (ids b)) (2*cost+h) := fun hit => bounded a b ne hit
  have noLine (j : Fin 3) : ¬ LineCost P (ids j) (2*cost+h) := by
    intro large
    let next := advance j 1
    have different : j ≠ next :=
      fun same => before_lap_ne j (k := 1) (by decide) (by decide) same.symm
    obtain ⟨s,t,a,initial,run,quiet,paid⟩ := add_line_costs large (runs next)
    exact noJoin j next different ⟨s,t,a,initial,run,quiet,by omega⟩
  have witnesses (j : Fin 3) : ∃ line : LineHistory P (2*h),
      line.uid = ids j ∧ cost ≤ sends line.actions ∧
      (∀ e, insideLine e → queue line.endState e = []) ∧
      ∀ i, ¬ CanSendLocally P (node line.endState i) := by
    obtain ⟨s,t,a,initial,run,quiet,paid,drained,saturated⟩ :=
      saturated_open_line (runs j) (noLine j)
    exact ⟨⟨ids j,s,t,a,initial,run,quiet⟩,rfl,paid,drained,
      fun i => local_blocked_by_open_saturation (i := i) saturated⟩
  choose lines identities enough drained blocked using witnesses
  have separated : Function.Injective (fun x : Fin 3 × Fin (2*h) => (lines x.1).uid x.2) := by
    intro a b equal
    apply distinct
    simpa only [identities] using equal
  have canChoose (a b : Fin 3) (different : a ≠ b) : Nonempty (BoundedSeam P (orderedPair lines a b)) := by
    apply bounded_seam_for_pair (baseline := 2*cost)
    · rw [Fin.sum_univ_two,Nat.two_mul]
      exact Nat.add_le_add (enough a) (enough b)
    · intro j
      exact Fin.cases (drained a) (fun _ => drained b) j
    · change ¬ LineCost P (cyclicIDs (Fin.cases (lines a) (fun _ => lines b))) (2*cost+h)
      rw [two_history_ids,identities,identities]
      exact noJoin a b different
  exact bounded_seams_impossible lines (fun a b ne => Classical.choice (canChoose a b ne))
    elects separated drained blocked
```

<a id="burns-fair-lower-bound"></a>

## §15.1.4 · Worst-case messages under fairness · How does the three-line argument produce a worst-case fair execution?

Grow ID-disjoint dyadic lines, pad to the desired size, and preserve the same finite send cutoff in a fair execution.

#### one_or_other_initiates

Two silent singleton winners would become distinct winners after replay and fair extension on the same ring.

[Lean source](../DistributedAlgorithms/IOA/BurnsInitiator.lean#L107)

```lean
/-- If each singleton has a failure-free announcing run, and election
safety holds on every prefix of a two-node ring with distinct identifiers,
at most one identifier can fail to initiate a send. -/
theorem one_or_other_initiates
    (singletonLive : ∀ id, ∃ r : Path (Config (Fin 1) State Message) (Act (Fin 1) Message Private),
      r.IsExecution (network P ringTarget (singletonID id)) ∧ StopFree r ∧
        ∃ k t, r.events.get? k = some (.respond 0 (),t))
    (pairSafe : ∀ {uid : Fin 2 → Nat}, Function.Injective uid →
      ∀ {s t a}, (network P ringTarget uid).initial s →
      Execution (network P ringTarget uid) s a t →
      (∀ i, .stop i ∉ a) →
      ∀ i j, (.respond i () : Act (Fin 2) Message Private) ∈ a →
        (.respond j () : Act (Fin 2) Message Private) ∈ a → i = j)
    {x y : Nat} (distinct : x ≠ y) :
    LineCost P (singletonID x) 1 ∨ LineCost P (singletonID y) 1 := by
  classical
  by_contra! neither
  obtain ⟨r,runR,stopR,outR⟩ := singletonLive x
  obtain ⟨u,runU,stopU,outU⟩ := singletonLive y
  obtain ⟨_,_,a,startA,execA,quietA,announceA⟩ := silent_announcement runR stopR neither.1 outR
  obtain ⟨_,_,b,startB,execB,quietB,announceB⟩ := silent_announcement runU stopU neither.2 outU
  obtain ⟨_,_,start,exec,_⟩ := close_two_lines startA startB execA execB quietA quietB
  have l : (.respond (0 : Fin 2) () : Act (Fin 2) Message Private) ∈
      a.map (mapAction (Fin.castAdd 1)) ++ b.map (mapAction (Fin.natAdd 1)) :=
    List.mem_append.2 (.inl (List.mem_map.mpr ⟨.respond 0 (),announceA,rfl⟩))
  have r : (.respond (1 : Fin 2) () : Act (Fin 2) Message Private) ∈
      a.map (mapAction (Fin.castAdd 1)) ++ b.map (mapAction (Fin.natAdd 1)) :=
    List.mem_append.2 (.inr (List.mem_map.mpr ⟨.respond 0 (),announceB,rfl⟩))
  have uniqueIDs : Function.Injective (joinedIDs (singletonID x) (singletonID y)) := by
    intro i j eq
    have indices (i : Fin 2) : i = 0 ∨ i = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ i.isLt) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases indices i with rfl | rfl <;> rcases indices j with rfl | rfl
    · rfl
    · exact (distinct eq).elim
    · exact (distinct eq.symm).elim
    · rfl
  have preserve {Size : Nat} (f : Fin Size → Fin 2) {acts : List (Act (Fin Size) Message Private)}
      (quiet : ∀ a ∈ acts, boundaryQuiet insideLine a) (i : Fin 2) :
      .stop i ∉ acts.map (mapAction f) := by
    intro member
    obtain ⟨a,inList,eq⟩ := List.mem_map.mp member
    have allowed := quiet a inList
    cases a <;> cases eq
    exact allowed
  have noStops (i : Fin 2) : .stop i ∉
      a.map (mapAction (Fin.castAdd 1)) ++ b.map (mapAction (Fin.natAdd 1)) := by
    intro member
    rcases List.mem_append.1 member with left | right
    · exact preserve _ quietA i left
    · exact preserve _ quietB i right
  exact (by decide : (0 : Fin 2) ≠ 1) (pairSafe uniqueIDs start exec noStops 0 1 l r)
```

#### one_of_two_ids_initiates

The one-node and two-node schedules come from the same election specification which applies to every ring size.

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L12)

```lean
/-- The singleton liveness and two-node safety consequences already
force one of every two identifiers to initiate a send. -/
theorem one_of_two_ids_initiates (elects : SolvesRingElection P) {a b : Nat} (different : a ≠ b) :
    LineCost P (singletonID a) 1 ∨ LineCost P (singletonID b) 1 := by
  apply one_or_other_initiates _ _ different
  · intro id
    have distinct : Function.Injective (singletonID id) := fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨tasks,live,_⟩ := elects _ distinct
    obtain ⟨r,fair,stopFree⟩ := exists_stop_free_fair (singletonID id) tasks
    obtain ⟨i,k,t,announced⟩ := live r fair stopFree
    rw [Fin.eq_zero i] at announced
    exact ⟨r,fair.1,stopFree,k,t,announced⟩
  · intro uid unique s t a initial legal stopFree i j outI outJ
    obtain ⟨tasks,_,safe⟩ := elects _ unique
    obtain ⟨r,fair,stillFree,retained⟩ := extend_stop_free_fair uid tasks initial legal stopFree
    obtain ⟨k,u,first⟩ := retained _ outI
    obtain ⟨l,v,second⟩ := retained _ outJ
    exact safe r fair stillFree i j k l u v first second
```

#### infinite_initiating_ids

At most one natural-number ID can lack a first-send prefix. An injective sequence of working IDs seeds the line families.

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L31)

```lean
theorem infinite_initiating_ids (elects : SolvesRingElection P) :
    ∃ ids : Nat → Nat, Function.Injective ids ∧ ∀ j, LineCost P (singletonID (ids j)) 1 := by
  classical
  by_cases bad : ∃ id, ¬ LineCost P (singletonID id) 1
  · obtain ⟨id,failed⟩ := bad
    refine ⟨fun j => id+1+j,fun i j eq => by change id+1+i = id+1+j at eq; omega,?_⟩
    intro j
    exact (one_of_two_ids_initiates elects (a := id) (b := id+1+j) (by omega)).resolve_left failed
  · exact ⟨id,Function.injective_id,fun j => by by_contra h; exact bad ⟨j,h⟩⟩
```

#### double_family

Partition the infinite family into disjoint triples and take a successful ordered join from each triple.

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L78)

```lean
/-- Double the width by choosing one ordered join from each disjoint
triple. Injectivity of the original IDs survives all choices. -/
theorem double_family {h cost : Nat} [NeZero (2*h)] [NeZero (2*h*2)] [NeZero (2*h*3)]
    (elects : SolvesRingElection P) (old : CostFamily P (2*h) cost) :
    Nonempty (CostFamily P (2*h*2) (2*cost+h)) := by
  classical
  let triple (j : Nat) (q : Fin 3) := old.ids (3*j+q.val)
  have joins (j : Nat) : ∃ a b : Fin 3, a ≠ b ∧
      LineCost P (pairedIDs (triple j a) (triple j b)) (2*cost+h) := by
    apply three_line_join elects (triple j)
    · rintro ⟨a,i⟩ ⟨b,l⟩ eq
      have same : (3*j+a.val,i) = (3*j+b.val,l) := old.distinct eq
      have indexes : 3*j+a.val = 3*j+b.val := congrArg (fun x : Nat × Fin (2*h) => x.1) same
      have pos : i = l := congrArg (fun x : Nat × Fin (2*h) => x.2) same
      have valueEq : a.val = b.val := by omega
      exact Prod.ext (Fin.ext valueEq) pos
    · intro q
      exact old.realizes _
  choose first second separated enough using joins
  let choice (j : Nat) : Fin 2 → Fin 3 := Fin.cases (first j) (fun _ => second j)
  have choiceInj (j : Nat) : Function.Injective (choice j) := by
    have alternatives (p : Fin 2) : p = 0 ∨ p = 1 := by
      have bound := p.isLt
      by_cases zero : p.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by omega))
    intro a b eq
    rcases alternatives a with rfl | rfl <;> rcases alternatives b with rfl | rfl
    · rfl
    · exact (separated j eq).elim
    · exact (separated j eq.symm).elim
    · rfl
  let uid j := pairedIDs (triple j (first j)) (triple j (second j))
  have bySlot (j : Nat) (s : Fin 2) (i : Fin (2*h)) :
      uid j (place s i) = old.ids (3*j+(choice j s).val) i := by
    change pairedIDs (triple j (first j)) (triple j (second j)) (place s i) = _
    rw [paired_ids_at]
    refine Fin.cases ?_ ?_ s
    · rfl
    · intro t
      rfl
  refine ⟨⟨uid,?_,enough⟩⟩
  rintro ⟨j,p⟩ ⟨k,q⟩ eq
  obtain ⟨⟨s,i⟩,rfl⟩ := (blockCoordinates (2*h) 2).surjective p
  obtain ⟨⟨t,l⟩,rfl⟩ := (blockCoordinates (2*h) 2).surjective q
  change uid j (place s i) = uid k (place t l) at eq
  rw [bySlot,bySlot] at eq
  have same : (3*j+(choice j s).val,i) = (3*k+(choice k t).val,l) := old.distinct eq
  have indexes := congrArg (fun x : Nat × Fin (2*h) => x.1) same
  have pos := congrArg (fun x : Nat × Fin (2*h) => x.2) same
  dsimp at indexes pos
  have low := (choice j s).isLt
  have high := (choice k t).isLt
  have sameLine : j = k := by omega
  subst k
  have sameSlot : s = t := choiceInj j (Fin.ext (by omega))
  subst t
  subst l
  rfl
```

#### dyadic_family

By induction, an infinite family of disjoint lines witnesses the growing send threshold at every power-of-two width.

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L163)

```lean
/-- One infinite disjoint family exists at each dyadic width. The
witnessed costs refer to the real open-line execution semantics. -/
theorem dyadic_family (elects : SolvesRingElection P) (r : Nat) :
    Nonempty (CostFamily P (2*2^r) (dyadicCost r)) := by
  induction r with
  | zero => exact seed_family elects
  | succ r ih =>
    obtain ⟨old⟩ := ih
    let _ : NeZero (2*2^r*2) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (by decide))⟩
    let _ : NeZero (2*2^r*3) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (by decide))⟩
    have next := double_family elects old
    simpa only [dyadicCost,Nat.pow_succ,← Nat.mul_assoc] using next
```

#### dyadic_line_lower_bound

At width m = 2·2^r, the witnessed cost c satisfies 4c = m(r+2).

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L176)

```lean
theorem dyadic_line_lower_bound (elects : SolvesRingElection P) (r : Nat) :
    ∃ uid : Fin (2*2^r) → Nat, Function.Injective uid ∧
      LineCost P uid (dyadicCost r) ∧ 4*dyadicCost r = (2*2^r)*(r+2) := by
  obtain ⟨family⟩ := dyadic_family elects r
  exact ⟨family.ids 0,fun i j eq =>
    congrArg (fun x : Nat × Fin (2*2^r) => x.2) (family.distinct (a₁ := (0,i)) (a₂ := (0,j)) eq),
    family.realizes 0,cost_closed_form r⟩
```

#### pad_open_line

Give the added positions fresh distinct IDs. Preserve all sends from the smaller prefix, including sends to the delayed cut.

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L203)

```lean
/-- Embed a witnessed open line into a larger initialized distinct-ID
ring. All its actual sends remain in the prefix with their original
multiplicity. New vertices can be idle throughout this finite prefix. -/
theorem pad_open_line {m n cost : Nat} [NeZero m] [NeZero n] (fits : m ≤ n)
    {uid : Fin m → Nat} (unique : Function.Injective uid) (line : LineCost P uid cost) :
    ∃ (ids : Fin n → Nat) (s t : Config (Fin n) State Message)
        (a : List (Act (Fin n) Message Private)),
      Function.Injective ids ∧ (network P ringTarget ids).initial s ∧
      Execution (network P ringTarget ids) s a t ∧ NoStopsIn a ∧ cost ≤ sends a := by
  obtain ⟨s,t,a,initial,run,quiet,count⟩ := line
  let f : Fin m → Fin n := Fin.castLE fits
  let ids := extendedIDs (n := n) uid
  have inImage : ∀ i, ids (f i) = uid i := by
    intro i
    simp [ids,f,extendedIDs,i.isLt]
  have injection : Function.Injective f := Fin.castLE_injective _
  have asCyclic : f = cyclicEmbedding (0 : Fin n) := by
    funext i
    apply Fin.ext
    have small := i.isLt.trans_le fits
    have pos := Nat.pos_of_ne_zero (NeZero.ne n)
    change i.val = ((0 % n)+i.val) % n
    simp [Nat.mod_eq_of_lt small]
  have targets (e : Edge (Fin m)) (inside : insideLine e) :
      ringTarget (mapEdge f e) = f (ringTarget e) := by
    rw [asCyclic]
    exact cyclic_embedding_preserves_target _ _ inside
  obtain ⟨base,baseInit⟩ := (network P ringTarget ids).initialized
  refine ⟨ids,_,_,a.map (mapAction f),extended_ids_injective unique,
    overlay_initial injection inImage initial baseInit,
    replay_execution (ids' := ids) injection targets run quiet base,?_,?_⟩
  · intro i member
    obtain ⟨event,hit,eq⟩ := List.mem_map.mp member
    have allowed := quiet event hit
    cases event <;> cases eq
    exact allowed
  · simpa only [sends_map] using count
```

#### burns_send_lower_bound

For every n ≥ 2, some distinct-ID ring prefix without stops makes at least n(⌊log₂ n⌋+1)/8 sends.

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L241)

```lean
/-- Burns's worst-case asynchronous ring-election send lower bound,
with an explicit constant and a genuine finite execution witness at
every population size at least two. -/
theorem burns_send_lower_bound (elects : SolvesRingElection P) (n : Nat) [NeZero n]
    (atLeastTwo : 2 ≤ n) :
    ∃ (ids : Fin n → Nat) (s t : Config (Fin n) State Message)
        (a : List (Act (Fin n) Message Private)),
      Function.Injective ids ∧ (network P ringTarget ids).initial s ∧
      Execution (network P ringTarget ids) s a t ∧ NoStopsIn a ∧
      n*(Nat.log 2 n+1) ≤ 8*sends a := by
  let d := Nat.log 2 n
  let r := d-1
  let m := 2*2^r
  have positiveD : 0 < d := Nat.log_pos (by decide) atLeastTwo
  have dEq : r+1 = d := by dsimp [r]; omega
  have widthEq : m = 2^d := by
    change 2*2^r = 2^d
    rw [← dEq,Nat.pow_succ,Nat.mul_comm (2^r)]
  have fits : m ≤ n := widthEq ▸ Nat.pow_log_le_self 2 (NeZero.ne n)
  have double : n < 2*m := by
    have estimate := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    change n < 2^(d+1) at estimate
    rw [widthEq]
    rwa [Nat.pow_succ,Nat.mul_comm (2^d) 2] at estimate
  obtain ⟨old,uidDistinct,line,costIdentity⟩ := dyadic_line_lower_bound elects r
  obtain ⟨ids,s,t,a,unique,initial,run,stopFree,count⟩ := pad_open_line fits uidDistinct line
  refine ⟨ids,s,t,a,unique,initial,run,stopFree,?_⟩
  change n*(d+1) ≤ 8*sends a
  have costExact : 4*dyadicCost r = m*(d+1) := by
    change 4*dyadicCost r = (2*2^r)*(d+1)
    rw [costIdentity,← dEq]
  calc
    n*(d+1) ≤ (2*m)*(d+1) := Nat.mul_le_mul_right _ double.le
    _ = 2*(m*(d+1)) := Nat.mul_assoc _ _ _
    _ = 2*(4*dyadicCost r) := by rw [costExact]
    _ ≤ 8*sends a := by omega
```

#### fair_join_stop_free

The extension preserves preceding action occurrences and admits no external stop inputs.

[Lean source](../DistributedAlgorithms/IOA/BurnsInitiator.lean#L215)

```lean
/-- Extend a stop-free finite execution fairly without changing its event
indices, intermediate states, or action multiplicities. -/
theorem fair_join_stop_free {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (partition : TaskPartition (network P ringTarget uid))
    {s t : Config (Fin n) State Message} {actions : List (Act (Fin n) Message Private)}
    (initial : (network P ringTarget uid).initial s)
    (prefixRun : Execution (network P ringTarget uid) s actions t)
    (noStops : ∀ i, .stop i ∉ actions) :
    ∃ xs suffix r,
      xs.map Prod.fst = actions ∧
      Path.FairJoin partition (Path.ofList s xs) xs suffix r ∧ StopFree r := by
  obtain ⟨xs,labels,legal,_⟩ := prefixRun.exists_path
  obtain ⟨suffix,r,join,inputs⟩ := fair_execution_extension partition
    (r := Path.ofList s xs) ⟨initial,legal⟩ (xs := xs) rfl
  have quietSuffix := no_stops_without_inputs uid inputs
  refine ⟨xs,suffix,r,labels,join,?_⟩
  intro j i u stopped
  rw [join.path_eq] at stopped
  change (Word.prepend xs suffix.events).get? j = some (.stop i,u) at stopped
  by_cases bound : j < xs.length
  · rw [Word.prepend_get?_lt _ _ bound] at stopped
    exact noStops i (labels ▸ List.mem_map.mpr
      ⟨(.stop i,u),List.mem_iff_getElem?.2 ⟨j,stopped⟩,rfl⟩)
  · have split : j = xs.length + (j - xs.length) := by omega
    rw [split,Word.prepend_get?_add] at stopped
    exact quietSuffix _ i u stopped
```

#### burns_fair_send_lower_bound

Extend the same initialized prefix fairly without external stops. Its finite cutoff has unchanged send multiplicities.

[Lean source](../DistributedAlgorithms/IOA/BurnsLowerBound.lean#L286)

```lean
/-- For every size at least two, a fair stop-free ring with distinct IDs
has a finite event cutoff witnessing the lower bound on sends. The fair
extension retains indices and repeated messages of the actual prefix. -/
theorem burns_fair_send_lower_bound (elects : SolvesRingElection P) (n : Nat) [NeZero n]
    (atLeastTwo : 2 ≤ n) :
    ∃ (uids : Fin n → Nat), Function.Injective uids ∧
      ∃ (tasks : TaskPartition (network P ringTarget uids))
        (r : Path (Config (Fin n) State Message) (Act (Fin n) Message Private)) (cut : Nat),
        r.IsFairExecution tasks ∧ StopFree r ∧
        n*(Nat.log 2 n+1) ≤ 8*PointToPoint.sendCount r cut := by
  obtain ⟨uids,s,t,a,unique,initial,run,quiet,paid⟩ := burns_send_lower_bound elects n atLeastTwo
  obtain ⟨tasks,_,_⟩ := elects uids unique
  obtain ⟨xs,suffix,r,labels,join,stopFree⟩ := fair_join_stop_free uids tasks initial run quiet
  have preserved : PointToPoint.sendCount r xs.length = sends a := by
    rw [join.path_eq,← labels]
    simp only [PointToPoint.sendCount,Path.join,count_prepended,sends,List.countP_map]
    congr 1
    funext e
    obtain ⟨action,state⟩ := e
    cases action <;> rfl
  refine ⟨uids,unique,tasks,r,xs.length,join.execution,stopFree,?_⟩
  rwa [preserved]
```

<a id="async-floodmax"></a>

## §15.2 · General-network leader election · How does asynchronous FloodMax reproduce its logical rounds?

Trace the link occurrence ranks into the reference and use weak fairness to show that every process announces its role.

#### roundValue_origin

Each local value comes from a process within the current communication horizon.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxReference.lean#L39)

```lean
theorem roundValue_origin (adjacent : Node → Node → Bool) (uid : Node → Nat) (k : Nat) (v : Node) :
    ∃ u, Exposure adjacent k u v ∧ roundValue adjacent uid k v = uid u := by
  induction k generalizing v with
  | zero => exact ⟨v,.initial v,rfl⟩
  | succ k ih =>
    have nonempty : (inputs adjacent v).Nonempty := ⟨v,mem_inputs.mpr (Or.inl rfl)⟩
    obtain ⟨w,visible,eq⟩ := (inputs adjacent v).exists_mem_eq_sup nonempty
      (roundValue adjacent uid k)
    obtain ⟨u,path,origin⟩ := ih w
    have here : Exposure adjacent (k+1) u v := by
      rcases mem_inputs.mp visible with rfl | wire
      · exact .retained path
      · exact .received path wire
    exact ⟨u,here,eq.trans origin⟩
```

#### roundValue_elects_max_at_diameter

A common upper bound on diameter makes every initial identifier reachable in the reference. Distinct identifiers determine the unique leader.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxReference.lean#L63)

```lean
theorem roundValue_elects_max_at_diameter {adjacent : Node → Node → Bool} {uid : Node → Nat}
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ u, uid u ≤ uid top)
    {diameter : Nat} (covers : ∀ u v, Exposure adjacent diameter u v) (v : Node) :
    (roundValue adjacent uid diameter v = uid v) ↔ v = top := by
  rw [roundValue_eq_max_at_diameter maximum covers v]
  exact ⟨fun equal => (distinct equal).symm,fun equal => congrArg uid equal.symm⟩
```

#### localStep

Each send has a link-specific cursor. Each local advance needs the matching tag at the expected position on every incoming link.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxModel.lean#L48)

```lean
/-- Independent sends can lag behind local advancement. Their cursors
preserve the order of tags on each outgoing FIFO. An advance consults
only messages of the next required round. Retained earlier entries
provide immutable occurrence indices for the proof. -/
def localStep (diameter own : Nat) (i : Node) (s : Local Edge) :
    Act Node Edge → Local Edge → Prop
  | .send e m,t => G.source e = i ∧ s.stopped = false ∧ s.sent e < diameter ∧
      m.round = s.sent e ∧ s.values[m.round]? = some m.value ∧
      t = {s with sent := Function.update s.sent e (m.round+1)}
  | .receive e m,t => G.target e = i ∧ t = store e m s
  | .internal j _,t => j = i ∧ s.stopped = false ∧ nextRound s < diameter ∧
      (∀ e ∈ inbound G i, hasRound s e) ∧ t = {s with values := s.values ++ [nextValue G i s]}
  | .respond j leader,t => j = i ∧ s.stopped = false ∧ s.announced = false ∧
      nextRound s = diameter ∧ leader = decide (s.values.getLastD 0 = own) ∧
      t = {s with announced := true}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ => nomatch x
```

#### history_ok

The received prefix followed by the in-transit queue is the reference prefix counted by the send cursor.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxHistory.lean#L334)

```lean
theorem history_ok {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (live : NoStops r) (n : Nat) :
    HistoryOK G diameter uid (r.stateAt n) := by
  induction n with
  | zero =>
    have initialNode (i : Node) : node (r.stateAt 0) i = initial (uid i) := run.1 (.inl i)
    have initialQueue (e : Edge) : queue (r.stateAt 0) e = [] := run.1 (.inr e)
    refine ⟨fun i => by rw [initialNode]; rfl,?_,?_⟩
    · intro i
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [initialNode]
      rfl
    · intro e
      rw [initialNode,initialNode,initialQueue]
      rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      apply ih.step (run.2 _ _ _ hit)
      intro i stop
      subst a
      exact live _ _ _ hit
```

#### report_iff_maximum

When a node reports, its final estimate is the maximum original identifier.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxHistory.lean#L360)

```lean
theorem report_iff_maximum {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (live : NoStops r)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top)
    (covers : ∀ u v, Exposure (adjacent G) diameter u v)
    {k : Nat} {i : Node} {b : Bool} {state : Config Node Edge}
    (hit : r.events.get? k = some (.respond i b,state)) : b = true ↔ i = top := by
  have facts := acting_step (run.2 _ _ _ hit)
  have completed : nextRound (node (r.stateAt k) i) = diameter := facts.2.2.2.1
  have label : b = decide ((node (r.stateAt k) i).values.getLastD 0 = uid i) := facts.2.2.2.2.1
  have values := ((history_ok run live k).local_values i).2
  rw [label,values,completed,prefix_last,decide_eq_true_eq]
  exact roundValue_elects_max_at_diameter distinct maximum covers i
```

#### send_bound

The global send count is the sum of outgoing cursors, each bounded by the common round cap.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxCount.lean#L143)

```lean
/-- There is at most one send per directed link and tagged round.
This counts every actual send, including sends left behind a fast receiver. -/
theorem send_bound {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge * diameter := by
  obtain ⟨count,capped⟩ := send_cursor_accounting run k
  rw [count]
  exact Finset.sum_le_card_nsmul _ _ _ (fun e _ => capped e)
```

#### eventually_quiescent

Every no-stop event increases an actual state count, with a finite upper bound. A fair execution cannot settle with an enabled task.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxProgress.lean#L170)

```lean
theorem eventually_quiescent {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G diameter uid)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.stateAt j = r.stateAt k) ∧
      ∀ task, ¬ (tasks G diameter uid).Enabled task (r.stateAt k) := by
  obtain ⟨k,cut⟩ := eventually_no_events fair.1 live
  refine ⟨k,fun _ later => state_stays_after cut later,?_⟩
  intro task enabled
  rcases fair.2 task with occurs | disabled
  · obtain ⟨j,later,a,t,hit,_⟩ := occurs k
    rw [cut j later] at hit
    contradiction
  · obtain ⟨j,later,off⟩ := disabled k
    rw [state_stays_after cut later] at off
    exact off enabled
```

#### quiet_completes_rounds

In a quiescent state, every available send has occurred, channel queues are empty, and a node with all inputs for its next round can advance.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxElection.lean#L63)

```lean
theorem quiet_completes_rounds (ok : HistoryOK G diameter uid s)
    (quiet : ∀ task, ¬ (tasks G diameter uid).Enabled task s) (i : Node) :
    nextRound (node s i) = diameter := by
  have completed (k : Nat) (valid : k ≤ diameter) : ∀ j, k ≤ nextRound (node s j) := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      have earlier := ih (by omega)
      intro j
      by_contra! pending
      have equal : nextRound (node s j) = k := Nat.le_antisymm (Nat.le_of_lt_succ pending) (earlier j)
      apply quiet_ready_advances ok quiet j (by omega)
      intro e member
      have destination : G.target e = j := by simpa [inbound] using member
      have sent := quiet_sent ok quiet (show k < diameter by omega) e (earlier (G.source e))
      have arrived := congrArg List.length (ok.sentShape e)
      rw [quiet_queue_empty quiet e,List.append_nil,prefix_length,destination] at arrived
      exact ok.hasRound_of_length destination (by rw [equal,arrived]; exact sent)
  exact Nat.le_antisymm (ok.local_values i).1 (completed diameter le_rfl i)
```

#### election_correct

Every node reports its own role in a fair stop-free run, and only the maximum-identifier node reports itself as leader.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxElection.lean#L183)

```lean
/-- On a fair stop-free execution, every process actually reports once, and
its report is positive exactly at the unique highest-identifier process. -/
theorem election_correct {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G diameter uid)) (live : NoStops r)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top)
    (covers : ∀ u v, Exposure (adjacent G) diameter u v) :
    ∀ i, ∃ j b t, r.events.get? j = some (.respond i b,t) ∧
      (b = true ↔ i = top) ∧
      ∀ k c q, r.events.get? k = some (.respond i c,q) → k = j := by
  obtain ⟨k,_,quiet⟩ := eventually_quiescent fair live
  intro i
  obtain ⟨j,_,b,t,report⟩ := reported_occurrence fair.1 i k
    (quiet_reported (history_ok fair.1 live k) quiet i)
  exact ⟨j,b,t,report,report_iff_maximum fair.1 live distinct maximum covers report,
    fun _ _ _ hit => report_once fair.1 hit report⟩
```

#### fair_send_total

All links reach their final send cursors in every fair stop-free execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncFloodMaxElection.lean#L199)

```lean
/-- The actual finite prefix bound is attained by every fair stop-free
execution. The last-round sends also finish when local reports race ahead. -/
theorem fair_send_total {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G diameter uid)) (live : NoStops r) :
    ∃ k, PointToPoint.sendCount r k = Fintype.card Edge * diameter := by
  obtain ⟨k,_,quiet⟩ := eventually_quiescent fair live
  have ok := history_ok fair.1 live k
  obtain ⟨count,cap⟩ := send_cursor_accounting fair.1 k
  have all (e : Edge) : cursor G (r.stateAt k) e = diameter := by
    apply Nat.le_antisymm (cap e)
    cases eq : diameter with
    | zero => exact Nat.zero_le _
    | succ previous =>
      have complete := quiet_completes_rounds ok quiet (G.source e)
      have sent := quiet_sent ok quiet (show previous < diameter by omega) e (show previous ≤ _ by omega)
      exact Nat.succ_le_of_lt sent
  refine ⟨k,?_⟩
  rw [count]
  simp [all]
```

<a id="async-first-arrival-spanning-tree"></a>

## §15.3 · First-arrival spanning trees · Why does a first-arrival search build a tree, and how soon are parents reported?

Trace each parent pointer to its earlier send. Bound discovery using the short routes of the original graph.

#### localStep

Nonroot processes take the first delivered search as their parent. Searches use all outgoing links except the reverse of that parent edge.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeModel.lean#L40)

```lean
def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e _,t => G.source e = i ∧ s.stopped = false ∧ discovered root i s ∧
      s.sent e = false ∧ (∀ pe ∈ s.parent, e ≠ G.reverse pe) ∧
      t = {s with sent := (Function.update s.sent e true)}
  | .receive e _,t => G.target e = i ∧ t = takeSearch root i e s
  | .respond j e,t => j = i ∧ i ≠ root ∧ s.stopped = false ∧ s.reported = false ∧
      s.parent = some e ∧ t = {s with reported := true}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ | .internal _ x,_ => nomatch x
```

#### new_parent_from_search

A new parent identifies the link of the search just received by an undiscovered nonroot.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeSafety.lean#L43)

```lean
/-- An instruction changing a parent can only be a search delivery from
the newly named predecessor, at a process with no previous parent. -/
theorem new_parent_from_search {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) {i : Node} {e : Edge}
    (after : (node t i).parent = some e) (fresh : (node s i).parent = none) :
    a = .receive e () ∧ G.target e = i ∧ i ≠ root := by
  by_cases same : owner G a = i
  · subst i
    have taken := owner_step move
    cases a <;> simp only [owner,localStep] at taken after fresh ⊢
    case invoke _ x => exact x.elim
    case internal _ x => exact x.elim
    case send => rw [taken.2.2.2.2.2,fresh] at after; contradiction
    case respond => rw [taken.2.2.2.2.2,fresh] at after; contradiction
    case stop => rw [taken.2,fresh] at after; contradiction
    case receive incoming packet =>
      cases packet
      rw [taken.2,takeSearch] at after
      split at after
      · rw [fresh] at after
        contradiction
      · rename_i legal
        have different : G.target incoming ≠ root := fun same => legal (Or.inr (Or.inl same))
        have equal : incoming = e := Option.some.inj after
        subst incoming
        exact ⟨rfl,rfl,different⟩
  · rw [other_node move same,fresh] at after
    contradiction
```

#### parent_paths

Each parent link leads to a sender that was already discovered. Parent pointers persist across events.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeSafety.lean#L101)

```lean
/-- Each new parent is justified by a real strictly earlier FIFO send.
The sender was already discovered when it sent that search. -/
theorem parent_paths {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root)) (k : Nat) :
    (node (r.stateAt k) root).parent = none ∧
    (∀ i e, (node (r.stateAt k) i).parent = some e → G.target e = i) ∧
    ∀ i, discovered root i (node (r.stateAt k) i) →
      ParentPath G root (fun j => (node (r.stateAt k) j).parent) i := by
  induction k with
  | zero =>
    have start (i : Node) : node (r.stateAt 0) i = initial := run.1 (.inl i)
    refine ⟨by rw [start]; rfl,?_,?_⟩
    · intro i e recorded
      rw [start] at recorded
      contradiction
    · intro i startAt
      rw [start] at startAt
      have same : i = root := by simpa [discovered,initial] using startAt
      subst i
      exact .base
  | succ k ih =>
    obtain ⟨rootFree,ports,rooted⟩ := ih
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using And.intro rootFree (And.intro ports rooted)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      have transform {i : Node} {e : Edge} (here : (node t i).parent = some e) :
          (node (r.stateAt k) i).parent = some e ∨
            (a = .receive e () ∧ G.target e = i ∧ i ≠ root) := by
        cases before : (node (r.stateAt k) i).parent with
        | none => exact Or.inr (new_parent_from_search move here before)
        | some old =>
          have eq : some e = some old := here.symm.trans (step_parent_persists move before)
          exact Or.inl eq.symm
      refine ⟨?_,?_,?_⟩
      · cases new : (node t root).parent with
        | none => rfl
        | some e =>
          rcases transform new with before | fresh
          · rw [rootFree] at before
            contradiction
          · exact (fresh.2.2 rfl).elim
      · intro i e recorded
        rcases transform recorded with before | fresh
        · exact ports _ _ before
        · exact fresh.2.1
      · intro i active
        rcases active with rfl | found
        · exact .base
        have liftAt (j : Node) (known : discovered root j (node (r.stateAt k) j)) :
            ParentPath G root (fun j => (node t j).parent) j :=
          (rooted j known).lift (fun _ _ old => step_parent_persists move old)
        obtain ⟨edge,recorded⟩ := Option.isSome_iff_exists.mp found
        rcases transform recorded with before | fresh
        · exact liftAt i (Or.inr (Option.isSome_iff_exists.mpr ⟨edge,before⟩))
        · have recv : r.events.get? k = some (.receive edge (),t) := fresh.1 ▸ hit
          obtain ⟨j,prior,v,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
            (endpoints G root) r edge run recv
          have sourceReady : discovered root (G.source edge) (node (r.stateAt j) (G.source edge)) :=
            (owner_step (run.2 _ _ _ sent)).2.2.1
          have holds : discovered root (G.source edge) (node (r.stateAt k) (G.source edge)) := by
            rcases sourceReady with base | old
            · exact Or.inl base
            · obtain ⟨e,before⟩ := Option.isSome_iff_exists.mp old
              exact Or.inr (Option.isSome_iff_exists.mpr ⟨e,parent_persists run prior.le before⟩)
          exact .link recorded (liftAt _ holds)
```

#### parent_wellFounded

The recorded parent relation is well founded at every execution prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeSafety.lean#L212)

```lean
/-- The parent relation is acyclic on every legal execution prefix. -/
theorem parent_wellFounded {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root)) (k : Nat) :
    WellFounded (ParentRel G (fun j => (node (r.stateAt k) j).parent)) := by
  obtain ⟨rootFree,_,paths⟩ := parent_paths run k
  constructor
  intro i
  cases found : (node (r.stateAt k) i).parent with
  | none =>
    constructor
    rintro p ⟨e,here,_⟩
    change (node (r.stateAt k) i).parent = some e at here
    rw [found] at here
    contradiction
  | some e =>
    exact ParentPath.accessible
      (parent := fun j => (node (r.stateAt k) j).parent) rootFree
      (paths i (Or.inr (Option.isSome_iff_exists.mpr ⟨e,found⟩)))
```

#### connected_discovered

Each fair outgoing search crosses its link unless the target already has a route from the root.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeReach.lean#L165)

```lean
theorem connected_discovered (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (i : Node) (reaches : Relation.ReflTransGen (Neighbor G) root i) :
    ∃ k, discovered root i (node (r.stateAt k) i) := by
  induction reaches with
  | refl => exact ⟨0,Or.inl rfl⟩
  | tail _ link ih =>
    obtain ⟨k,active⟩ := ih
    obtain ⟨e,source,target⟩ := link
    simpa [target] using discovered_across_edge fair live e (source.symm ▸ active)
```

#### parent_report

Every root-reachable nonroot reports on the fair stop-free path. Its reported parent remains fixed.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeReport.lean#L88)

```lean
/-- A reachable nonroot process makes a single actual parent report,
and its parent remains the reported incident edge. -/
theorem parent_report (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (i : Node) (nonRoot : i ≠ root) (reaches : Relation.ReflTransGen (Neighbor G) root i) :
    ∃ j e t, r.events.get? j = some (.respond i e,t) ∧ G.target e = i ∧
      (∀ k ≥ j, (node (r.stateAt k) i).parent = some e) ∧
      ∀ k d q, r.events.get? k = some (.respond i d,q) → k = j := by
  have existsReport : ∃ j e t, r.events.get? j = some (.respond i e,t) := by
    classical
    by_contra! absent
    obtain ⟨k,discoveredAt⟩ := connected_discovered fair live i reaches
    have someParent := discoveredAt.resolve_left nonRoot
    obtain ⟨e,parent⟩ := Option.isSome_iff_exists.mp someParent
    let job : (processTasks G root i).Task := .inr e
    let task : (tasks G root).Task := ⟨.inl i,job⟩
    have enabled (j : Nat) (past : k ≤ j) : (tasks G root).Enabled task (r.stateAt j) := by
      apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
        (PointToPoint.localTasks (endpoints G root) (processTasks G root)) (r.stateAt j)
        (.inl i) job).mpr
      exact ⟨.respond i e, {node (r.stateAt j) i with reported := true},⟨rfl,rfl⟩,
        rfl,nonRoot,never_stopped fair.1 live j i,no_report_flag fair.1 i absent j,
        parent_persists fair.1 past parent,rfl⟩
    rcases fair.2 task with occurs | disabled
    · obtain ⟨j,_,a,t,hit,member⟩ := occurs k
      cases a with
      | respond v d =>
        obtain ⟨_,rfl⟩ := member
        exact absent j d t hit
      | send d _ =>
        obtain ⟨port,impossible,_⟩ := member
        change Sum.inr e = Sum.inl port at impossible
        contradiction
      | receive | invoke | stop | internal => exact member.elim
    · obtain ⟨j,later,off⟩ := disabled k
      exact off (enabled j later)
  obtain ⟨j,e,t,hit⟩ := existsReport
  have parent : (node (r.stateAt j) i).parent = some e := (owner_step (fair.1.2 _ _ _ hit)).2.2.2.2.1
  exact ⟨j,e,t,hit,(parent_paths fair.1 j).2.1 _ _ parent,
    fun _ past => parent_persists fair.1 past parent,fun _ _ _ seen => report_once fair.1 seen hit⟩
```

#### send_bound

Each actual send sets the one-shot flag of its own outgoing edge.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeCount.lean#L60)

```lean
/-- Asynchronous first-arrival spanning tree construction sends at most
one search per directed link, in every legal prefix. -/
theorem send_bound (run : r.IsExecution (network G root)) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge := by
  rw [send_accounting run]
  simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset Edge)
    (fun e => sentBit G (r.stateAt k) e) 1 (by
      intro e _
      unfold sentBit
      cases (node (r.stateAt k) (G.source e)).sent e <;> decide)
```

#### discover_next_by

A send and a FIFO delivery suffice unless the destination is already discovered.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeTime.lean#L255)

```lean
/-- Discovery can advance by one graph hop within a send and a head
delivery deadline, regardless of which other search reaches that node first. -/
theorem discover_next_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {a : Nat} {ell d : Duration}
    (sendBound : bound (sendTask G root e) = some ell)
    (deliveryBound : bound (deliveryTask G root e) = some d)
    (source : discovered root (G.source e) (node (r.stateAt a) (G.source e))) :
    ∃ j, discovered root (G.target e) (node (r.stateAt j) (G.target e)) ∧
      time j ≤ time a+(ell.val+d.val) := by
  by_cases reached : discovered root (G.target e) (node (r.stateAt a) (G.target e))
  · exact ⟨a,reached,le_self_add⟩
  have deliver (b : Nat) (queued : queue (r.stateAt b) e ≠ []) (sentBy : time b ≤ time a+ell.val) :
      ∃ j, discovered root (G.target e) (node (r.stateAt j) (G.target e)) ∧
        time j ≤ time a+(ell.val+d.val) := by
    obtain ⟨j,_,t,hit,due⟩ := deliver_by run clock e deliveryBound queued
    refine ⟨j+1,?_,?_⟩
    · rw [Path.poststate hit]
      exact receive_discovers run live hit
    · simpa [add_assoc] using due.trans (add_le_add_left sentBy d.val)
  cases sent : (node (r.stateAt a) (G.source e)).sent e with
  | true =>
    apply deliver a _ le_self_add
    rw [queue_before_discovery run live e a reached]
    simp [sent]
  | false =>
    have ready : searchReady G root e (r.stateAt a) := by
      refine ⟨source,sent,?_⟩
      intro pe mem reverse
      have earlier := parent_is_discovered run (Option.mem_def.mp mem)
      have target : G.target e = G.source pe := by rw [reverse,G.target_reverse]
      exact reached (target.symm ▸ earlier)
    obtain ⟨j,_,t,hit,onTime⟩ := send_by run live clock e sendBound ready
    apply deliver (j+1) _ onTime
    rw [Path.poststate hit,queue_send (run.2 _ _ _ hit)]
    simp
```

#### reports_within_diameter

A graph path bounds discovery time. One additional local deadline supplies the report.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeTime.lean#L413)

```lean
/-- A common upper bound on root-to-node shortest walks bounds all
actual reports in the worst admissible clock of a fair execution. -/
theorem reports_within_diameter (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (domain : Nonempty (r.Clock fair bound)) {ell d : Duration}
    (sends : ∀ e, bound (sendTask G root e) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root e) = some d)
    (reports : ∀ i e, bound (reportTask G root i e) = some ell)
    (D : Nat) (within : ∀ i, ∃ h ≤ D, Hops G root h i) :
    ∀ i, i ≠ root → ∃ (occurrence : r.EventOccurrence) (e : Edge) (t : Config Node Edge),
      r.events.get? occurrence.val = some (.respond i e,t) ∧
      r.timeUntil fair bound domain occurrence ≤ (((D : ℝ≥0)*(ell.val+d.val)+ell.val) : ℝ≥0∞) := by
  intro i nonroot
  obtain ⟨h,fits,walk⟩ := within i
  obtain ⟨j,e,t,hit,byHop⟩ :=
    report_timeUntil_le fair live domain sends deliveries nonroot (reports i) walk
  have cast : (h : ℝ≥0) ≤ ↑D := by exact_mod_cast fits
  have boundHop : (h : ℝ≥0)*(ell.val+d.val)+ell.val ≤ (D : ℝ≥0)*(ell.val+d.val)+ell.val := by
    gcongr
  exact ⟨j,e,t,hit,byHop.trans (ENNReal.coe_le_coe.mpr boundHop)⟩
```

#### first_arrival_can_use_two_hops

The target discovers the root through the intermediate process even though it has a direct link from the root.

[Lean source](../DistributedAlgorithms/IOA/AsyncSpanningTreeExample.lean#L106)

```lean
/-- In a three-node graph the direct root link exists, yet the target can
receive the search via the intermediate process first and retain that
two-hop parent path. -/
theorem first_arrival_can_use_two_hops :
    ∃ s, (network triangle 0).Reachable s ∧ Hops triangle 0 1 2 ∧
      (node s 2).parent = some middleTarget ∧ (node s 1).parent = some rootMiddle := by
  let s₁ := afterSend beginning rootMiddle
  let s₂ := afterReceive s₁ rootMiddle
  let s₃ := afterSend s₂ middleTarget
  let s₄ := afterReceive s₃ middleTarget
  have s₀ : (network triangle 0).Reachable beginning := by
    refine ⟨beginning,[],?_,.nil _⟩
    intro c
    cases c <;> rfl
  have step₁ : (network triangle 0).step beginning (.send rootMiddle ()) s₁ :=
    sendStep _ _ rfl (Or.inl rfl) rfl (by intro p hp; simp [beginning,node,initial] at hp)
  have step₂ : (network triangle 0).step s₁ (.receive rootMiddle ()) s₂ :=
    receiveStep _ _ (by decide)
  have step₃ : (network triangle 0).step s₂ (.send middleTarget ()) s₃ := by
    apply sendStep _ _
    · decide
    · exact Or.inr (by decide)
    · decide
    · intro p hp
      have equality : p = rootMiddle := by
        have h : (node s₂ (1 : V)).parent = some rootMiddle := by decide
        change p ∈ (node s₂ (1 : V)).parent at hp
        rw [h] at hp
        exact Option.some.inj (Option.mem_def.mp hp).symm
      subst p
      decide
  have step₄ : (network triangle 0).step s₃ (.receive middleTarget ()) s₄ :=
    receiveStep _ _ (by decide)
  refine ⟨s₄,(((s₀.step step₁).step step₂).step step₃).step step₄,?_,by decide,by decide⟩
  exact Hops.append (e := rootTarget) Hops.zero
```

<a id="async-broadcast-ack"></a>

## §15.3 · Broadcast and return aggregation · How can the root know that everyone received the message and contributed?

Follow the actual FIFO search and answer events, then prove which contributions the root’s report covers.

#### localStep

A first search stores the payload and fixes a parent. Other requests get negative answers. A child sends its positive answer when all its search ports have replied.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckModel.lean#L89)

```lean
/-- Each search gets either an immediate negative response or a positive
response once the new child has obtained all of its own responses. The
root's result uses exactly the same readiness rule as a child's response. -/
def localStep (own : Nat) (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e (.search value),t =>
    e ∈ outgoing G i s ∧ s.stopped = false ∧ s.payload = some value ∧ s.sent e = false ∧
      t = {s with sent := (Function.update s.sent e true)}
  | .send e (.answer .nonChild),t =>
    G.source e = i ∧ s.stopped = false ∧ s.refusals e = true ∧
      t = {s with refusals := (Function.update s.refusals e false)}
  | .send e (.answer (.childComplete value)),t =>
    G.source e = i ∧ i ≠ root ∧ s.stopped = false ∧ s.completed = false ∧
      s.parent.map G.reverse = some e ∧ ready G i s ∧ value = aggregate G own i s ∧
      t = {s with completed := true}
  | .receive e (.search value),t =>
    G.target e = i ∧ t = searchReceived G root i e value s
  | .receive e (.answer response),t =>
    G.target e = i ∧ t = answerReceived G e response s
  | .respond j value,t =>
    j = i ∧ i = root ∧ s.stopped = false ∧ s.completed = false ∧ ready G i s ∧
      value = aggregate G own i s ∧ t = {s with completed := true}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ | .internal _ x,_ => nomatch x
```

#### payload_is_root_value

Every received search carrying a payload is linked to an actual earlier send.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckSafety.lean#L74)

```lean
/-- The payload obtained at any discovered process is the initialized
root broadcast. A first search is linked to its actual earlier send. -/
theorem payload_is_root_value (run : r.IsExecution (network G root value input)) (k : Nat) :
    ∀ i m, (node (r.stateAt k) i).payload = some m → m = value := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro i m stored
      have start : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
      rw [start] at stored
      simp only [initial] at stored
      split at stored
      · exact (Option.some.inj stored).symm
      · contradiction
    | succ k =>
      intro i m stored
      cases event : r.events.get? k with
      | none =>
        exact ih k (by omega) i m (by simpa [Path.stateAt,event] using stored)
      | some pair =>
        obtain ⟨a,t⟩ := pair
        rw [Path.poststate event] at stored
        have taken := run.2 _ _ _ event
        by_cases here : owner G a = i
        · subst i
          rcases local_payload_source (owner_step taken) stored with old | ⟨e,new⟩
          · exact ih k (by omega) _ _ old
          · subst a
            obtain ⟨j,earlier,s,hit,_⟩ :=
              PointToPoint.network_receive_has_earlier_send (endpoints G root value input) r e run event
            have carries : (node (r.stateAt j) (G.source e)).payload = some m :=
              (owner_step (run.2 _ _ _ hit)).2.2.1
            exact ih j (by omega) _ _ carries
        · rw [other_node taken here] at stored
          exact ih k (by omega) _ _ stored
```

#### stored_child_reply

The sender computed the reported value at an earlier step and retains the corresponding parent edge.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckSafety.lean#L384)

```lean
/-- A stored positive reply identifies a real child at the current
boundary, and contains the result it computed at its earlier send. -/
theorem stored_child_reply (run : r.IsExecution (network G root value input))
    {k : Nat} {i : Node} {e : Edge} {answer : Nat}
    (stored : (node (r.stateAt k) i).replies e = some (.childComplete answer)) :
    G.source e = i ∧ (node (r.stateAt k) (G.target e)).parent = some e ∧
      ∃ j < k, ∃ s, r.events.get? j = some (.send (G.reverse e) (.answer (.childComplete answer)),s) ∧
        ready G (G.target e) (node (r.stateAt j) (G.target e)) ∧
        answer = aggregate G (input (G.target e)) (G.target e) (node (r.stateAt j) (G.target e)) := by
  obtain ⟨arrival,prior,t,received,target⟩ := stored_reply_has_receive run k i e stored
  obtain ⟨j,early,s,sent,parent,wasReady,result⟩ := child_reply_provenance run received
  rw [G.target_reverse] at target
  rw [G.source_reverse] at parent wasReady result
  rw [G.reverse_reverse] at parent
  exact ⟨target,parent_persists run (Nat.le_of_lt (early.trans prior)) parent,
    j,early.trans prior,s,sent,wasReady,result⟩
```

#### stored_nonchild_reply

A negative reply comes from an already joined recipient whose parent is a different port.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckSafety.lean#L401)

```lean
/-- A negative stored reply refers to a reached process that never chose
this search as its parent. -/
theorem stored_nonchild_reply (run : r.IsExecution (network G root value input))
    {k : Nat} {i : Node} {e : Edge}
    (stored : (node (r.stateAt k) i).replies e = some .nonChild) :
    G.source e = i ∧ (node (r.stateAt k) (G.target e)).payload = some value ∧
      (node (r.stateAt k) (G.target e)).parent ≠ some e := by
  obtain ⟨arrival,prior,t,received,target⟩ := stored_reply_has_receive run k i e stored
  obtain ⟨j,early,s,sent,data,notParent⟩ := nonchild_reply_provenance run received
  rw [G.target_reverse] at target
  rw [G.source_reverse] at data notParent
  rw [G.reverse_reverse] at notParent
  have stable := joined_node_stable run (Nat.le_of_lt (early.trans prior)) (by rw [data]; rfl)
  exact ⟨target,stable.2.trans data,fun parent => notParent (stable.1.symm.trans parent)⟩
```

#### aggregate_includes_child

The aggregate covers each stored positive child value, which remains stable after the child replies.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckAggregate.lean#L86)

```lean
/-- A completed child contributes the same aggregate at all later
boundaries. The parent's aggregate is at least that stored value. -/
theorem aggregate_includes_child (run : r.IsExecution (network G root value input))
    {k : Nat} {i : Node} {e : Edge} {child : Nat}
    (port : e ∈ outgoing G i (node (r.stateAt k) i))
    (stored : (node (r.stateAt k) i).replies e = some (.childComplete child)) :
    child = aggregate G (input (G.target e)) (G.target e) (node (r.stateAt k) (G.target e)) ∧
      child ≤ aggregate G (input i) i (node (r.stateAt k) i) := by
  obtain ⟨_,_,j,early,t,hit,wasReady,reported⟩ := stored_child_reply run stored
  have stays := (ready_result_persists run early.le wasReady).2
  refine ⟨reported.trans stays.symm,?_⟩
  unfold aggregate
  apply le_trans _ (le_max_right ..)
  have sup := Finset.le_sup (f := fun d => childValue ((node (r.stateAt k) i).replies d)) port
  rw [stored] at sup
  exact sup
```

#### root_report_maximum

At completion the root’s result is an original input and dominates all inputs on a connected graph.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckCoverage.lean#L235)

```lean
/-- The actual root completion includes every node reachable from the
root. If every node is reachable, its result equals the largest input. -/
theorem root_report_maximum (run : r.IsExecution (network G root value input))
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i)
    {k result : Nat} {t : Config Node Edge} (hit : r.events.get? k = some (.respond root result,t)) :
    (∀ i, (node (r.stateAt k) i).payload = some value ∧ input i ≤ result) ∧
      ∃ i, result = input i := by
  have facts := owner_step (run.2 _ _ _ hit)
  have atRoot : ready G root (node (r.stateAt k) root) := facts.2.2.2.2.1
  have resultEq : result = aggregate G (input root) root (node (r.stateAt k) root) := facts.2.2.2.2.2.1
  exact ⟨fun i => by rw [resultEq]; exact root_ready_covers run k atRoot i (connected i),
    aggregate_has_origin run k _ _ _ hit rfl⟩
```

#### sends_le_linear

On every legal prefix the actual send count is at most twice the directed link count plus the process count.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckBudget.lean#L270)

```lean
/-- Search and answer sends are counted in the actual execution. Sent
search bits, discharged refusal bits, and completion latches bound the
total, even on prefixes with stops. -/
theorem sends_le_linear (run : r.IsExecution (network G root value input)) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Node + 2*Fintype.card Edge := by
  apply le_trans _ (work_bound G (r.stateAt k))
  induction k with
  | zero => simp [PointToPoint.sendCount,Word.count,Word.rank]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,PointToPoint.sendCount,Word.count_succ,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have grows := work_step (paired run k) (run.2 _ _ _ hit)
      rw [Path.poststate hit]
      cases a <;> simp [PointToPoint.sendCount,Word.count_succ,hit] at ih ⊢ <;>
        simp [charge] at grows <;> omega
```

#### eventually_quiescent

The bounded work count charges sends, reports and actual FIFO receipts. Weak fairness rules out an enabled task at the settled boundary.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckBudget.lean#L414)

```lean
/-- Fairness turns a finite event bound into a quiescent actual state. -/
theorem eventually_quiescent (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ task, ¬ (tasks G root value input).Enabled task (r.stateAt k) := by
  obtain ⟨k,cut⟩ := eventually_no_events fair.1 live
  refine ⟨k,cut,?_⟩
  intro task enabled
  rcases fair.2 task with occurs | disabled
  · obtain ⟨j,later,a,t,hit,_⟩ := occurs k
    rw [cut j later] at hit
    contradiction
  · obtain ⟨j,later,off⟩ := disabled k
    rw [state_stays cut later] at off
    exact off enabled
```

#### answer_records_reply

A received answer refers to an earlier search and is recorded on the reverse of the arrival port.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckOccurrences.lean#L214)

```lean
theorem answer_records_reply (run : r.IsExecution (network G root value input)) (live : NoStops r)
    {k : Nat} {wire : Edge} {reply : Reply} {post : Config Node Edge}
    (hit : r.events.get? k = some (.receive wire (.answer reply),post)) :
    ∃ result, (node post (G.target wire)).replies (G.reverse wire) = some result := by
  obtain ⟨before,early,t,answer,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root value input) r wire run hit
  have taken := owner_step (run.2 _ _ _ answer)
  have wasHeard : (node (r.stateAt before) (G.source wire)).heard (G.reverse wire) = true := by
    cases reply with
    | nonChild => exact refusal_has_heard run before _ wire taken.2.2.1
    | childComplete n =>
      have parent : (node (r.stateAt before) (G.source wire)).parent.map G.reverse = some wire :=
        taken.2.2.2.2.1
      cases hp : (node (r.stateAt before) (G.source wire)).parent with
      | none => simp [hp] at parent
      | some port =>
        rw [hp] at parent
        have eq : G.reverse port = wire := Option.some.inj parent
        simpa only [← eq,G.reverse_reverse] using parent_has_heard run before (G.source wire) port hp
  rw [← G.target_reverse] at wasHeard
  obtain ⟨arrived,earlier,m,s,search⟩ :=
    (heard_search_iff run live (G.reverse wire) before).mp wasHeard
  obtain ⟨sent,older,u,enqueued,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root value input) r (G.reverse wire) run search
  have earlierSend := (sent_search_iff run (G.reverse wire) k).mpr
    ⟨sent,older.trans (earlier.trans early),m,u,enqueued⟩
  rw [G.source_reverse] at earlierSend
  have that := owner_step (run.2 _ _ _ hit)
  have state : node post (G.target wire) = answerReceived G wire reply (node (r.stateAt k) (G.target wire)) :=
    that.2
  have stopped := running run live k (G.target wire)
  rw [state]
  cases old : (node (r.stateAt k) (G.target wire)).replies (G.reverse wire) with
  | none => exact ⟨reply,by simp [answerReceived,stopped,earlierSend,old]⟩
  | some saved => exact ⟨saved,by simp [answerReceived,old]⟩
```

#### fair_root_completes

Leaf-to-root induction closes the dependencies of positive answers. All nodes have received the payload when the root reports.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckProgress.lean#L253)

```lean
/-- A finite connected graph under weak fairness gives an actual root
completion whose aggregate is the largest original contribution. -/
theorem fair_root_completes (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ k result t, r.events.get? k = some (.respond root result,t) ∧
      (∀ i, (node (r.stateAt k) i).payload = some value ∧ input i ≤ result) ∧
      ∃ i, result = input i := by
  obtain ⟨k,rest,quiet⟩ := eventually_quiescent fair live
  have readyRoot := ready_at_quiescence fair live rest quiet connected root
  have complete : (node (r.stateAt k) root).completed = true := by
    cases done : (node (r.stateAt k) root).completed with
    | true => rfl
    | false =>
      exfalso
      apply disabled_locally quiet (.inl root) (.inr ())
      exact ⟨.respond root (aggregate G (input root) root (node (r.stateAt k) root)),
        {node (r.stateAt k) root with completed := true},⟨rfl,rfl⟩,
        rfl,rfl,running fair.1 live k root,done,readyRoot,rfl,rfl⟩
  obtain ⟨j,_,a,t,hit,completed⟩ := completion_occurrence fair.1 k root complete
  cases a with
  | respond i result =>
    have ident : i = root := completed
    subst i
    exact ⟨j,result,t,hit,root_report_maximum fair.1 connected hit⟩
  | send e packet =>
    cases packet with
    | search _ => exact completed.elim
    | answer response =>
      cases response with
      | nonChild => exact completed.elim
      | childComplete result =>
        have source : G.source e = root := completed
        have nonroot : G.source e ≠ root := (owner_step (fair.1.2 _ _ _ hit)).2.1
        exact (nonroot source).elim
  | receive | stop | internal | invoke => exact completed.elim
```

<a id="async-broadcast-time"></a>

## §15.3 · Linear broadcast and aggregation time · How soon does the root finish after starting the broadcast?

Bound the FIFO wait, then follow discovery, nonchild replies and child replies to the actual root output.

#### queue_length_le_three

Each of the three possible packet kinds is sent at most once on an individual directed link.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckPortBound.lean#L199)

```lean
theorem queue_length_le_three (run : r.IsExecution (network G root value input)) (k : Nat) (e : Edge) :
    (queue (r.stateAt k) e).length ≤ 3 := by
  have distinct := queue_kinds_nodup run k e
  have eq := List.toFinset_card_of_nodup distinct
  rw [List.length_map] at eq
  rw [← eq]
  simpa using Finset.card_le_univ ((queue (r.stateAt k) e).map sendKind).toFinset
```

#### queued_packet_by

FIFO order counts the known packet and any earlier queued packets. Later appends cannot delay it.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckChannelTime.lean#L114)

```lean
/-- Even with a backlog, a packet already queued on a broadcast link
is delivered within three head-service deadlines. -/
theorem queued_packet_by (run : r.IsExecution (network G root value input))
    (clock : r.Admissible (tasks G root value input) bound time) (e : Edge) {d : Duration}
    (deadline : bound (deliveryTask G root value input e) = some d)
    {a : Nat} {m : Packet} (queued : m ∈ queue (r.stateAt a) e) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e m,t) ∧ time (k+1) ≤ time a+3*d.val := by
  obtain ⟨before,after,position⟩ := List.append_of_mem queued
  obtain ⟨k,later,t,hit,due⟩ := queued_delivery_by_aux run clock e deadline before position
  have length := queue_length_le_three run a e
  rw [position,List.length_append,List.length_cons] at length
  have units : before.length + 1 ≤ 3 := by omega
  have byThree : (↑(before.length+1) : ℝ≥0)*d.val ≤ 3*d.val := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast units
  exact ⟨k,later,t,hit,due.trans (add_le_add_right byThree (time a))⟩
```

#### search_discovers_by

The reverse-parent neighbor already has the broadcast. Any other outgoing link supports an actual search.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckDiscoveryTime.lean#L134)

```lean
theorem search_discovers_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) (e : Edge) {a : Nat} {ell d : Duration}
    (sendBound : bound (searchTask G root value input e) = some ell)
    (receiveBound : bound (deliveryTask G root value input e) = some d)
    (source : joined (r.stateAt a) (G.source e)) :
    ∃ j, joined (r.stateAt j) (G.target e) ∧ time j ≤ time a + (ell.val+3*d.val) := by
  by_cases member : e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e))
  · obtain ⟨j,m,t,hit,due⟩ := search_sent_by run live clock e sendBound source member
    have queued : Packet.search m ∈ queue (r.stateAt (j+1)) e := by
      rw [Path.poststate hit,queue_sent (run.2 _ _ _ hit)]
      simp
    obtain ⟨k,_,s,received,earliest⟩ := queued_packet_by run clock e receiveBound queued
    have target := (first_search run live e ⟨k,Nat.lt_succ_self _,m,s,received⟩).1
    exact ⟨k+1,target,earliest.trans (by simpa [add_assoc] using add_le_add_left due (3*d.val))⟩
  · have excluded : (node (r.stateAt a) (G.source e)).parent.map G.reverse = some e := by
      by_contra off
      exact member (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,off⟩)
    have reached : joined (r.stateAt a) (G.target e) := by
      cases parent : (node (r.stateAt a) (G.source e)).parent with
      | none => simp [parent] at excluded
      | some p =>
        rw [parent] at excluded
        have eq : G.reverse p = e := Option.some.inj excluded
        rw [← eq,G.target_reverse]
        exact (((rooted_joined run a).2.2 _ source).2 p parent).2
    exact ⟨a,reached,le_self_add⟩
```

#### broadcast_known_by

Whenever a reachable node remains unjoined, a graph edge crosses from a joined process to an unjoined one.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckRoundsTime.lean#L50)

```lean
/-- Each interval of length ell+3d either finds the population already
joined or adds a new process across an actual graph edge. -/
theorem broadcast_known_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {ell d : Duration}
    (sends : ∀ e, bound (searchTask G root value input e) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ a, time a ≤ (Fintype.card Node : ℝ≥0)*(ell.val+3*d.val) ∧ ∀ i, joined (r.stateAt a) i := by
  let cost : ℝ≥0 := ell.val+3*d.val
  let n := Fintype.card Node
  have gain (steps : Nat) : ∃ a, time a ≤ (steps : ℝ≥0)*cost ∧ min steps n ≤ (reached r a).card := by
    induction steps with
    | zero => exact ⟨0,by simp [clock.origin],by simp⟩
    | succ steps ih =>
      obtain ⟨a,onTime,enough⟩ := ih
      classical
      by_cases all : ∀ i, joined (r.stateAt a) i
      · have univ : reached r a = Finset.univ := by
          ext i
          simp [mem_reached]
          exact all i
        exact ⟨a,onTime.trans (by rw [← add_cost]; exact le_self_add),by simp [univ,n]⟩
      · obtain ⟨e,known,unknown⟩ := crossing_edge run connected a all
        obtain ⟨b,new,due⟩ := search_discovers_by run live clock e (sends e) (deliveries e) known
        have later : a ≤ b := by
          by_contra! tooSoon
          exact unknown (joined_later run tooSoon.le new)
        have enlarged : insert (G.target e) (reached r a) ⊆ reached r b := by
          intro i here
          rcases Finset.mem_insert.mp here with rfl | old
          · exact (mem_reached _ _).mpr new
          · exact (mem_reached _ _).mpr (joined_later run later ((mem_reached _ _).mp old))
        have step := Finset.card_le_card enlarged
        rw [Finset.card_insert_of_notMem (fun present => unknown ((mem_reached _ _).mp present))] at step
        have max : (reached r b).card ≤ n := Finset.card_le_univ _
        have timed : time b ≤ (steps : ℝ≥0)*cost+cost :=
          due.trans (add_le_add_left onTime cost)
        exact ⟨b,(add_cost cost steps) ▸ timed,by omega⟩
  obtain ⟨a,timely,enough⟩ := gain n
  have covers : reached r a = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [n] using enough
  exact ⟨a,timely,fun i => (mem_reached _ _).mp (by rw [covers]; exact Finset.mem_univ _)⟩
```

#### negative_sent_by

Once the request installs a pending negative reply, its send task stays enabled until the reply is sent.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckAnswerTime.lean#L55)

```lean
/-- The pending refusal persists until its
own send task takes the action. -/
theorem negative_sent_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) (wire : Edge) {a : Nat} {ell : Duration}
    (deadline : bound (portTask G root value input wire 1) = some ell)
    (pending : (node (r.stateAt a) (G.source wire)).refusals wire = true) :
    ∃ j t, r.events.get? j = some (.send wire (.answer .nonChild),t) ∧ time (j+1) ≤ time a+ell.val := by
  let i := G.source wire
  let ready (s : Config Node Edge) := (node s i).refusals wire = true
  have enabled (k : Nat) (holds : ready (r.stateAt k)) :
      (tasks G root value input).Enabled (portTask G root value input wire 1) (r.stateAt k) := by
    apply (locally_enabled (r.stateAt k) (.inl i) (.inl (⟨wire,rfl⟩,1))).mpr
    exact ⟨.send wire (.answer .nonChild),
      {node (r.stateAt k) i with refusals := (Function.update (node (r.stateAt k) i).refusals wire false)},
      ⟨⟨wire,rfl⟩,rfl,rfl⟩,rfl,running run live k i,holds,rfl⟩
  have stays (k act t) (hit : r.events.get? k = some (act,t))
      (other : ¬ (tasks G root value input).member (portTask G root value input wire 1) act)
      (holds : ready (r.stateAt k)) : ready t :=
    pending_refusal_step (run.2 _ _ _ hit) wire holds
      (fun eq => other ((port_member wire 1 act).mpr ⟨_,eq,rfl⟩))
  obtain ⟨j,_,⟨a,t,hit,member⟩,due⟩ :=
    service_if_persistent clock deadline ready pending enabled stays
  obtain ⟨m,rfl,classified⟩ := (port_member wire 1 _).mp member
  cases m with
  | search _ => simp [sendKind] at classified
  | answer reply =>
    cases reply with
    | childComplete _ => simp [sendKind] at classified
    | nonChild => exact ⟨j,t,hit,due⟩
```

#### negative_replies_by

Observe a common cutoff for the nonchild responses after all nodes have joined.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckRoundsTime.lean#L130)

```lean
/-- Starting from any boundary where everyone is joined, all nonchild
answers fit within two send-and-delivery intervals. -/
theorem negative_replies_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {ell d : Duration}
    (sends : ∀ e, bound (searchTask G root value input e) = some ell)
    (negative : ∀ e, bound (portTask G root value input e 1) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    {a : Nat} (everyone : ∀ i, joined (r.stateAt a) i) :
    ∃ b ≥ a, time b ≤ time a+2*(ell.val+3*d.val) ∧
      ∀ e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e)),
        (node (r.stateAt a) (G.target e)).parent ≠ some e →
        ((node (r.stateAt b) (G.source e)).replies e).isSome := by
  let step := ell.val+3*d.val
  let wanted (e : Edge) (s : Config Node Edge) :=
    e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e)) →
    (node (r.stateAt a) (G.target e)).parent ≠ some e →
    ((node s (G.source e)).replies e).isSome
  have monotone (e : Edge) {j k : Nat} (after : j ≤ k) (known : wanted e (r.stateAt j)) :
      wanted e (r.stateAt k) := fun port notChild => reply_later run after (known port notChild)
  apply bounded_cut clock wanted monotone le_self_add
  intro e
  classical
  by_cases allowed : e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e))
  · by_cases isChild : (node (r.stateAt a) (G.target e)).parent = some e
    · exact ⟨a,le_self_add,fun _ different => (different isChild).elim⟩
    · obtain ⟨j,m,t,sent,bySend⟩ := search_sent_by run live clock e (sends e) (everyone _) allowed
      have queueNow : Packet.search m ∈ queue (r.stateAt (j+1)) e := by
        rw [Path.poststate sent,queue_sent (run.2 _ _ _ sent)]
        simp
      obtain ⟨k,_,s,receipt,byReceipt⟩ := queued_packet_by run clock e (deliveries e) queueNow
      rcases (first_search run live e ⟨k,Nat.lt_succ_self k,m,s,receipt⟩).2 with child | ⟨f,earlier,pending⟩
      · have equals : (node (r.stateAt a) (G.target e)).parent = some e := by
          rcases le_total a (k+1) with after | before
          · exact (joined_node_stable run after (everyone _)).1.symm.trans child
          · exact parent_persists run before child
        exact (isChild equals).elim
      · have onWire : (node (r.stateAt f) (G.source (G.reverse e))).refusals (G.reverse e) = true := by
          rwa [G.source_reverse]
        obtain ⟨j',t',actual,byReply⟩ :=
          negative_sent_by run live clock (G.reverse e) (negative _) onWire
        obtain ⟨b,stored,byStore⟩ := reply_stored_by run live clock (deliveries _) actual
        rw [G.target_reverse,G.reverse_reverse] at stored
        have boundF : time f ≤ time a+step := by
          have arriving : time (k+1) ≤ time a+step := by
            simpa [step,add_assoc] using byReceipt.trans (add_le_add_left bySend (3*d.val))
          exact (clock.mono earlier).trans arriving
        have returned : time b ≤ time f+step := by
          simpa [step,add_assoc] using byStore.trans (add_le_add_left byReply (3*d.val))
        refine ⟨b,?_,fun _ _ => stored⟩
        simpa [step,two_mul,add_assoc] using returned.trans (add_le_add_left boundF step)
  · exact ⟨a,le_self_add,fun port _ => (allowed port).elim⟩
```

#### subtree_ready_by

Each child has fewer descendants than its parent. Induction charges one reply deadline per stage of aggregation.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckRoundsTime.lean#L218)

```lean
/-- At a boundary with all joins and nonchild answers already observed,
subtree aggregation consumes one send-and-delivery interval per
strict decrease of the descendant set. -/
theorem subtree_ready_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {ell d : Duration}
    (positive : ∀ e, bound (portTask G root value input e 2) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    {a : Nat} (everyone : ∀ i, joined (r.stateAt a) i)
    (negatives : ∀ e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e)),
      (node (r.stateAt a) (G.target e)).parent ≠ some e →
      ((node (r.stateAt a) (G.source e)).replies e).isSome)
    (i : Node) :
    ∃ b ≥ a, time b ≤ time a+(Fintype.card Node : ℝ≥0)*(ell.val+3*d.val) ∧ ready G i (node (r.stateAt b) i) := by
  classical
  let size (i : Node) := (descendants G (r.stateAt a) i).card
  let step := ell.val+3*d.val
  have prove (n : Nat) : ∀ i, size i = n → ∃ b ≥ a, time b ≤ time a+(n : ℝ≥0)*step ∧
      ready G i (node (r.stateAt b) i) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i sizeI
      let wanted (e : Edge) (s : Config Node Edge) :=
        e ∈ outgoing G i (node (r.stateAt a) i) → ((node s i).replies e).isSome
      have persists (e : Edge) {b c : Nat} (later : b ≤ c) (known : wanted e (r.stateAt b)) :
          wanted e (r.stateAt c) := fun port => reply_later run later (known port)
      have witnesses (e : Edge) : ∃ b, time b ≤ time a+(n : ℝ≥0)*step ∧ wanted e (r.stateAt b) := by
        by_cases eligible : e ∈ outgoing G i (node (r.stateAt a) i)
        · have owner : G.source e = i := (Finset.mem_filter.mp eligible).2.1
          subst i
          by_cases child : (node (r.stateAt a) (G.target e)).parent = some e
          · have smaller := child_descendants_lt run a (show childLink G (r.stateAt a) (G.source e) (G.target e) from
                ⟨e,child,rfl⟩)
            change size (G.target e) < size (G.source e) at smaller
            rw [sizeI] at smaller
            obtain ⟨b,later,childTime,readyChild⟩ := ih _ smaller _ rfl
            have notRoot : G.target e ≠ root := by
              intro eq
              rw [eq,(rooted_joined run a).2.1] at child
              contradiction
            have kept := parent_persists run later child
            obtain ⟨j,result,t,hit,sendTime⟩ := positive_sent_by run live clock notRoot
              (G.source_reverse e) (positive _) kept readyChild
            obtain ⟨c,observed,answerTime⟩ := reply_stored_by run live clock (deliveries _) hit
            rw [G.target_reverse,G.reverse_reverse] at observed
            have reportedBy : time c ≤ time b+step := by
              simpa [step,add_assoc] using answerTime.trans (add_le_add_left sendTime (3*d.val))
            have cast : (↑(size (G.target e)+1) : ℝ≥0) ≤ ↑n := by exact_mod_cast Nat.succ_le_of_lt smaller
            have multiply : (↑(size (G.target e)+1) : ℝ≥0)*step ≤ (n : ℝ≥0)*step := by
              gcongr
            have within : time c ≤ time a+(↑(size (G.target e)+1) : ℝ≥0)*step := by
              rw [← add_cost]
              simpa [add_assoc] using reportedBy.trans (add_le_add_left childTime step)
            exact ⟨c,within.trans (add_le_add_right multiply (time a)),fun _ => observed⟩
          · exact ⟨a,le_self_add,fun _ => negatives e eligible child⟩
        · exact ⟨a,le_self_add,fun port => (eligible port).elim⟩
      obtain ⟨b,after,onTime,all⟩ :=
        bounded_cut clock wanted persists (anchor := a) le_self_add witnesses
      refine ⟨b,after,onTime,joined_later run after (everyone i),?_⟩
      intro e port
      rw [outgoing_stays run after (everyone i)] at port
      exact all e port
  obtain ⟨b,later,when,done⟩ := prove (size i) i rfl
  have bound : size i ≤ Fintype.card Node := Finset.card_le_univ _
  have cast : (size i : ℝ≥0) ≤ ↑(Fintype.card Node) := by exact_mod_cast bound
  have multiply : (size i : ℝ≥0)*step ≤ (Fintype.card Node : ℝ≥0)*step := by gcongr
  exact ⟨b,later,when.trans (add_le_add_right multiply (time a)),done⟩
```

#### root_timeUntil_linear

The report is unique, so its occurrence does not depend on the choice of admissible clock.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckRoundsTime.lean#L323)

```lean
/-- In the fixed fair execution the actual root completion is unique,
so the same bound applies to its worst admissible clock. -/
theorem root_timeUntil_linear (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    (domain : Nonempty (r.Clock fair bound)) {ell d : Duration}
    (search : ∀ e, bound (searchTask G root value input e) = some ell)
    (negative : ∀ e, bound (portTask G root value input e 1) = some ell)
    (positive : ∀ e, bound (portTask G root value input e 2) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    (output : bound (outputTask G root value input) = some ell)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ (j : r.EventOccurrence) (result : Nat) (t : Config Node Edge),
      r.events.get? j.val = some (.respond root result,t) ∧
      r.timeUntil fair bound domain j ≤
        ((((2*(Fintype.card Node : ℝ≥0)+2)*(ell.val+3*d.val)+ell.val) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨first⟩ := domain
  obtain ⟨j,result,t,hit,_,_⟩ :=
    root_reports_within_linear_time fair.1 live first.property search negative positive deliveries output connected
  let occurrence : r.EventOccurrence := ⟨j,by rw [hit]; rfl⟩
  refine ⟨occurrence,result,t,hit,?_⟩
  apply iSup_le
  intro clock
  obtain ⟨k,other,s,reported,due,_⟩ :=
    root_reports_within_linear_time fair.1 live clock.property search negative positive deliveries output connected
  have same := root_reports_once fair.1 reported hit
  apply ENNReal.coe_le_coe.mpr
  change clock.val (j+1) ≤ _
  rwa [same] at due
```

<a id="async-broadcast-election"></a>

## §15.3 · Election without diameter knowledge · Can a general network elect a leader without knowing its diameter?

Trace each root’s actual result through the fair product of independently tagged broadcasts.

#### fair_root_completes

Leaf-to-root induction closes the dependencies of positive answers. All nodes have received the payload when the root reports.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckProgress.lean#L253)

```lean
/-- A finite connected graph under weak fairness gives an actual root
completion whose aggregate is the largest original contribution. -/
theorem fair_root_completes (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ k result t, r.events.get? k = some (.respond root result,t) ∧
      (∀ i, (node (r.stateAt k) i).payload = some value ∧ input i ≤ result) ∧
      ∃ i, result = input i := by
  obtain ⟨k,rest,quiet⟩ := eventually_quiescent fair live
  have readyRoot := ready_at_quiescence fair live rest quiet connected root
  have complete : (node (r.stateAt k) root).completed = true := by
    cases done : (node (r.stateAt k) root).completed with
    | true => rfl
    | false =>
      exfalso
      apply disabled_locally quiet (.inl root) (.inr ())
      exact ⟨.respond root (aggregate G (input root) root (node (r.stateAt k) root)),
        {node (r.stateAt k) root with completed := true},⟨rfl,rfl⟩,
        rfl,rfl,running fair.1 live k root,done,readyRoot,rfl,rfl⟩
  obtain ⟨j,_,a,t,hit,completed⟩ := completion_occurrence fair.1 k root complete
  cases a with
  | respond i result =>
    have ident : i = root := completed
    subst i
    exact ⟨j,result,t,hit,root_report_maximum fair.1 connected hit⟩
  | send e packet =>
    cases packet with
    | search _ => exact completed.elim
    | answer response =>
      cases response with
      | nonChild => exact completed.elim
      | childComplete result =>
        have source : G.source e = root := completed
        have nonroot : G.source e ≠ root := (owner_step (fair.1.2 _ _ _ hit)).2.1
        exact (nonroot source).elim
  | receive | stop | internal | invoke => exact completed.elim
```

#### elects_unique_maximum

One broadcast instance per root runs over separately tagged logical FIFO streams. Only the root whose own identifier equals the returned maximum elects itself.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckElection.lean#L169)

```lean
/-- Running one rooted broadcast per process on separately tagged
logical FIFO streams elects exactly the maximum identifier. No node
uses the diameter or the size of the communication graph. -/
theorem elects_unique_maximum
    {ρ : Path (TaggedState Node Edge) (TaggedAction Node Edge)}
    (fair : ρ.IsFairExecution (electionTasks G uid)) (live : NoTaggedStops ρ)
    (connected : ∀ i j, Relation.ReflTransGen (Neighbor G) i j)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top) :
    ∃ k t, ρ.events.get? k = some ((top,.respond top (uid top)),t) ∧
      ∀ i j s a, ρ.events.get? j = some (a,s) → elects uid i a → i = top ∧ j = k := by
  have localFair (i : Node) := family_fair_execution_projection
    (instances_compatible G uid) (instanceTasks G uid) ρ fair i
  obtain ⟨q,m,s,said,_,⟨source,origin⟩⟩ := fair_root_completes
    (drop_fair G uid (localFair top)) (projected_no_stops G uid live top) (connected top)
  have localRun := (drop_fair G uid (localFair top)).1
  have lower := ((root_report_maximum localRun (connected top) said).1 top).2
  have valueEq : m = uid top := Nat.le_antisymm (origin.trans_le (maximum source)) lower
  rw [valueEq] at said
  obtain ⟨k,t,report⟩ := component_event G uid fair top said
  refine ⟨k,t,report,?_⟩
  intro i j u a seen chosen
  change a = (i,.respond i (uid i)) at chosen
  subst a
  have retain (h : Nat) (state : TaggedState Node Edge)
      (hit : ρ.events.get? h = some ((i,.respond i (uid i)),state)) :
      (dropTags (ρ.project (instanceAt G uid i) (fun s => s i))).events.get?
          (ρ.localCount (instanceAt G uid i) h) = some (.respond i (uid i),state i) := by
    exact (drop_event _).mpr ⟨i,(ρ.project_event_iff _ _ _ _ _).mpr
      ⟨h,state,hit,report_signature G uid fair hit,rfl,rfl⟩⟩
  have atI := retain j u seen
  have bound := ((root_report_maximum (drop_fair G uid (localFair i)).1 (connected i) atI).1 top).2
  have same : i = top := distinct (Nat.le_antisymm (maximum i) bound)
  subst i
  have eq := root_reports_once (drop_fair G uid (localFair top)).1 atI (retain k t report)
  have ranks (pos : Nat) (state : TaggedState Node Edge)
      (hit : ρ.events.get? pos = some ((top,.respond top (uid top)),state)) :
      (ρ.events.get? pos).any (fun e => signature (instanceAt G uid top) e.1) = true := by
    rw [hit]
    exact report_signature G uid fair hit
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j k with before | same | after
  · have strict : ρ.localCount (instanceAt G uid top) (j+1) ≤ ρ.localCount (instanceAt G uid top) k :=
      Word.rank_mono _ (Nat.succ_le_of_lt before)
    simp only [Path.localCount,Word.rank,ranks j u seen,ite_true] at strict eq
    omega
  · exact same
  · have strict : ρ.localCount (instanceAt G uid top) (k+1) ≤ ρ.localCount (instanceAt G uid top) j :=
      Word.rank_mono _ (Nat.succ_le_of_lt after)
    simp only [Path.localCount,Word.rank,ranks k t report,ite_true] at strict eq
    omega
```

<a id="async-bellman-ford"></a>

## §15.4 · Asynchronous shortest paths · Why do asynchronous distance estimates converge to the shortest distances?

Follow a queued estimate to its route witness, then use fair delivery to establish every stable edge inequality.

#### relax

Compare a received estimate plus the incoming weight with the stored value. Enqueue a strict improvement on each outgoing port except the immediate reverse.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordModel.lean#L47)

```lean
/-- Reception uses the advertised distance plus the incoming edge cost.
An actual improvement updates the parent and appends the new estimate to
each outgoing port other than the immediate reverse. -/
def relax (i : Node) (e : Edge) (advertised : ℝ≥0) (s : Local Edge) : Local Edge :=
  let candidate := advertised + w.cost e
  if s.stopped = false ∧ improves candidate s.distance then
    {s with
      distance := some candidate
      parent := some e
      pending := fun d => if G.source d = i ∧ d ≠ G.reverse e then s.pending d ++ [candidate] else s.pending d}
  else s
```

#### states_have_simple_costs

An update cannot revisit a node already holding a value at most that path prefix cost. The ghost witness records why.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordSimple.lean#L98)

```lean
theorem states_have_simple_costs (run : r.IsExecution (network G root w)) (k : Nat) :
    ∀ i, StoresEvidence G w root (r.stateAt k) i := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have start (i : Node) : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
      have fromRoot : Evidence G w root (r.stateAt 0) root 0 := by
        refine ⟨[],[(root,0)],.start,?_⟩
        intro v cost occur
        have same := List.mem_singleton.mp occur
        cases same
        exact ⟨0,le_rfl,by rw [start]; simp only [initial,ite_true]⟩
      intro i
      unfold StoresEvidence
      by_cases atRoot : i = root
      · subst i
        rw [start]
        refine ⟨?_,?_⟩
        · intro m stored
          have eq : 0 = m := Option.some.inj (by simpa only [initial,ite_true] using stored)
          subst m
          exact fromRoot
        · intro e m queued
          simp only [initial,true_and] at queued
          split at queued
          · have eq : m = 0 := List.mem_singleton.mp queued
            subst m
            exact fromRoot
          · contradiction
      · rw [start]
        refine ⟨?_,?_⟩
        · intro m held
          simp only [initial,atRoot,ite_false,reduceCtorEq] at held
        · intro e m queued
          simp [initial,atRoot] at queued
    | succ k =>
      intro i
      cases hit : r.events.get? k with
      | none => simpa [Path.stateAt,hit] using ih k (Nat.lt_succ_self _) i
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        have before := ih k (Nat.lt_succ_self _) i
        have lift {m : ℝ≥0} (old : Evidence G w root (r.stateAt k) i m) : Evidence G w root t i m := by
          have after := old.later run (Nat.le_succ k)
          rwa [Path.poststate hit] at after
        rw [Path.poststate hit]
        unfold StoresEvidence
        by_cases here : owner G a = i
        · subst i
          have taken := owner_step move
          cases a <;> simp only [owner,localStep] at taken before lift ⊢
          case invoke _ x => exact x.elim
          case internal _ x => exact x.elim
          case respond _ x => exact x.elim
          case stop =>
            rw [taken.2]
            exact ⟨fun m held => lift (before.1 m held),fun e m held => lift (before.2 e m held)⟩
          case send e m =>
            obtain ⟨_,_,tail,contents,post⟩ := taken
            rw [post]
            refine ⟨fun v held => lift (before.1 v held),?_⟩
            intro d v queued
            by_cases same : d = e
            · subst d
              have prior : v ∈ (node (r.stateAt k) (G.source e)).pending e := by
                rw [contents]
                exact List.mem_cons_of_mem _ (by simpa using queued)
              exact lift (before.2 e v prior)
            · exact lift (before.2 d v (by simpa [Function.update_of_ne same] using queued))
          case receive e m =>
            have state := taken.2
            simp only [relax] at state
            split at state
            · rename_i improved
              have shorter := improved.2
              obtain ⟨j,earlier,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
                (endpoints G root w) r e run hit
              have sendMove := owner_step (run.2 _ _ _ sent)
              obtain ⟨_,_,tail,eq,_⟩ := sendMove
              have inOld : m ∈ (node (r.stateAt j) (G.source e)).pending e := by
                change (node (r.stateAt j) (G.source e)).pending e = m::tail at eq
                rw [eq]
                exact List.mem_cons_self
              have prior := ((ih j (by omega) (G.source e)).2 e m inOld).later run earlier.le
              obtain ⟨edges,visits,path,fresh,knows⟩ := strict_extension prior shorter
              have estimate : (node t (G.target e)).distance = some (m+w.cost e) := by rw [state]
              have learn : Evidence G w root t (G.target e) (m+w.cost e) := by
                refine ⟨e::edges,(G.target e,m+w.cost e)::visits,.extend path fresh,?_⟩
                intro v cost here
                rcases List.mem_cons.mp here with same | retained
                · cases same
                  exact ⟨m+w.cost e,le_rfl,estimate⟩
                · obtain ⟨prior,le,havePrior⟩ := knows v cost retained
                  obtain ⟨new,smaller,saved⟩ := distance_persists run (Nat.le_succ k) havePrior
                  rw [Path.poststate hit] at saved
                  exact ⟨new,smaller.trans le,saved⟩
              refine ⟨?_,?_⟩
              · intro new held
                rw [estimate] at held
                exact Option.some.inj held ▸ learn
              · intro d new queued
                rw [state] at queued
                simp only at queued
                split at queued
                · rw [List.mem_append,List.mem_singleton] at queued
                  rcases queued with old | same
                  · exact lift (before.2 d new old)
                  · exact same.symm ▸ learn
                · exact lift (before.2 d new queued)
            · rw [state]
              exact ⟨fun m held => lift (before.1 m held),fun e m held => lift (before.2 e m held)⟩
        · rw [other_node move here]
          exact ⟨fun m held => lift (before.1 m held),fun e m held => lift (before.2 e m held)⟩
```

#### finite_candidate_values

Every accepted estimate is a sum along a vertex-simple path. Finite graph structure gives finitely many such sums even with real weights.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordSimple.lean#L224)

```lean
/-- A finite graph has a finite set of possible accepted distances,
even when individual link weights are arbitrary nonnegative reals. -/
theorem finite_candidate_values (G : Wiring Node Edge) (w : Weights G) :
    ∃ costs : Finset ℝ≥0, ∀ {root : Node} {r : Path (Config Node Edge) (Act Node Edge)},
      r.IsExecution (network G root w) → ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs := by
  classical
  let walkSet : Set (List Edge) := {xs | xs.length < Fintype.card Node}
  have finite : walkSet.Finite := List.finite_length_lt Edge (Fintype.card Node)
  let costs := finite.toFinset.image (fun xs => (xs.map w.cost).sum)
  refine ⟨costs,?_⟩
  intro root r run k i m known
  obtain ⟨edges,visits,witness,_⟩ := (states_have_simple_costs run k i).1 m known
  obtain ⟨length,distinct,value⟩ := witness.length_and_cost
  have card := distinct.length_le_card
  rw [List.length_map,length] at card
  exact Finset.mem_image.mpr ⟨edges,finite.mem_toFinset.mpr (show edges.length < Fintype.card Node by omega),value⟩
```

#### eventually_stable_distances

Each strict improvement removes the new value from the finite set of candidates strictly below the current estimate. The local ranks eventually attain their minima.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L50)

```lean
/-- With finitely many nodes and edges, each execution reaches a boundary
after which no local distance ever changes. This holds without fairness;
a separate argument must show that the stable values are optimal. -/
theorem eventually_stable_distances (run : r.IsExecution (network G root w)) :
    ∃ k, ∀ j ≥ k, ∀ i, (node (r.stateAt j) i).distance = (node (r.stateAt k) i).distance := by
  classical
  obtain ⟨costs,mem⟩ := finite_candidate_values G w
  let rank (i : Node) (k : ℕ) := (below costs (node (r.stateAt k) i).distance).card
  have minimum (i : Node) : ∃ n, ∃ j, rank i j = n := ⟨rank i 0,0,rfl⟩
  choose atMin attained using fun i => Nat.find_spec (minimum i)
  have stays (i : Node) (j : ℕ) (later : atMin i ≤ j) :
      (node (r.stateAt j) i).distance = (node (r.stateAt (atMin i)) i).distance := by
    by_contra change
    have strict := Finset.card_lt_card (below_ssubset costs change
      (fun _ => distance_persists run later) (fun m => mem run j i m))
    change rank i j < rank i (atMin i) at strict
    rw [attained i] at strict
    exact (not_lt_of_ge (Nat.find_min' (minimum i) ⟨j,rfl⟩)) strict
  let k := (Finset.univ : Finset Node).sup atMin
  refine ⟨k,?_⟩
  intro j later i
  have bound : atMin i ≤ k := Finset.le_sup (f := atMin) (Finset.mem_univ i)
  exact (stays i j (bound.trans later)).trans (stays i k bound).symm
```

#### pending_eventually_delivered

At a fixed port, weak fairness eventually sends each waiting packet and FIFO fairness supplies its real delivery.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDelivery.lean#L169)

```lean
/-- Every actual pending advertisement is sent and delivered on its port. -/
theorem pending_eventually_delivered (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {e : Edge} {a : Nat} {packet : ℝ≥0} (waiting : packet ∈ (node (r.stateAt a) (G.source e)).pending e) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e packet,t) := by
  obtain ⟨p,index⟩ := List.mem_iff_getElem?.mp waiting
  obtain ⟨j,later,t,send⟩ := pending_eventually_sent fair live (e := e) index
  obtain ⟨k,after,s,received,_⟩ := PointToPoint.network_send_eventually_received
    (endpoints G root w) (processTasks G root w) r e fair send
  exact ⟨k,later.trans after.le,s,received⟩
```

#### edge_relaxation

For the excluded reverse port, the earlier sender already stored a value at most what it advertised. On other ports the estimate was queued and delivered.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L113)

```lean
/-- An estimate eventually witnesses the outgoing edge inequality. -/
theorem edge_relaxation (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    (e : Edge) (k : Nat) {m : ℝ≥0} (known : (node (r.stateAt k) (G.source e)).distance = some m) :
    ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d := by
  obtain ⟨j,d,below,present,_⟩ := edge_relaxation_within (time := fun _ => 0) (delay := 0) fair.1 live
    (fun _ _ _ => le_rfl) (fun e k _ waiting => by
      obtain ⟨j,_,t,hit⟩ := pending_eventually_delivered fair live (e := e) (a := k) waiting
      exact ⟨j,t,hit,by simp⟩) e k known
  exact ⟨j,d,below,present⟩
```

#### fair_converges_to_shortest

On the stable suffix the edge inequalities make each finite estimate at most every rooted walk cost. A rooted walk realizes the estimate. Unreachable nodes keep their unknown value.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L149)

```lean
/-- In every weakly fair stop-free execution on a finite graph, all reachable
nodes eventually store the minimum cost of a rooted walk. Unreachable nodes
keep their unknown estimate, and later events preserve all these values. -/
theorem fair_converges_to_shortest (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ cut, ∀ j ≥ cut, ∀ i,
      ((node (r.stateAt j) i).distance = none ↔ ¬ ∃ c, WalkCost G w root i c) ∧
      ∀ d, (node (r.stateAt j) i).distance = some d →
        WalkCost G w root i d ∧ ∀ c, WalkCost G w root i c → d ≤ c := by
  obtain ⟨cut,stable⟩ := eventually_stable_distances fair.1
  refine ⟨cut,?_⟩
  intro j later i
  rw [stable j later i]
  constructor
  · constructor
    · rintro missing ⟨c,walk⟩
      obtain ⟨_,_,distance⟩ := stable_le_walk fair live stable walk
      rw [missing] at distance
      contradiction
    · intro unreachable
      cases distance : (node (r.stateAt cut) i).distance with
      | none => rfl
      | some d => exact (unreachable ⟨d,distance_has_walk fair.1 cut i distance⟩).elim
  · intro d distance
    refine ⟨distance_has_walk fair.1 cut i distance,?_⟩
    intro c walk
    obtain ⟨minimum,below,present⟩ := stable_le_walk fair live stable walk
    rw [distance] at present
    exact (Option.some.inj present).symm ▸ below
```

#### fair_converges_to_minimum_hops

Setting every link weight to one makes walk cost exactly the hop count, giving the asynchronous breadth-first distance property.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordBFS.lean#L39)

```lean
/-- Asynchronous unit-weight relaxation converges to the minimum hop count
on every root-reachable node, with a common stable boundary. -/
theorem fair_converges_to_minimum_hops
    (fair : r.IsFairExecution (tasks G root (unitWeights G))) (live : NoStops r) :
    ∃ cut, ∀ i, (∃ n, HopWalk G root i n) →
      ∃ shortest, HopWalk G root i shortest ∧
        (∀ n, HopWalk G root i n → shortest ≤ n) ∧
        ∀ j ≥ cut, (node (r.stateAt j) i).distance = some (shortest : ℝ≥0) := by
  obtain ⟨cut,correct⟩ := fair_converges_to_shortest fair live
  obtain ⟨stableCut,stable⟩ := eventually_stable_distances fair.1
  let bound := max cut stableCut
  refine ⟨bound,?_⟩
  rintro i ⟨n,path⟩
  have known := correct bound (le_max_left _ _) i
  cases value : (node (r.stateAt bound) i).distance with
  | none => exact (known.1.mp value ⟨_,path.unit_cost⟩).elim
  | some d =>
    obtain ⟨walk,least⟩ := known.2 d value
    obtain ⟨shortest,witness,eq⟩ := walk.hop_count
    refine ⟨shortest,witness,?_,?_⟩
    · intro n path
      have below := least _ path.unit_cost
      rw [eq] at below
      exact_mod_cast below
    · intro j later
      rw [stable j ((le_max_right cut stableCut).trans later) i, ← stable bound (le_max_right _ _) i, value, eq]
```

<a id="async-shortest-parents"></a>

## §15.4 · Shortest parent routes · Why can zero-weight edges not leave a cycle of final parent pointers?

Trace the stored pointer to its installing receipt and order the first occurrences of the final values.

#### parent_origin

The last value and its parent come from the same actual improving receive.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordParents.lean#L13)

```lean
/-- The stored incoming parent of a known nonroot estimate is justified by
the actual event that first installed that particular, strictly improved value. -/
theorem parent_origin (run : r.IsExecution (network G root w)) {i : Node} (notRoot : i ≠ root)
    (k : Nat) {distance : ℝ≥0} (held : (node (r.stateAt k) i).distance = some distance) :
    ∃ e, (node (r.stateAt k) i).parent = some e ∧ G.target e = i ∧
      ∃ n < k, ∃ advertised t, r.events.get? n = some (.receive e advertised,t) ∧
        advertised+w.cost e = distance ∧ (node t i).distance = some distance ∧
        improves distance (node (r.stateAt n) i).distance := by
  induction k generalizing distance with
  | zero =>
    have init : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
    rw [init] at held
    simp only [initial,notRoot] at held
    contradiction
  | succ k ih =>
    have carry {s : Config Node Edge} (sameParent : (node s i).parent = (node (r.stateAt k) i).parent)
        (prior : (node (r.stateAt k) i).distance = some distance) :
        ∃ e, (node s i).parent = some e ∧ G.target e = i ∧
          ∃ n < k+1, ∃ advertised t, r.events.get? n = some (.receive e advertised,t) ∧
            advertised+w.cost e = distance ∧ (node t i).distance = some distance ∧
            improves distance (node (r.stateAt n) i).distance := by
      obtain ⟨e,parent,target,n,earlier,value,t,hit,cost,post,strict⟩ := ih prior
      exact ⟨e,sameParent.trans parent,target,n,Nat.lt_succ_of_lt earlier,value,t,hit,cost,post,strict⟩
    cases hit : r.events.get? k with
    | none =>
      exact carry (by simp only [Path.stateAt,hit]) (by simpa only [Path.stateAt,hit] using held)
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit] at held ⊢
      have step := run.2 _ _ _ hit
      by_cases here : owner G a = i
      · subst i
        have change := owner_step step
        cases a with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop _ =>
          rw [change.2] at held
          exact carry (by rw [change.2]) held
        | send _ _ =>
          obtain ⟨_,_,tail,_,post⟩ := change
          rw [post] at held
          exact carry (by rw [post]) held
        | receive e m =>
          have post := change.2
          simp only [relax] at post
          split at post
          · rename_i better
            have equal : m+w.cost e = distance := Option.some.inj (by rw [post] at held; exact held)
            refine ⟨e,by rw [post],rfl,k,Nat.lt_succ_self _,m,t,hit,equal,held,?_⟩
            exact equal ▸ better.2
          · rw [post] at held
            exact carry (by rw [post]) held
      · have eq := other_node step here
        exact carry (by rw [eq]) (by rwa [eq] at held)
```

#### improves_excludes_prior

A node that previously held the candidate or any lower value cannot strictly improve to that candidate.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordParents.lean#L68)

```lean
/-- A strict update installing a known value could not have had the same
value anywhere earlier on that node's history. -/
theorem improves_excludes_prior (run : r.IsExecution (network G root w)) {i : Node}
    {k b : Nat} (earlier : b ≤ k) {m : ℝ≥0}
    (strict : improves m (node (r.stateAt k) i).distance) :
    (node (r.stateAt b) i).distance ≠ some m := by
  intro known
  obtain ⟨v,below,stored⟩ := distance_persists run earlier known
  rw [stored] at strict
  exact (not_lt_of_ge below) strict
```

#### fair_parents_are_tight_and_acyclic

For every final parent link, the source attained its final distance before the target did. That acquisition order handles zero-weight links.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordParents.lean#L88)

```lean
/-- At a common settled boundary each reachable nonroot has a cost-tight
parent that reached its own final distance strictly earlier. This rank
handles parent links of weight zero. -/
theorem fair_parents_are_tight_and_acyclic
    (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ cut, ∃ rank : Node → Nat, ∀ i, i ≠ root → ∀ distance,
      (node (r.stateAt cut) i).distance = some distance →
      ∃ e, (node (r.stateAt cut) i).parent = some e ∧ G.target e = i ∧
        rank (G.source e) < rank i ∧
        ∃ prior, (node (r.stateAt cut) (G.source e)).distance = some prior ∧
          prior+w.cost e = distance := by
  classical
  obtain ⟨cut,correct⟩ := fair_converges_to_shortest fair live
  have attained (i : Node) : ∃ k, (node (r.stateAt k) i).distance = (node (r.stateAt cut) i).distance :=
    ⟨cut,rfl⟩
  let rank (i : Node) : Nat := Nat.find (attained i)
  refine ⟨cut,rank,?_⟩
  intro i notRoot d held
  obtain ⟨e,parent,target,n,earlier,m,t,received,cost,post,strict⟩ := parent_origin fair.1 notRoot cut held
  obtain ⟨j,before,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root w) r e fair.1 received
  obtain ⟨_,_,tail,head,_⟩ := owner_step (fair.1.2 _ _ _ sent)
  have waits : m ∈ (node (r.stateAt j) (G.source e)).pending e := by
    change (node (r.stateAt j) (G.source e)).pending e = m::tail at head
    rw [head]
    exact List.mem_cons_self
  obtain ⟨_,visits,path,knows⟩ := (states_have_simple_costs fair.1 j (G.source e)).2 e m waits
  obtain ⟨seen,seen_le,pre⟩ := knows _ _ (finalVisit path)
  obtain ⟨final,final_le,finalStored⟩ := distance_persists fair.1 (before.trans earlier).le pre
  have srcWalk := distance_has_walk fair.1 cut (G.source e) finalStored
  have extended : WalkCost G w root i (final+w.cost e) :=
    target ▸ WalkCost.extend (e := e) srcWalk
  have optimal := ((correct cut le_rfl i).2 d held).2 _ extended
  have same : final = m := by
    refine le_antisymm (final_le.trans seen_le) ?_
    rw [← cost] at optimal
    exact le_of_add_le_add_right optimal
  have seenEq : seen = m := le_antisymm seen_le (same ▸ final_le)
  have srcAcquired : rank (G.source e) ≤ j := by
    apply Nat.find_min'
    rw [pre,finalStored,same,seenEq]
  have childAcquired : n < rank i := by
    apply Nat.lt_of_not_ge
    intro bad
    have preExisting := (Nat.find_spec (attained i)).trans held
    exact improves_excludes_prior fair.1 bad strict preExisting
  exact ⟨e,parent,target,(srcAcquired.trans before.le).trans_lt childAcquired,final,finalStored,same ▸ cost⟩
```

#### fair_shortest_parent_routes

Each parent link is cost-tight. Descending along the acquisition order reaches the root.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordParents.lean#L146)

```lean
/-- The stored parents themselves realize the shortest known routes,
including in graphs with zero-weight edges. -/
theorem fair_shortest_parent_routes
    (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ cut, ∀ i c, (node (r.stateAt cut) i).distance = some c →
      ParentRoute G w root (r.stateAt cut) i c := by
  obtain ⟨cut,rank,tight⟩ := fair_parents_are_tight_and_acyclic fair live
  refine ⟨cut,?_⟩
  intro i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    intro c known
    by_cases atRoot : i = root
    · subst i
      have equal : 0 = c := Option.some.inj ((root_distance_zero fair.1 cut).symm.trans known)
      subst c
      exact .root
    · obtain ⟨e,parent,target,less,prior,old,cost⟩ := tight i atRoot c known
      have route := ih (G.source e) less prior old
      have actual : (node (r.stateAt cut) (G.target e)).parent = some e := target.symm ▸ parent
      exact cost ▸ target ▸ ParentRoute.extend route actual
```

<a id="async-shortest-cost"></a>

## §15.4 · Counting sends · How many actual messages can the relaxation send?

Charge each packet to a finite budget at its outgoing port.

#### port_credit_step

Per port, add its pending queue length to the number of candidate values below the current estimate. On an improvement the estimate rank pays for an appended advertisement.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L95)

```lean
private theorem port_credit_step (costs : Finset ℝ≥0) {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t)
    (covered : ∀ i m, (node t i).distance = some m → m ∈ costs) (e : Edge) :
    portCredit costs (node t (G.source e)) e + sentOn e a ≤ portCredit costs (node s (G.source e)) e := by
  by_cases same : owner G a = G.source e
  · rw [← same]
    have localMove := owner_step move
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop i =>
      rw [localMove.2]
      simp [portCredit,sentOn]
    | send d m =>
      obtain ⟨_,_,tail,queued,post⟩ := localMove
      rw [post]
      by_cases samePort : d = e
      · subst d
        simp only [portCredit,sentOn,Function.update_self,queued,List.length_cons,Nat.add_assoc]
        exact le_rfl
      · simp [portCredit,sentOn,samePort,Function.update_of_ne (Ne.symm samePort)]
    | receive d m =>
      have post := localMove.2
      simp only [relax] at post
      split at post
      · rename_i update
        have installed : (node t (G.target d)).distance = some (m+w.cost d) := by
          simp only [owner] at post
          rw [post]
        have smaller : (below costs (some (m+w.cost d))).card <
            (below costs (node s (G.target d)).distance).card := by
          apply Finset.card_lt_card
          refine below_ssubset costs ?_ (fun b prior => ?_) (fun b equal => ?_)
          · intro eq
            have lt := update.2
            change improves (m+w.cost d) (node s (G.target d)).distance at lt
            rw [← eq] at lt
            exact (lt_irrefl (m+w.cost d)) lt
          · have lt := update.2
            change improves (m+w.cost d) (node s (G.target d)).distance at lt
            rw [prior] at lt
            exact ⟨m+w.cost d,(show m+w.cost d < b from lt).le,rfl⟩
          · exact covered _ _ (installed.trans equal)
        simp only [owner] at post
        simp only [sentOn,Nat.add_zero,portCredit,owner,post]
        change (below costs (some (m+w.cost d))).card +
          (if G.source e = G.target d ∧ e ≠ G.reverse d then
            (node s (G.target d)).pending e ++ [m+w.cost d]
          else (node s (G.target d)).pending e).length ≤
          (below costs (node s (G.target d)).distance).card + ((node s (G.target d)).pending e).length
        by_cases adds : G.source e = G.target d ∧ e ≠ G.reverse d
        · rw [ite_eq_left adds,List.length_append,List.length_singleton]
          omega
        · rw [ite_eq_right adds]
          omega
      · rw [post]
        simp [sentOn]
  · rw [other_node move same]
    have none : sentOn e a = 0 := by
      cases a <;> simp [sentOn]
      rename_i d m
      intro eq
      subst d
      exact same rfl
    rw [none,Nat.add_zero]
```

#### sends_le_candidate_budget

Summing the port potentials bounds the number of sends on any initialized prefix by the directed link count times the number of candidate estimates.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L239)

```lean
/-- Count real sends using a finite cover of all local estimates, without
fairness or restrictions on which events in the initialized prefix occur. -/
theorem sends_le_candidate_budget (run : r.IsExecution (network G root w)) (costs : Finset ℝ≥0)
    (covered : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge * costs.card := by
  have countPlus : PointToPoint.sendCount r k + work G costs (r.stateAt k) ≤ work G costs (r.stateAt 0) := by
    induction k with
    | zero => simp [PointToPoint.sendCount]
    | succ k ih =>
      cases hit : r.events.get? k with
      | none => simpa [Path.stateAt,PointToPoint.sendCount,Word.count_succ,hit] using ih
      | some event =>
        obtain ⟨a,t⟩ := event
        have point := budget_step costs (run.2 _ _ _ hit) (by simpa only [Path.poststate hit] using covered (k+1))
        rw [sum_sentOn] at point
        rw [Path.poststate hit]
        cases a <;> simp [PointToPoint.sendCount,Word.count_succ,hit,charge] at ih point ⊢ <;> omega
  refine (Nat.le_add_right ..).trans (countPlus.trans ?_)
  unfold work
  calc
    _ ≤ ∑ _ : Edge, costs.card := by
      apply Finset.sum_le_sum
      intro e _
      exact initial_port_credit_le run costs covered e
    _ = _ := by simp
```

#### unit_weight_sends_le

With unit weights all accepted distances are hop counts in the finite range from zero through one less than the node count.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L294)

```lean
/-- Finite hop counts give at most one accepted estimate per hop count per
source. This counts actual sends on every initialized prefix. -/
theorem unit_weight_sends_le (run : r.IsExecution (network G root w))
    (unit : ∀ e, w.cost e = 1) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge * Fintype.card Node := by
  obtain ⟨costs,card,cover⟩ := unit_weight_candidate_cover G w unit
  simpa only [card] using sends_le_candidate_budget run costs (cover run) k
```

<a id="async-weighted-exponential"></a>

## §15.4 · Exponential weighted message cost · How can one FIFO carry exponentially many weighted updates?

Deliver each old value along the more expensive route first, then improve it using the detour. Compose the real transitions and retain them in a fair run.

#### forward_once

An actual send followed by its receive traverses the port and returns the transit FIFO to empty.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordConcreteSteps.lean#L88)

```lean
/-- Forward one waiting advertisement with an empty channel using a
consecutive pair of actual send and receive transitions. -/
theorem forward_once (s : Config Node Edge) (e : Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (active : (node s (G.source e)).stopped = false)
    (queued : (node s (G.source e)).pending e = m::tail)
    (empty : inTransit s e = []) :
    let middle := afterSend G s e m tail
    let finish := afterReceive G w middle e m []
    (network G root w).step s (.send e m) middle ∧
      (network G root w).step middle (.receive e m) finish ∧
      inTransit finish e = [] := by
  dsimp only
  refine ⟨real_send_step s e active queued,real_receive_step _ e ?_,?_⟩
  · simp [inTransit,afterSend,empty]
  · simp [inTransit,afterReceive]
```

#### send_pending_list

Each send pops the next pending advertisement and puts it on the physical link.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordConcreteSteps.lean#L104)

```lean
/-- A waiting output list can all be sent without delivering the channel.
The resulting FIFO holds those actual advertisements in the same order. -/
theorem send_pending_list (s : Config Node Edge) (e : Edge) (packets : List ℝ≥0)
    (active : (node s (G.source e)).stopped = false)
    (queued : (node s (G.source e)).pending e = packets) :
    ∃ t, Execution (network G root w) s (packets.map (fun m => .send e m)) t ∧
      inTransit t e = inTransit s e ++ packets := by
  induction packets generalizing s with
  | nil => exact ⟨s,.nil s,(List.append_nil _).symm⟩
  | cons m tail ih =>
    let next := afterSend G s e m tail
    have step : (network G root w).step s (.send e m) next := real_send_step s e active queued
    have nextLocal : node next (G.source e) =
        {node s (G.source e) with pending := Function.update (node s (G.source e)).pending e tail} := by
      simp [next,node,afterSend]
    have still : (node next (G.source e)).stopped = false := by rw [nextLocal]; exact active
    have remaining : (node next (G.source e)).pending e = tail := by
      rw [nextLocal]
      exact Function.update_self _ _ _
    obtain ⟨t,done,channel⟩ := ih next still remaining
    have added : inTransit next e = inTransit s e ++ [m] := by simp [next,afterSend,inTransit]
    exact ⟨t,.cons step done,by rw [channel,added,List.append_assoc]; rfl⟩
```

#### transfer_execution

The legal fragment contains the send and its receive, in order.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTransfer.lean#L16)

```lean
theorem transfer_execution (s : Config Node Edge) (e : Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (active : (node s (G.source e)).stopped = false)
    (waiting : (node s (G.source e)).pending e = m::tail)
    (empty : inTransit s e = []) :
    Execution (network G root w) s [.send e m,.receive e m] (transfer G w s e m tail) := by
  obtain ⟨send,recv,_⟩ := forward_once (root := root) (w := w) s e active waiting empty
  exact .cons send (.cons recv (.nil _))
```

#### one_input

The direct receipt installs the more expensive value. Both detour links have zero cost, so the two-hop receipt then installs the cheaper value.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordFork.lean#L52)

```lean
/-- Each input value crosses the expensive route immediately and then
the cheaper route through the relay. The two actual improvements are
appended on the destination's forward ports. -/
theorem one_input (f : Fork G) (s : Config Node Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (costPositive : 0 < w.cost f.direct) (enterZero : w.cost f.enter = 0) (exitZero : w.cost f.exit = 0)
    (ready : f.ready s (m::tail))
    (acceptDest : improves (m+w.cost f.direct) (node s f.dest).distance)
    (acceptRelay : improves m (node s f.relay).distance) :
    ∃ t, Execution (network G root w) s (f.actions m) t ∧ f.ready t tail ∧
      (node t f.dest).distance = some m ∧ (node t f.relay).distance = some m ∧
      (∀ d, f.outputs d → (node t f.dest).pending d =
        (node s f.dest).pending d ++ [m+w.cost f.direct,m]) ∧
      ∀ i, i ≠ f.front → i ≠ f.relay → i ≠ f.dest → node t i = node s i := by
  let first := transfer G w s f.direct m tail
  let second := transfer G w first f.enter m tail
  let finish := transfer G w second f.exit m []
  have startFirst : Execution (network G root w) s [.send f.direct m,.receive f.direct m] first :=
    transfer_execution s f.direct (ready.1 _) ready.2.2.1 (ready.2.1 _)
  have firstFront := transfer_source (w := w) s f.direct m tail f.front_dest
  have firstRelay : node first f.relay = node s f.relay :=
    transfer_other s f.direct m tail (Ne.symm f.front_relay) f.relay_dest
  have firstDest := transfer_improves s f.direct m tail f.front_dest (ready.1 _) acceptDest
  have firstActive := transfer_active (w := w) s f.direct m tail ready.1
  have firstEmpty := transfer_empty (w := w) s f.direct m tail ready.2.1
  have enterWaiting : (node first (G.source f.enter)).pending f.enter = m::tail := by
    rw [f.from_enter,firstFront]
    change Function.update (node s f.front).pending f.direct tail f.enter = m::tail
    rw [Function.update_of_ne (Ne.symm f.distinct_branches),ready.2.2.2.1]
  have startSecond : Execution (network G root w) first [.send f.enter m,.receive f.enter m] second :=
    transfer_execution first f.enter (firstActive _) enterWaiting (firstEmpty _)
  have enterApart : G.source f.enter ≠ G.target f.enter := by
    rw [f.from_enter]
    exact f.front_relay
  have secondFront := transfer_source (w := w) first f.enter m tail enterApart
  rw [f.from_enter] at secondFront
  have secondDest : node second f.dest = node first f.dest :=
    transfer_other first f.enter m tail (by rw [f.from_enter]; exact Ne.symm f.front_dest) (Ne.symm f.relay_dest)
  have secondRelay := transfer_improves first f.enter m tail enterApart (firstActive _)
    (by rw [enterZero,add_zero,firstRelay]; exact acceptRelay)
  have secondActive := transfer_active (w := w) first f.enter m tail firstActive
  have secondEmpty := transfer_empty (w := w) first f.enter m tail firstEmpty
  have exitWaiting : (node second (G.source f.exit)).pending f.exit = [m] := by
    calc
      _ = (node second f.relay).pending f.exit := by rw [f.from_exit]
      _ = (node first f.relay).pending f.exit ++ [m+w.cost f.enter] :=
        secondRelay.2 _ f.from_exit f.exit_forward
      _ = _ := by rw [firstRelay,ready.2.2.2.2,enterZero,add_zero]; rfl
  have startThird : Execution (network G root w) second [.send f.exit m,.receive f.exit m] finish :=
    transfer_execution second f.exit (secondActive _) exitWaiting (secondEmpty _)
  have exitApart : G.source f.exit ≠ G.target f.exit := by
    rw [f.from_exit,f.to_exit]
    exact f.relay_dest
  have finishFront : node finish f.front = node second f.front :=
    transfer_other second f.exit m [] (by rw [f.from_exit]; exact f.front_relay)
      (by rw [f.to_exit]; exact f.front_dest)
  have finishRelay := transfer_source (w := w) second f.exit m [] exitApart
  rw [f.from_exit] at finishRelay
  have finishDest := transfer_improves second f.exit m [] exitApart (secondActive _) (by
    rw [f.to_exit,secondDest,firstDest.1,exitZero,add_zero]
    exact lt_add_of_pos_right m costPositive)
  rw [f.to_exit] at finishDest
  have finishDistance : (node finish f.dest).distance = some m := by
    simpa only [exitZero,add_zero] using finishDest.1
  refine ⟨finish,?_,?_,finishDistance,?_,?_,?_⟩
  · exact concatenate (concatenate startFirst startSecond) startThird
  · refine ⟨transfer_active (w := w) second f.exit m [] secondActive,transfer_empty (w := w) second f.exit m [] secondEmpty,?_,?_,?_⟩
    · rw [finishFront,secondFront,firstFront]
      change Function.update (Function.update (node s f.front).pending f.direct tail) f.enter tail f.direct = tail
      rw [Function.update_of_ne f.distinct_branches,Function.update_self]
    · rw [finishFront,secondFront]
      exact Function.update_self _ _ _
    · rw [finishRelay]
      exact Function.update_self _ _ _
  · rw [finishRelay]
    exact (by simpa only [enterZero,add_zero] using secondRelay.1)
  · intro d output
    rw [finishDest.2 d output.1 output.2.2,
      secondDest,firstDest.2 d output.1 output.2.1,exitZero,add_zero,List.append_assoc]
    rfl
  · intro i firstOther middleOther destOther
    rw [transfer_other second f.exit m [] (by rwa [f.from_exit]) (by rwa [f.to_exit]),
      transfer_other first f.enter m tail (by rwa [f.from_enter]) middleOther,
      transfer_other s f.direct m tail firstOther destOther]
```

#### whole_layer

Apply the six real actions to each waiting advertisement, in FIFO order. Output ports get the corresponding decreasing estimates.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordFork.lean#L136)

```lean
/-- Run the six real actions for each input in order, preserving the
untouched vertices and the emptied physical channels. -/
theorem whole_layer (f : Fork G) (s : Config Node Edge) (packets : List ℝ≥0)
    (positive : 0 < w.cost f.direct) (entryZero : w.cost f.enter = 0) (exitZero : w.cost f.exit = 0)
    (ready : f.ready s packets)
    (gaps : packets.Pairwise (fun earlier later => later+w.cost f.direct < earlier))
    (initialDest : ∀ m ∈ packets, improves (m+w.cost f.direct) (node s f.dest).distance)
    (initialRelay : ∀ m ∈ packets, improves m (node s f.relay).distance) :
    ∃ t, Execution (network G root w) s (packets.flatMap f.actions) t ∧ f.ready t [] ∧
      (∀ d, f.outputs d → (node t f.dest).pending d =
        (node s f.dest).pending d ++ packets.flatMap (fun m => [m+w.cost f.direct,m])) ∧
      ∀ i, i ≠ f.front → i ≠ f.relay → i ≠ f.dest → node t i = node s i := by
  induction packets generalizing s with
  | nil =>
    exact ⟨s,.nil _,ready,fun _ _ => (List.append_nil _).symm,fun _ _ _ _ => rfl⟩
  | cons head tail ih =>
    have sep := List.pairwise_cons.mp gaps
    obtain ⟨middle,one,remaining,newDest,newRelay,appended,untouched⟩ :=
      f.one_input s positive entryZero exitZero ready
        (initialDest head List.mem_cons_self) (initialRelay head List.mem_cons_self)
    obtain ⟨finish,rest,done,out,other⟩ := ih middle remaining sep.2
      (fun m here => by rw [newDest]; exact sep.1 m here)
      (fun m here => by rw [newRelay]; exact lt_of_le_of_lt le_self_add (sep.1 m here))
    refine ⟨finish,concatenate one rest,done,?_,?_⟩
    · intro d isOutput
      rw [out d isOutput,appended d isOutput,List.append_assoc,List.flatMap_cons]
    · intro i front relay dest
      exact (other i front relay dest).trans (untouched i front relay dest)
```

#### vertex_card

There are k+1 primary vertices, k relay vertices and a sink.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondModel.lean#L47)

```lean
theorem vertex_card (depth : Nat) : Fintype.card (Vertex depth) = 2*depth+2 := by
  simp only [Vertex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega
```

#### expand_values

A layer halves the gap between values and doubles the number of entries.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondValues.lean#L17)

```lean
theorem expand_values (weight n : Nat) :
    expand weight (values (2*weight) n) = values weight (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [values,expand,List.flatMap_cons,List.cons_append,List.nil_append]
    change (n*(2*weight)+weight) :: n*(2*weight) :: expand weight (values (2*weight) n) =
      (2*n+1)*weight :: (2*n)*weight :: values weight (2*n)
    rw [ih,show n*(2*weight) = (2*n)*weight by ring,show (2*n)*weight+weight = (2*n+1)*weight by ring]
```

#### one_layer_doubles

Spacing twice the direct link weight makes every new candidate strictly cheaper than the preceding one.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondValues.lean#L50)

```lean
/-- A single layer doubles the number of distinct decreasing candidates
when the previous spacing is twice the direct-edge weight. -/
theorem one_layer_doubles (weight n : Nat) (positive : 0 < weight) :
    (expand weight (values (2*weight) n)).length = 2*n ∧
      (expand weight (values (2*weight) n)).Pairwise (· > ·) := by
  rw [expand_values]
  exact ⟨values_length _ _,values_strict _ _ positive⟩
```

#### packets_next

The concrete layer weight equals half the spacing of the preceding frontier’s values.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondSchedule.lean#L59)

```lean
private theorem packets_next {depth : Nat} (i : Fin depth) :
    (packets depth i.val).flatMap (fun m => [m+(weights depth).cost (direct i),m]) =
      packets depth (i.val+1) := by
  have exponent : depth-i.val = depth-1-i.val+1 := by omega
  have nextExponent : depth-(i.val+1) = depth-1-i.val := by omega
  change List.flatMap (fun (m : ℝ≥0) => [m+(weights depth).cost (direct i),m])
      (List.map (fun n : Nat => (n : ℝ≥0)) (values (2^(depth-i.val)) (2^i.val))) =
    List.map (fun n : Nat => (n : ℝ≥0)) (values (2^(depth-(i.val+1))) (2^(i.val+1)))
  rw [nextExponent,exponent,pow_succ',pow_succ' 2 i.val]
  have mapExpand := congrArg (List.map (fun n : Nat => (n : ℝ≥0)))
    (expand_values (2^(depth-1-i.val)) (2^i.val))
  rw [expand,List.map_flatMap] at mapExpand
  rw [List.flatMap_map]
  simpa only [weights,direct,List.map_cons,List.map_nil,Nat.cast_add,Function.comp_apply] using mapExpand
```

#### next_boundary

The layer traverses only its two frontier nodes and one relay. Newly reached frontier ports hold the doubled list.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondSchedule.lean#L103)

```lean
private theorem next_boundary {depth : Nat} (i : Fin depth) {s : Config (Vertex depth) (Edge depth)}
    (previous : Boundary depth i.castSucc s) :
    ∃ t actions, Execution (network (wiring depth) (root depth) (weights depth)) s actions t ∧
      noStopActions actions ∧ Boundary depth i.succ t := by
  let f := fork i
  let A := network (wiring depth) (root depth) (weights depth)
  have relayFresh := previous.freshRelay i le_rfl
  have destFresh := previous.freshFront i.succ (Nat.lt_succ_self _)
  have relayUnknown : (node s f.relay).distance = none := by
    change (node s (.inr (.inl i))).distance = none
    rw [relayFresh]
    simp only [initial,root,reduceCtorEq,ite_false]
  have destNonroot := nonroot_front i.succ (Nat.zero_lt_succ _)
  have destUnknown : (node s f.dest).distance = none := by
    change (node s (.inl i.succ)).distance = none
    rw [destFresh]
    simp only [initial,destNonroot,ite_false]
  have setup : f.ready s (packets depth i.val) := by
    refine ⟨previous.live,previous.empty,previous.advertised _ rfl rfl,
      previous.advertised _ rfl rfl,?_⟩
    change (node s (.inr (.inl i))).pending (exit i) = []
    rw [relayFresh]
    simp only [initial,root,reduceCtorEq,false_and,ite_false]
  have enterZero : (weights depth).cost f.enter = 0 := rfl
  have exitZero : (weights depth).cost f.exit = 0 := rfl
  have pos : 0 < (weights depth).cost f.direct := by
    change 0 < ((2^(depth-1-i.val) : Nat) : ℝ≥0)
    exact_mod_cast (show 0 < (2 : Nat)^(depth-1-i.val) by positivity)
  obtain ⟨t,run,ready,out,other⟩ :=
    f.whole_layer (root := root depth) s (packets depth i.val) pos enterZero exitZero setup
      (packets_gap i) (fun _ _ => by rw [destUnknown]; trivial)
      (fun _ _ => by rw [relayUnknown]; trivial)
  refine ⟨t,_,run,?_,⟨ready.1,ready.2.1,?_,?_,?_⟩⟩
  · intro a member
    obtain ⟨m,_,one⟩ := List.mem_flatMap.mp member
    simp [Fork.actions] at one
  · intro d forward fromDest
    have outPort : f.outputs d := by
      refine ⟨fromDest,?_,?_⟩
      all_goals
        intro eq
        have hit := congrArg Prod.snd eq
        rw [forward] at hit
        contradiction
    have before : (node s (.inl i.succ)).pending d = [] := by
      rw [destFresh]
      simp only [initial,destNonroot,false_and,ite_false]
    calc
      _ = (node s f.dest).pending d ++ (packets depth i.val).flatMap
          (fun m => [m+(weights depth).cost f.direct,m]) := out d outPort
      _ = _ := by
        change (node s (.inl i.succ)).pending d ++ (packets depth i.val).flatMap
          (fun m => [m+(weights depth).cost (direct i),m]) = _
        rw [before,List.nil_append,packets_next i]
        rfl
  · intro j later
    change i.val+1 < j.val at later
    have diffFront : (Sum.inl j : Vertex depth) ≠ f.front := by
      intro eq
      have val := congrArg Fin.val (Sum.inl.inj eq)
      change j.val = i.val at val
      omega
    have diffDest : (Sum.inl j : Vertex depth) ≠ f.dest := by
      intro eq
      have val := congrArg Fin.val (Sum.inl.inj eq)
      change j.val = i.val+1 at val
      omega
    exact (other _ diffFront (by intro eq; cases eq) diffDest).trans (previous.freshFront j (show i.val < j.val by omega))
  · intro j later
    change i.val+1 ≤ j.val at later
    have diffRelay : (Sum.inr (.inl j) : Vertex depth) ≠ f.relay := by
      intro eq
      have same := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj eq))
      omega
    exact (other _ (by intro eq; cases eq) diffRelay (by intro eq; cases eq)).trans
      (previous.freshRelay j (show i.val ≤ j.val by omega))
```

#### walk_layers

Start with the root’s initial zero and induct on the number of completed layers.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondSchedule.lean#L180)

```lean
private theorem walk_layers (depth : Nat) :
    ∀ i (within : i ≤ depth), ∃ s actions,
      Execution (network (wiring depth) (root depth) (weights depth)) (beginning depth) actions s ∧
      noStopActions actions ∧ Boundary depth ⟨i,by omega⟩ s := by
  intro i
  induction i with
  | zero =>
    intro within
    refine ⟨beginning depth,[],.nil _,by intro; simp,⟨fun _ => rfl,fun _ => rfl,?_,fun _ _ => rfl,fun _ _ => rfl⟩⟩
    intro d _ forward
    change (initial (wiring depth) (root depth) (.inl ⟨0,by omega⟩)).pending d = _
    rw [show (packets depth 0) = [0] by simp [packets,values]]
    simp [initial,root,forward]
  | succ i ih =>
    intro within
    obtain ⟨s,before,run,quiet,ready⟩ := ih (by omega)
    let k : Fin depth := ⟨i,by omega⟩
    obtain ⟨t,actions,advance,advanceQuiet,done⟩ := next_boundary (i := k) ready
    exact ⟨t,before++actions,concatenate run advance,fun v hit => (List.mem_append.mp hit).elim (quiet v) (advanceQuiet v),done⟩
```

#### exponential_fifo_prefix

The final physical FIFO contains exactly 2^k packets sent by its source. There is no stop in the prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondSchedule.lean#L204)

```lean
/-- A legal stop-free initialized execution of the actual network places
exponentially many advertisements on the final physical FIFO. -/
theorem exponential_fifo_prefix (depth : Nat) :
    ∃ s t actions,
      (network (wiring depth) (root depth) (weights depth)).initial s ∧
      Execution (network (wiring depth) (root depth) (weights depth)) s actions t ∧
      (∀ i, .stop i ∉ actions) ∧
      (inTransit t (finalPort depth)).length = 2^depth ∧
      2^depth ≤ (actions.filter isSend).length := by
  obtain ⟨s,prior,run,quiet,ready⟩ := walk_layers depth depth le_rfl
  have enqueued := ready.advertised (finalPort depth) rfl (final_port_ends depth).1
  let values := packets depth depth
  obtain ⟨t,send,channel⟩ := send_pending_list (root := root depth) (w := weights depth)
    s (finalPort depth) values (ready.live _) enqueued
  refine ⟨beginning depth,t,_,starts depth,concatenate run send,?_,?_,?_⟩
  · intro i hit
    rcases List.mem_append.mp hit with before | after
    · exact quiet i before
    · obtain ⟨_,_,conflict⟩ := List.mem_map.mp after
      cases conflict
  · rw [channel,ready.empty,List.nil_append]
    simp [values,packets,values_length]

  · have sentCount : ((values.map fun m => (.send (finalPort depth) m : Act (Vertex depth) (Edge depth))).filter isSend).length =
        2^depth := by
      have all : (values.map fun m => (.send (finalPort depth) m : Act (Vertex depth) (Edge depth))).all isSend = true := by simp [isSend]
      rw [List.filter_eq_self.mpr (List.all_eq_true.mp all),List.length_map]
      simp [values,packets,values_length]
    rw [List.filter_append,List.length_append,sentCount]
    exact Nat.le_add_left _ _
```

#### exponential_sends_in_fair_execution

Fair extension supplies a suffix with no input events and preserves the original prefix. The same cutoff witnesses the one-link and total send lower bounds.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondFair.lean#L55)

```lean
/-- The finite witness extends with no additional inputs. The final directed
link has already sent at least two to the power of the number of diamonds. -/
theorem exponential_sends_in_fair_execution (depth : Nat) :
    ∃ (r : Path (Config (Vertex depth) (Edge depth)) (Act (Vertex depth) (Edge depth))), ∃ k,
      r.IsFairExecution (tasks (wiring depth) (root depth) (weights depth)) ∧ NoStops r ∧
      2^depth ≤ (PointToPoint.linkSent r (finalPort depth) k).length ∧
      2^depth ≤ PointToPoint.sendCount r k := by
  obtain ⟨s,t,actions,init,run,quiet,full,sendCount⟩ := exponential_fifo_prefix depth
  obtain ⟨xs,labels,legal,last⟩ := run.exists_path
  obtain ⟨suffix,r,join,noInputs⟩ := fair_execution_extension
    (tasks (wiring depth) (root depth) (weights depth)) (r := Path.ofList s xs) ⟨init,legal⟩ rfl
  have suffixNoStops := no_input_no_stop depth noInputs
  have runNoStops : NoStops r := by
    intro j i u hit
    rw [join.path_eq] at hit
    change (Word.prepend xs suffix.events).get? j = some (.stop i,u) at hit
    by_cases before : j < xs.length
    · rw [Word.prepend_get?_lt _ _ before] at hit
      exact quiet i (labels ▸ List.mem_map.mpr
        ⟨(.stop i,u),List.mem_iff_getElem?.mpr ⟨j,hit⟩,rfl⟩)
    · rw [show j = xs.length+(j-xs.length) by omega,Word.prepend_get?_add] at hit
      exact suffixNoStops _ i u hit
  have boundary : r.stateAt xs.length = t := join.boundary.trans (join.suffix_start.trans last)
  have balance := PointToPoint.link_queue_balance (endpoints (wiring depth) (root depth) (weights depth))
      r (finalPort depth) join.execution.1 xs.length
  rw [boundary] at balance
  have length := congrArg List.length balance
  rw [List.length_append] at length
  change _ + (inTransit t (finalPort depth)).length = _ at length
  rw [full] at length
  have preserved : PointToPoint.sendCount r xs.length = (actions.filter isSend).length := by
    rw [join.path_eq,← labels]
    simp only [PointToPoint.sendCount,Path.join,count_prepended,← List.countP_eq_length_filter,List.countP_map]
    congr 1
    funext pair
    obtain ⟨a,_⟩ := pair
    cases a <;> rfl
  exact ⟨r,xs.length,join.execution,runNoStops,by omega,preserved.symm ▸ sendCount⟩
```

<a id="async-diamond-elapsed"></a>

## §15.4 · Exponential elapsed time · Can the exponential queue also force exponential elapsed time?

Choose a legal priority suffix and assign the full delivery deadline only to the last FIFO’s receipts.

#### finite_stop_free_event_bound

Actual channel balance charges each receive to an earlier send. A uniform send budget bounds the number of events.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordQuiescence.lean#L107)

```lean
/-- A uniform bound on the length of every actual initialized finite
execution that does not contain a stop input. -/
theorem finite_stop_free_event_bound (G : Wiring Node Edge) (root : Node) (w : Weights G) :
    ∃ cap, ∀ s t actions, (network G root w).initial s →
      Execution (network G root w) s actions t → (∀ i, .stop i ∉ actions) → actions.length ≤ cap := by
  obtain ⟨costs,cover⟩ := finite_candidate_values G w
  refine ⟨2*(Fintype.card Edge*costs.card),?_⟩
  intro s t labels initial finite stopFree
  obtain ⟨events,values,legal,_⟩ := finite.exists_path
  let r := Path.ofList s events
  have run : r.IsExecution (network G root w) := ⟨initial,legal⟩
  have quiet : NoStops r := by
    intro k i t hit
    change events[k]? = some (.stop i,t) at hit
    exact stopFree i (values ▸ List.mem_map.mpr ⟨(.stop i,t),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩)
  have all (n : Nat) (inside : n ≤ events.length) : actualEvents r n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have present : (r.events.get? n).isSome = true := by
        change (events[n]?).isSome = true
        rw [List.getElem?_eq_getElem (by omega : n < events.length)]; rfl
      change actualEvents r n + (if (r.events.get? n).isSome then 1 else 0) = n+1
      rw [ih (by omega),present]
      rfl
  have balance := event_balance run quiet events.length
  have budget := sends_le_candidate_budget run costs (fun n i m => cover run n i m) events.length
  have len : labels.length = events.length := by rw [← values,List.length_map]
  rw [len,← all _ le_rfl]
  omega
```

#### eventually_quiescent

A stop-free run has finitely many events. Fairness leaves every task disabled at the last boundary.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordQuiescence.lean#L163)

```lean
theorem eventually_quiescent (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ c, ¬ (tasks G root w).Enabled c (r.stateAt k) := by
  obtain ⟨k,done⟩ := eventually_no_events fair.1 live
  have constant (j : Nat) (later : k ≤ j) : r.stateAt j = r.stateAt k := by
    induction later with
    | refl => rfl
    | @step n le ih => simp [Path.stateAt,done n le,ih]
  refine ⟨k,done,?_⟩
  intro c enabled
  rcases fair.2 c with progress | off
  · obtain ⟨j,later,a,t,hit,_⟩ := progress k
    rw [done j later] at hit
    contradiction
  · obtain ⟨j,later,disabled⟩ := off k
    exact disabled ((constant j later).symm ▸ enabled)
```

#### preferred_continuation

Serve any enabled class other than the designated delivery class first. The remaining event budget falls at every step.

[Lean source](../DistributedAlgorithms/IOA/FinitePrioritySchedule.lean#L39)

```lean
/-- A uniform length bound on controlled executions guarantees a checked
finite preferred continuation from any initialized controlled prefix. -/
theorem preferred_continuation (P : TaskPartition A) (delayed : P.Task) (cap : Nat)
    (bound : ∀ {s t as}, A.initial s → Execution A s as t →
      (∀ a ∈ as, LocallyControlled A a) → as.length ≤ cap)
    {s t : S} {labels : List Act} (initial : A.initial s)
    (initialRun : Execution A s labels t) (controlled : ∀ a ∈ labels, LocallyControlled A a) :
    ∃ events u, PreferredSuffix P delayed t events u := by
  classical
  have extend (fuel : Nat) : ∀ {u as}, Execution A s as u →
      (∀ a ∈ as, LocallyControlled A a) → as.length+fuel=cap →
      ∃ events endState, PreferredSuffix P delayed u events endState := by
    induction fuel with
    | zero =>
      intro u as run clean full
      refine ⟨[],u,.done ?_⟩
      intro c active
      obtain ⟨a,v,member,move⟩ := active
      obtain ⟨next,safe⟩ := append_controlled run clean move (P.controlled member)
      have still := bound initial next safe
      rw [List.length_append,List.length_singleton] at still
      omega
    | succ fuel ih =>
      intro u as run clean room
      by_cases enabled : ∃ c, P.Enabled c u
      · obtain ⟨a,v,preferred,move⟩ := preferred_enabled P delayed u enabled
        have ctl : LocallyControlled A a := (P.covers a).mpr preferred.1
        obtain ⟨next,safe⟩ := append_controlled run clean move ctl
        have eq : (as++[a]).length+fuel=cap := by simp only [List.length_append,List.length_singleton]; omega
        obtain ⟨tail,endState,suffix⟩ := ih next safe eq
        exact ⟨(a,v)::tail,endState,.step preferred move suffix⟩
      · exact ⟨[],u,.done (fun c on => enabled ⟨c,on⟩)⟩
  exact extend (cap-labels.length) initialRun controlled (by have h := bound initial initialRun controlled; omega)
```

#### delayed_clock_admissible

Before an event that advances time, other tasks are disabled. An enabled delayed task waits for at most one increment.

[Lean source](../DistributedAlgorithms/IOA/FinitePriorityClock.lean#L65)

```lean
/-- A finite path with all faster classes disabled before each delayed event
admits a clock with the prescribed gap between all successive delayed events. -/
theorem delayed_clock_admissible (delayed : P.Task) (start finish : Nat) (gap : ℝ≥0)
    (bound : P.Task → Option Duration)
    (cap : ∀ d, bound delayed = some d → gap ≤ d.val)
    (ended : ∀ j ≥ finish, r.events.get? j = none)
    (disabled : ∀ c, ¬ P.Enabled c (r.stateAt finish))
    (priority : ∀ j a s, start ≤ j → r.events.get? j = some (a,s) → P.member delayed a →
      ∀ c, c ≠ delayed → ¬ P.Enabled c (r.stateAt j)) :
    r.Admissible P bound (delayedClock r P delayed start gap) := by
  classical
  let tick := delayTick r P delayed start
  change r.Admissible P bound (fun k => (Word.rank tick k : ℝ≥0)*gap)
  constructor
  · simp [Word.rank]
  · intro i j h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Word.rank_mono tick h) zero_le
  · intro infinite
    have arrives := infinite finish
    simp [ended finish le_rfl] at arrives
  · intro c n duration bounded on
    obtain ⟨j,after,hit,first,enabled⟩ := first_terminal_close on (disabled c) ended
    have noTick (k : Nat) (lo : n ≤ k) (hi : k < j) : tick k = false := by
      by_contra yes
      have ticking : tick k = true := Bool.eq_true_of_not_eq_false yes
      obtain ⟨past,a,s,event,member⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ticking
      by_cases same : c = delayed
      · subst c
        exact first k lo hi ⟨a,s,event,Or.inl member⟩
      · exact priority k a s past event member c same (enabled k lo hi.le)
    have stableRank : Word.rank tick j = Word.rank tick n := by
      have stays (k : Nat) (lo : n ≤ k) (hi : k ≤ j) : Word.rank tick k = Word.rank tick n := by
        induction lo with
        | refl => rfl
        | @step k earlier ih =>
          simp only [Word.rank,noTick k earlier (by omega),Bool.false_eq_true,ite_false,Nat.add_zero]
          exact ih (by omega)
      exact stays j after le_rfl
    refine ⟨j,after,hit,?_⟩
    by_cases same : c = delayed
    · subst c
      cases ticking : tick j with
      | false => simp [Word.rank,ticking,stableRank]
      | true =>
        rw [Word.rank,ticking,stableRank]
        simp only [ite_true,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact add_le_add_right (cap duration bounded) _
    · have off : tick j = false := by
        by_contra no
        have ticking : tick j = true := Bool.eq_true_of_not_eq_false no
        obtain ⟨past,a,s,event,member⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ticking
        exact priority j a s past event member c same (enabled j after le_rfl)
      simp [Word.rank,off,stableRank]
```

#### delayed_clock_finite

Count the chosen delivery events in the actual suffix and multiply by their service deadline.

[Lean source](../DistributedAlgorithms/IOA/FinitePriorityClock.lean#L119)

```lean
/-- The terminal timestamp is exactly the delayed-task count in the suffix
times the duration of each delay. -/
theorem delayed_clock_finite (P : TaskPartition A) (delayed : P.Task) (gap : ℝ≥0)
    (s : S) (warmup rest : List (Act × S)) :
    delayedClock (Path.ofList s (warmup++rest)) P delayed warmup.length gap (warmup.length+rest.length) =
      ((rest.countP (fun pair => @decide (P.member delayed pair.1) (Classical.propDecidable _))) : ℝ≥0)*gap := by
  classical
  let full := Path.ofList s (warmup++rest)
  let shift := delayTick full P delayed warmup.length
  let keep : Act × S → Option Unit := fun pair =>
    if @decide (P.member delayed pair.1) (Classical.propDecidable _) then some () else none
  have prior (k : Nat) (le : k ≤ warmup.length) : Word.rank shift k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have no : shift k = false := by
        change @decide (_ ∧ _) (Classical.propDecidable _) = false
        apply @decide_eq_false _ (Classical.propDecidable _)
        exact fun yes => (Nat.not_le_of_lt (by omega : k < warmup.length)) yes.1
      simp [Word.rank,no,ih (by omega)]
  have after (j : Nat) : shift (warmup.length+j) = (((Word.ofList rest).get? j).bind keep).isSome := by
    have event : full.events.get? (warmup.length+j) = (Word.ofList rest).get? j := by
      change (warmup++rest)[warmup.length+j]? = rest[j]?
      simpa using List.getElem?_append_right (l₁ := warmup) (l₂ := rest) (i := warmup.length+j) (by omega)
    unfold shift delayTick
    rw [event]
    cases h : (Word.ofList rest).get? j with
    | none => simp
    | some pair =>
      obtain ⟨a,t⟩ := pair
      by_cases member : P.member delayed a
      · simp [keep,member]
      · simp [keep,member]
  have shifted (k : Nat) : Word.rank shift (warmup.length+k) = (Word.ofList rest).count keep k := by
    induction k with
    | zero => simpa using prior _ le_rfl
    | succ k ih =>
      rw [Nat.add_succ,Word.rank,ih,after,Word.count_succ]
  have finiteCount (xs : List (Act × S)) :
      (Word.ofList xs).count keep xs.length =
        xs.countP (fun pair => @decide (P.member delayed pair.1) (Classical.propDecidable _)) := by
    induction xs with
    | nil => rfl
    | cons pair xs ih =>
      rw [List.length_cons,Word.ofList_cons,Word.count_cons,ih,List.countP_cons]
      simp [keep]
  change (Word.rank shift (warmup.length+rest.length) : ℝ≥0)*gap = _
  rw [shifted,finiteCount]
```

#### exponential_elapsed_lower_bound

Drain the accumulated sink FIFO with one delivery deadline of elapsed time per receipt, preserving fairness and every task cap.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDiamondClock.lean#L106)

```lean
/-- A fair stop-free execution on the diamond chain admits a task clock
whose final time is at least one whole delivery cap per original sink packet.
The finite prefix and all other service can take zero elapsed time. -/
theorem exponential_elapsed_lower_bound (depth : Nat) (localCap duration : Duration) :
    ∃ r : Path (Config (Vertex depth) (Edge depth)) (Act (Vertex depth) (Edge depth)),
      ∃ finish, r.IsFairExecution (partition depth) ∧ NoStops r ∧
        (∀ j ≥ finish, r.events.get? j = none) ∧
        (∀ c, ¬ (partition depth).Enabled c (r.stateAt finish)) ∧
        ∃ time : Nat → ℝ≥0, r.Admissible (partition depth) (deadlines depth localCap duration) time ∧
          (2^depth : Nat) * duration.val ≤ time finish := by
  classical
  obtain ⟨s,t,labels,initial,physical,stopFree,queueLength,_⟩ := exponential_fifo_prefix depth
  obtain ⟨cap,bounded⟩ := finite_stop_free_event_bound (wiring depth) (root depth) (weights depth)
  have localBound {u v actions} (init : (model depth).initial u)
      (run : Execution (model depth) u actions v)
      (clean : ∀ a ∈ actions, LocallyControlled (model depth) a) : actions.length ≤ cap := by
    refine bounded _ _ _ init run ?_
    intro i hit
    obtain ⟨job,belongs⟩ := ((partition depth).covers _).mp (clean _ hit)
    exact member_stop_false job i belongs
  obtain ⟨rest,terminal,suffix⟩ := preferred_continuation (partition depth) (delivery depth) cap
    localBound initial physical (controlled_labels stopFree)
  obtain ⟨warmup,labelEq,legal,last⟩ := physical.exists_path
  let before := Path.ofList s warmup
  let after := Path.ofList t rest
  let r := Path.ofList s (warmup++rest)
  let finish := warmup.length+rest.length
  have joined : before.join warmup after = r :=
    congrArg (Path.mk s) (Word.prepend_ofList warmup rest)
  have lasts : after.start = before.stateAt warmup.length := last.symm
  have endState : r.stateAt finish = terminal := by
    rw [← joined]
    exact (Path.join_state_add before after rfl lasts rest.length).trans suffix.terminal.1
  have ended (j : Nat) (later : finish ≤ j) : r.events.get? j = none := by
    change (warmup++rest)[j]? = none
    apply List.getElem?_eq_none
    simpa only [List.length_append] using later
  have terminalDisabled (c : (partition depth).Task) : ¬ (partition depth).Enabled c (r.stateAt finish) := by
    rw [endState]
    exact suffix.terminal.2 c
  have run : r.IsExecution (model depth) := by
    rw [← joined]
    exact ⟨initial,Path.join_legal legal rfl lasts suffix.legal⟩
  have stay (j : Nat) (later : finish ≤ j) : r.stateAt j = r.stateAt finish := by
    induction later with
    | refl => rfl
    | @step k earlier ih => simp [Path.stateAt,ended k earlier,ih]
  have fair : r.IsFairExecution (partition depth) := by
    refine ⟨run,fun c => Or.inr ?_⟩
    intro j
    refine ⟨max j finish,le_max_left _ _,?_⟩
    change ¬ (partition depth).Enabled c (r.stateAt (max j finish))
    rw [stay _ (le_max_right _ _)]
    exact terminalDisabled c
  have suffixEvent {j : Nat} {a : Act (Vertex depth) (Edge depth)} {u}
      (later : warmup.length ≤ j) (hit : r.events.get? j = some (a,u)) :
      after.events.get? (j-warmup.length) = some (a,u) := by
    rw [← joined] at hit
    change (Word.prepend warmup after.events).get? j = some (a,u) at hit
    rw [show j = warmup.length+(j-warmup.length) by omega,Word.prepend_get?_add] at hit
    exact hit
  have stopFreeRun : NoStops r := by
    intro k i u hit
    by_cases early : k < warmup.length
    · rw [← joined] at hit
      change (Word.prepend warmup after.events).get? k = _ at hit
      rw [Word.prepend_get?_lt _ _ early] at hit
      exact stopFree i (labelEq ▸ List.mem_map.mpr
        ⟨(.stop i,u),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩)
    · have preferred := suffix.transit_members _ _ _ (suffixEvent (by omega) hit)
      obtain ⟨job,member⟩ := preferred.1
      exact member_stop_false job i member
  have priority (j : Nat) (a : Act (Vertex depth) (Edge depth)) (u : Config (Vertex depth) (Edge depth))
      (later : warmup.length ≤ j) (hit : r.events.get? j = some (a,u))
      (low : (partition depth).member (delivery depth) a) :
      ∀ job, job ≠ delivery depth → ¬ (partition depth).Enabled job (r.stateAt j) := by
    have suffixStep := suffix.transit_members _ _ _ (suffixEvent later hit)
    have align : r.stateAt j = after.stateAt (j-warmup.length) := by
      rw [← joined]
      calc
        _ = (before.join warmup after).stateAt (warmup.length+(j-warmup.length)) := by congr 1; omega
        _ = _ := Path.join_state_add before after rfl lasts _
    rw [align]
    exact suffixStep.2 low
  exact ⟨r,finish,fair,stopFreeRun,ended,terminalDisabled,
    Path.delayedClock r (partition depth) (delivery depth) warmup.length duration.val,
    Path.delayed_clock_admissible (delivery depth) warmup.length finish duration.val
      (deadlines depth localCap duration) (by
        intro d eq
        change some duration = some d at eq
        cases eq
        exact le_rfl) ended terminalDisabled priority,
    by
      rw [Path.delayed_clock_finite (partition depth) (delivery depth) duration.val s warmup rest]
      have count := delivery_count suffix
      rw [queueLength,quiescent_final_empty (suffix.terminal.2 (delivery depth)),List.length_nil,Nat.add_zero] at count
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) zero_le⟩
```

<a id="async-shortest-upper-time"></a>

## §15.4 · Shortest-distance deadlines · How soon are all distances correct with explicit task caps?

Bound each directed port’s backlog, propagate the estimates along a shortest witness, and combine the finite deadlines.

#### pending_sent_by

Until the first send closes the task, its head remains pending and the stop-free sender stays active. Induct on the number of earlier entries.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDelivery.lean#L224)

```lean
/-- An advertisement already in the local FIFO is sent within one task
deadline per preceding entry, including the advertisement itself. -/
theorem pending_sent_by (run : r.IsExecution (network G root w)) (live : NoStops r)
    (clock : r.Admissible (tasks G root w) bound time) (e : Edge) {ell : Duration}
    (cap : bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (ahead : List ℝ≥0) {start : Nat} {m : ℝ≥0} {tail : List ℝ≥0}
    (queued : (node (r.stateAt start) (G.source e)).pending e = ahead++m::tail) :
    ∃ j ≥ start, ∃ t, r.events.get? j = some (.send e m,t) ∧
      time (j+1) ≤ time start+(↑(ahead.length+1) : ℝ≥0)*ell.val := by
  induction ahead generalizing start tail with
  | nil =>
    obtain ⟨j,later,t,_,hit,due,_⟩ := first_send_by run live clock e cap queued
    exact ⟨j,later,t,hit,by simpa using due⟩
  | cons first rest ih =>
    have head : (node (r.stateAt start) (G.source e)).pending e = first::(rest++m::tail) := queued
    obtain ⟨j,later,t,extra,hit,due,remaining⟩ := first_send_by run live clock e cap head
    have still : (node (r.stateAt (j+1)) (G.source e)).pending e = rest++m::(tail++extra) := by
      rw [Path.poststate hit,remaining,List.append_assoc]
      rfl
    obtain ⟨k,after,u,send,deadline⟩ := ih still
    have sum : time (k+1) ≤ time start+(↑(rest.length+1) : ℝ≥0)*ell.val+ell.val := by
      have next := add_le_add_left due ((↑(rest.length+1) : ℝ≥0)*ell.val)
      exact deadline.trans (by simpa [add_assoc,add_comm,add_left_comm] using next)
    exact ⟨k,by omega,u,send,by
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using sum⟩
```

#### sendCountOn_add_pending_le

For one directed port, its actual sends and its still-pending advertisements share the candidate budget.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L213)

```lean
/-- On each port, the actual sends and the local pending queue share a
single candidate budget, without a fairness assumption. -/
theorem sendCountOn_add_pending_le (run : r.IsExecution (network G root w)) (costs : Finset ℝ≥0)
    (covered : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs) (e : Edge) (k : Nat) :
    sendCountOn r e k + ((node (r.stateAt k) (G.source e)).pending e).length ≤ costs.card := by
  have balance : sendCountOn r e k + portCredit costs (node (r.stateAt k) (G.source e)) e ≤
      portCredit costs (node (r.stateAt 0) (G.source e)) e := by
    induction k with
    | zero => simp [sendCountOn]
    | succ k ih =>
      cases hit : r.events.get? k with
      | none => simpa [Path.stateAt,sendCountOn,Word.count_succ,hit] using ih
      | some event =>
        obtain ⟨a,t⟩ := event
        have step := port_credit_step costs (run.2 _ _ _ hit) (by simpa only [Path.poststate hit] using covered (k+1)) e
        have count : sendCountOn r e (k+1) = sendCountOn r e k+sentOn e a := by
          cases a with
          | send d m =>
            by_cases same : d = e <;> simp [sendCountOn,Word.count_succ,hit,sentOn,same]
          | _ => simp [sendCountOn,Word.count_succ,hit,sentOn]
        rw [Path.poststate hit,count]
        omega
  have cap := initial_port_credit_le run costs covered e
  unfold portCredit at balance cap
  omega
```

#### port_buffers_le

The transit FIFO contains at most that port’s actual sends. Adding the pending advertisements stays within the same candidate budget.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L46)

```lean
/-- The local pending list and the physical FIFO together fit in the
per-port budget. In particular, neither part needs a factor for total edges. -/
theorem port_buffers_le (run : r.IsExecution (network G root w)) (costs : Finset ℝ≥0)
    (cover : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs)
    (e : Edge) (k : Nat) :
    (inTransit (r.stateAt k) e).length + ((node (r.stateAt k) (G.source e)).pending e).length ≤ costs.card :=
  (Nat.add_le_add_right (inTransit_length_le_sendCountOn run e k) _).trans
    (sendCountOn_add_pending_le run costs cover e k)
```

#### queued_delivery_by

Head delivery remains enabled while the packet waits. Bound each preceding head by its own deadline.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimedTransit.lean#L114)

```lean
/-- A waiting advertisement on a channel of bounded length is delivered
within one head deadline per occupied position. -/
theorem queued_delivery_by (run : r.IsExecution (network G root w))
    (clock : r.Admissible (tasks G root w) bound time) (e : Edge) {d : Duration}
    (deadline : bound (deliveryTask G root w e) = some d)
    {a : Nat} {m : ℝ≥0} (queued : m ∈ inTransit (r.stateAt a) e)
    (capacity : Nat) (bounded : (inTransit (r.stateAt a) e).length ≤ capacity) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e m,t) ∧
      time (k+1) ≤ time a+(↑capacity : ℝ≥0)*d.val := by
  obtain ⟨before,after,position⟩ := List.append_of_mem queued
  obtain ⟨k,later,t,hit,due⟩ := queued_delivery_by_aux run clock e deadline before position
  rw [position,List.length_append,List.length_cons] at bounded
  have units : before.length + 1 ≤ capacity := by omega
  have scaled : (↑(before.length+1) : ℝ≥0)*d.val ≤ (↑capacity : ℝ≥0)*d.val := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast units
  exact ⟨k,later,t,hit,due.trans (add_le_add_right scaled (time a))⟩
```

#### pending_delivered_within

The actual send occurs within C local deadlines. The matching value is in the transit FIFO at that boundary and arrives within C head-delivery deadlines.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L58)

```lean
/-- Any already pending item is delivered by the actual send and channel
deadlines. The bound counts at most one candidate budget on each queue. -/
theorem pending_delivered_within (run : r.IsExecution (network G root w)) (live : NoStops r)
    (clock : r.Admissible (tasks G root w) bound time) (costs : Finset ℝ≥0)
    (cover : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs)
    {ell d : Duration} (e : Edge)
    (sendCap : bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (receiveCap : bound (deliveryTask G root w e) = some d)
    (k : Nat) {m : ℝ≥0} (waiting : m ∈ (node (r.stateAt k) (G.source e)).pending e) :
    ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧
      time (j+1) ≤ time k+(↑costs.card : ℝ≥0)*(ell.val+d.val) := by
  obtain ⟨ahead,tail,queued⟩ := List.append_of_mem waiting
  obtain ⟨i,later,s,sent,sendDue⟩ := pending_sent_by run live clock e sendCap ahead queued
  have before := port_buffers_le run costs cover e k
  rw [queued,List.length_append,List.length_cons] at before
  have slots : ahead.length+1 ≤ costs.card := by omega
  have sendBudget : time (i+1) ≤ time k+(↑costs.card : ℝ≥0)*ell.val := by
    refine sendDue.trans (add_le_add_right ?_ (time k))
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast slots
  have channel : m ∈ inTransit (r.stateAt (i+1)) e := by
    rw [Path.poststate sent,sent_appends (run.2 _ _ _ sent)]
    simp
  have after := port_buffers_le run costs cover e (i+1)
  obtain ⟨j,_,t,received,due⟩ := queued_delivery_by run clock e receiveCap channel costs.card
    (le_trans (Nat.le_add_right ..) after)
  refine ⟨j,t,received,due.trans ?_⟩
  rw [mul_add,← add_assoc]
  exact add_le_add_left sendBudget _
```

#### queued_neighbor_by

The actual receiver already has an equal or smaller estimate, or accepts the newly arrived one.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L31)

```lean
private theorem queued_neighbor_by (run : r.IsExecution (network G root w)) (live : NoStops r)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay)
    (e : Edge) (k : Nat) {m : ℝ≥0} (waiting : m ∈ (node (r.stateAt k) (G.source e)).pending e) :
    ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d ∧ time j ≤ time k+delay := by
  obtain ⟨j,t,received,due⟩ := service e k m waiting
  obtain ⟨d,below,present⟩ := local_relaxation G w (owner_step (run.2 _ _ _ received))
    (running run live j (G.target e))
  exact ⟨j+1,d,below,by rwa [Path.poststate received],due⟩
```

#### edge_relaxation_within

An installed value is queued on the outgoing edges, except its reverse arrival edge. On that edge the earlier sender already had a sufficient estimate.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L41)

```lean
/-- The outgoing relaxation inherits a measured service deadline. When the
outgoing port is the reverse of the incoming advertisement, the earlier
sender's distance already supplies the required estimate. -/
theorem edge_relaxation_within (run : r.IsExecution (network G root w)) (live : NoStops r)
    (mono : Monotone time)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay)
    (e : Edge) (k : Nat) {m : ℝ≥0} (known : (node (r.stateAt k) (G.source e)).distance = some m) :
    ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d ∧ time j ≤ time k+delay := by
  induction k generalizing m with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = initial G root (G.source e) := run.1 (.inl (G.source e))
    rw [init] at known
    by_cases rootHere : G.source e = root
    · have zero : 0 = m := Option.some.inj (by simpa only [initial,rootHere,ite_true] using known)
      subst m
      apply queued_neighbor_by run live service e 0
      rw [init]
      simp [initial,rootHere]
    · simp only [initial,rootHere,ite_false] at known
      contradiction
  | succ k ih =>
    have advance : ∀ {m : ℝ≥0}, (node (r.stateAt k) (G.source e)).distance = some m →
        ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d ∧
          time j ≤ time (k+1)+delay := by
      intro m retained
      obtain ⟨j,d,below,present,due⟩ := ih retained
      exact ⟨j,d,below,present,past_deadline mono (Nat.le_succ k) due⟩
    cases hit : r.events.get? k with
    | none => exact advance (by simpa only [Path.stateAt,hit] using known)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at known
      by_cases here : owner G a = G.source e
      · rw [← here] at known
        have localMove := owner_step move
        cases a with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop i => exact (live k i t hit).elim
        | send d value =>
          obtain ⟨_,_,_,_,post⟩ := localMove
          rw [post] at known
          exact advance (by rw [← here]; exact known)
        | receive d value =>
          have post := localMove.2
          simp only [relax] at post
          split at post
          · have updated : value+w.cost d = m := Option.some.inj (by rw [post] at known; exact known)
            subst m
            by_cases reverse : e = G.reverse d
            · obtain ⟨j,earlier,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
                (endpoints G root w) r d run hit
              obtain ⟨_,_,tail,head,_⟩ := owner_step (run.2 _ _ _ sent)
              have wasQueued : value ∈ (node (r.stateAt j) (G.source d)).pending d := by
                change (node (r.stateAt j) (G.source d)).pending d = value::tail at head
                rw [head]
                exact List.mem_cons_self
              obtain ⟨old,below,prior⟩ := queued_distance run wasQueued
              rw [reverse,G.target_reverse]
              exact ⟨j,old,below.trans (le_self_add.trans le_self_add),prior,
                (mono (by omega : j ≤ k+1)).trans le_self_add⟩
            · apply queued_neighbor_by run live service e (k+1)
              rw [Path.poststate hit,← here,post]
              have sourceHere : G.source e = G.target d := here.symm
              simp [sourceHere,owner,reverse]
          · rw [post] at known
            exact advance (by rwa [← here])
      · exact advance (by rwa [other_node move here] at known)
```

#### simple_walk_cost_by

Each edge of a simple weighted witness costs at most one transport interval.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimedWalk.lean#L15)

```lean
/-- Along a simple weighted witness, the actual endpoint learns a value
at most the path cost within one transport deadline per edge. -/
theorem simple_walk_cost_by (run : r.IsExecution (network G root w)) (live : NoStops r)
    (mono : Monotone time) (origin : time 0 = 0)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay)
    {i : Node} {c : ℝ≥0} {edges visits} (walk : SimpleCost G w root i c edges visits) :
    ∃ j, ∃ d ≤ c, (node (r.stateAt j) i).distance = some d ∧ time j ≤ (↑edges.length : ℝ≥0)*delay := by
  induction walk with
  | start => exact ⟨0,0,le_rfl,root_distance_zero run 0,by simp [origin]⟩
  | @extend e m edges visits prior fresh ih =>
    obtain ⟨j,d,below,held,timed⟩ := ih
    obtain ⟨k,c,cheaper,present,due⟩ := edge_relaxation_within run live mono service e j held
    refine ⟨k,c,cheaper.trans (add_le_add_left below _),present,?_⟩
    exact due.trans (by
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using add_le_add_left timed delay)
```

#### shortest_distances_by_hop_budget

Use a simple-path witness for each optimal estimate and take the maximum finite cutoff. Monotonicity and optimality then preserve all distances.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimedWalk.lean#L43)

```lean
/-- Every reachable endpoint learns an exact shortest distance by a common
boundary. This is a bound on the stored distances, with no notification task. -/
theorem shortest_distances_by_hop_budget (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    (mono : Monotone time) (origin : time 0 = 0)
    (hopLimit : Nat)
    (fits : ∀ i m edges visits, SimpleCost G w root i m edges visits →
      (∀ c, WalkCost G w root i c → m ≤ c) → edges.length ≤ hopLimit)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay) :
    ∃ cut, time cut ≤ (↑hopLimit : ℝ≥0)*delay ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i := by
  classical
  obtain ⟨anchor,correct⟩ := fair_converges_to_shortest fair live
  have each (i : Node) :
      ∃ k, time k ≤ (↑hopLimit : ℝ≥0)*delay ∧
        ∀ j ≥ k, DistancesCorrect G root w (r.stateAt j) i := by
    cases status : (node (r.stateAt anchor) i).distance with
    | none =>
      have noWalk := ((correct anchor le_rfl i).1.mp status)
      refine ⟨0,by simp [origin],?_⟩
      intro j _
      have unknown : (node (r.stateAt j) i).distance = none := by
        cases seen : (node (r.stateAt j) i).distance with
        | none => rfl
        | some d => exact (noWalk ⟨d,distance_has_walk fair.1 j i seen⟩).elim
      refine ⟨⟨fun _ => noWalk,fun _ => unknown⟩,?_⟩
      intro d seen
      rw [unknown] at seen
      contradiction
    | some m =>
      obtain ⟨reachable,optimal⟩ := (correct anchor le_rfl i).2 m status
      obtain ⟨edges,visits,path,_⟩ := (states_have_simple_costs fair.1 anchor i).1 m status
      have hops := fits i m edges visits path optimal
      obtain ⟨k,d,below,held,due⟩ := simple_walk_cost_by fair.1 live mono origin service path
      have deadline : (↑edges.length : ℝ≥0)*delay ≤ (↑hopLimit : ℝ≥0)*delay := by
        apply mul_le_mul_of_nonneg_right _ zero_le
        exact_mod_cast hops
      refine ⟨k,due.trans deadline,?_⟩
      intro j later
      obtain ⟨v,smaller,present⟩ := distance_persists fair.1 later held
      have exactVal : v = m :=
        le_antisymm (smaller.trans below) (optimal v (distance_has_walk fair.1 j i present))
      rw [exactVal] at present
      refine ⟨⟨fun none => by rw [present] at none; contradiction,
        fun noWalk => (noWalk ⟨m,reachable⟩).elim⟩,?_⟩
      intro d known
      have equal : d = m := Option.some.inj (known.symm.trans present)
      subst d
      exact ⟨reachable,optimal⟩
  choose cutoff deadlines guarantee using each
  let cut := (Finset.univ : Finset Node).sup cutoff
  have occurs : (Finset.univ : Finset Node).Nonempty := ⟨root,Finset.mem_univ _⟩
  obtain ⟨i,_,chosen⟩ := (Finset.univ : Finset Node).exists_mem_eq_sup occurs cutoff
  refine ⟨cut,?_ ,?_⟩
  · have eq : cut = cutoff i := chosen
    rw [eq]
    exact deadlines i
  · intro j later i
    have prior : cutoff i ≤ cut := Finset.le_sup (f := cutoff) (Finset.mem_univ i)
    exact guarantee i j (prior.trans later)
```

#### shortest_distances_within_candidate_budget

A finite candidate cover of size C gives a one-port interval of C(ℓ+d). Every simple witness has at most N−1 edges.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L91)

```lean
/-- Under explicit send and link head-service caps, a finite candidate
cover gives a uniform deadline for the shortest distances. -/
theorem shortest_distances_within_candidate_budget (fair : r.IsFairExecution (tasks G root w))
    (live : NoStops r) (clock : r.Admissible (tasks G root w) bound time) (costs : Finset ℝ≥0)
    (cover : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs)
    {ell d : Duration}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (receiveCap : ∀ e, bound (deliveryTask G root w e) = some d) :
    ∃ cut, time cut ≤ (↑(Fintype.card Node - 1) : ℝ≥0)*((↑costs.card : ℝ≥0)*(ell.val+d.val)) ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i :=
  shortest_distances_by fair live clock.mono clock.origin
    (fun e k _ waiting => pending_delivered_within fair.1 live clock costs cover e (sendCap e) (receiveCap e) k waiting)
```

#### simple_graph_candidate_budget

When directed endpoints determine the port, the path cost is determined by a vertex word. Repeat the last vertex with zero added cost to obtain a word of fixed length N−1.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordSimpleGraphBudget.lean#L85)

```lean
/-- With one directed port per ordered endpoint pair, padding a simple
path by repeating its final vertex gives a fixed-size vertex word whose
cost is unchanged. This gives an explicit candidate cover for all runs. -/
theorem simple_graph_candidate_budget
    (simple : Function.Injective (fun e => (G.source e,G.target e))) :
    ∃ costs : Finset ℝ≥0, costs.card ≤ (Fintype.card Node)^(Fintype.card Node-1) ∧
      ∀ {r : Path (Config Node Edge) (Act Node Edge)}, r.IsExecution (network G root w) →
        ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs := by
  classical
  let width := Fintype.card Node-1
  let cost (f : Fin width → Node) := routeValue G w root (List.ofFn f)
  let costs := Finset.univ.image cost
  refine ⟨costs,?_ ,?_⟩
  · calc
      costs.card ≤ (Finset.univ : Finset (Fin width → Node)).card := Finset.card_image_le
      _ = _ := by simp [width]
  · intro r run k i m stored
    obtain ⟨edges,visits,path,_⟩ := (states_have_simple_costs run k i).1 m stored
    obtain ⟨xs,len,ends,value⟩ := routeEncoding simple path
    obtain ⟨length,distinct,_⟩ := path.length_and_cost
    have bounded := distinct.length_le_card
    rw [List.length_map,length,← len] at bounded
    have room : xs.length ≤ width := by dsimp [width]; omega
    let padded := xs ++ List.replicate (width-xs.length) i
    have paddedLength : padded.length = width := by
      simp only [padded,List.length_append,List.length_replicate]
      omega
    let model : Fin width → Node := fun j => padded[j.val]'(by rw [paddedLength]; exact j.isLt)
    have same : List.ofFn model = padded := by
      apply List.ext_getElem
      · simp [paddedLength]
      · intro j before within
        simp [model]
    apply Finset.mem_image.mpr
    refine ⟨model,Finset.mem_univ _,?_⟩
    change routeValue G w root (List.ofFn model) = m
    rw [same]
    simp [padded,routeValue_append,ends,value,routeValue_pad]
```

#### simple_graph_distances_within

On a simple paired graph the candidate cover has cardinality at most N^(N−1).

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L151)

```lean
/-- For a simple paired graph, an explicit vertex-count bound suffices for
the weighted shortest-distance deadline. -/
theorem simple_graph_distances_within (fair : r.IsFairExecution (tasks G root w))
    (live : NoStops r) (clock : r.Admissible (tasks G root w) bound time)
    (simple : Function.Injective (fun e => (G.source e,G.target e))) {ell d : Duration}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (receiveCap : ∀ e, bound (deliveryTask G root w e) = some d) :
    ∃ cut, time cut ≤ (↑(Fintype.card Node - 1) : ℝ≥0)*
        ((↑(Fintype.card Node^(Fintype.card Node-1)) : ℝ≥0)*(ell.val+d.val)) ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i := by
  obtain ⟨costs,count,cover⟩ := simple_graph_candidate_budget (root := root) (w := w) simple
  obtain ⟨cut,deadline,correct⟩ := shortest_distances_within_candidate_budget fair live clock
    costs (cover fair.1) sendCap receiveCap
  refine ⟨cut,deadline.trans ?_,correct⟩
  have castCount : (↑costs.card : ℝ≥0) ≤ (↑(Fintype.card Node^(Fintype.card Node-1)) : ℝ≥0) := by
    exact_mod_cast count
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right castCount zero_le) zero_le
```

#### unit_weight_candidate_cover

With unit weights the candidate cover comprises the possible simple-path hop counts from 0 to N−1.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L268)

```lean
/-- Unit weights admit the zero-based range of hop counts as a candidate cover. -/
theorem unit_weight_candidate_cover (G : Wiring Node Edge) (w : Weights G)
    (unit : ∀ e, w.cost e = 1) :
    ∃ costs : Finset ℝ≥0, costs.card = Fintype.card Node ∧
      ∀ {root : Node} {r : Path (Config Node Edge) (Act Node Edge)},
        r.IsExecution (network G root w) →
          ∀ j i m, (node (r.stateAt j) i).distance = some m → m ∈ costs := by
  let embed : ℕ ↪ ℝ≥0 := ⟨fun n => (n : ℝ≥0), by
    intro a b eq
    change (a : ℝ≥0) = (b : ℝ≥0) at eq
    exact_mod_cast eq⟩
  let costs := (Finset.range (Fintype.card Node)).map embed
  refine ⟨costs,by simp [costs],?_⟩
  intro root r run j i m present
  obtain ⟨edges,visits,path,_⟩ := (states_have_simple_costs run j i).1 m present
  obtain ⟨len,distinct,value⟩ := path.length_and_cost
  have bounded := distinct.length_le_card
  rw [List.length_map,len] at bounded
  have sum_length (xs : List Edge) : (xs.map w.cost).sum = (xs.length : ℝ≥0) := by
    induction xs with
    | nil => simp
    | cons e tail ih =>
      simp [unit,ih,Nat.cast_succ,add_comm]
  rw [sum_length] at value
  exact Finset.mem_map.mpr ⟨edges.length,Finset.mem_range.mpr (by omega),value⟩
```

#### bfs_distances_within_hop_bound

A common root-to-node hop bound D gives shortest-distance convergence by D·N(ℓ+d), with no D parameter at the endpoints.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimeUpper.lean#L118)

```lean
/-- In the unit-weight network the number of forwarding stages can be
bounded by a root-to-node hop bound. The endpoints do not use this bound. -/
theorem bfs_distances_within_hop_bound
    {r : Path (Config Node Edge) (Act Node Edge)} {time : Nat → ℝ≥0}
    {bfsBound : (tasks G root (unitWeights G)).Task → Option Duration}
    (fair : r.IsFairExecution (tasks G root (unitWeights G))) (live : NoStops r)
    (clock : r.Admissible (tasks G root (unitWeights G)) bfsBound time)
    (diameter : Nat)
    (hops : ∀ i, (∃ c, WalkCost G (unitWeights G) root i c) →
      ∃ n ≤ diameter, HopWalk G root i n)
    {ell d : Duration}
    (sendCap : ∀ e, bfsBound (sendTask (G := G) (root := root) (w := unitWeights G) e) = some ell)
    (receiveCap : ∀ e, bfsBound (deliveryTask G root (unitWeights G) e) = some d) :
    ∃ cut, time cut ≤ (↑diameter : ℝ≥0)*((↑(Fintype.card Node) : ℝ≥0)*(ell.val+d.val)) ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root (unitWeights G) (r.stateAt j) i := by
  obtain ⟨costs,card,cover⟩ := unit_weight_candidate_cover G (unitWeights G) (fun _ => rfl)
  have lengths (i : Node) (m : ℝ≥0) (edges : List Edge) (visits : List (Node × ℝ≥0))
      (path : SimpleCost G (unitWeights G) root i m edges visits)
      (minimum : ∀ c, WalkCost G (unitWeights G) root i c → m ≤ c) : edges.length ≤ diameter := by
    obtain ⟨n,bounded,walk⟩ := hops i ⟨m,path.toWalk⟩
    have le := minimum _ walk.unit_cost
    have sum_len (xs : List Edge) : (xs.map (unitWeights G).cost).sum = (xs.length : ℝ≥0) := by
      induction xs with
      | nil => simp
      | cons e xs ih => simp [unitWeights,Nat.cast_succ,add_comm]
    have compiled := path.length_and_cost.2.2
    rw [sum_len] at compiled
    rw [← compiled] at le
    exact (show edges.length ≤ n by exact_mod_cast le).trans bounded
  simpa only [card] using shortest_distances_by_hop_budget fair live clock.mono clock.origin diameter lengths
    (fun e k _ waiting => pending_delivered_within fair.1 live clock costs (cover fair.1) e
      (sendCap e) (receiveCap e) k waiting)
```

<a id="async-bellman-ford-root-completion"></a>

## §15.4 · Detecting completion · How does the root know the shortest distances are final?

Track responsibility for each actual message. Prove the report is safe, then show that fairness forces that same report once.

#### localStep

The detector separates its temporary acknowledgment parent from the shortest-path parent. Work and acknowledgment frames use the same physical FIFO.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetector.lean#L59)

```lean
/-- Acknowledgment obligations are separate from shortest-path parent
pointers. A first receipt engages an idle nonroot until it returns the
withheld acknowledgment. -/
def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e (.work m),t =>
    G.source e = i ∧ engaged root i s ∧ s.work.stopped = false ∧
      ∃ tail, s.work.pending e = m::tail ∧
        t = {s with
          work := {s.work with pending := Function.update s.work.pending e tail}
          outstanding := Function.update s.outstanding e (s.outstanding e+1)}
  | .send e .acknowledgment,t =>
    G.source e = i ∧ s.work.stopped = false ∧ s.acknowledgments e > 0 ∧ t = ackSent e s
  | .receive e (.work m),t => G.target e = i ∧ t = workReceived G root w i e m s
  | .receive e .acknowledgment,t => G.target e = i ∧ t = ackReceived G e s
  | .internal j (),t =>
    j = i ∧ i ≠ root ∧ s.work.stopped = false ∧ readyToReturn G i s ∧
      ∃ e, s.engagesVia = some e ∧ t = returnToParent G e s
  | .respond j (),t =>
    j = i ∧ i = root ∧ s.work.stopped = false ∧ readyToReturn G i s ∧
      s.reported = false ∧ t = {s with reported := true}
  | .stop j,t => j = i ∧ t = {s with work := {s.work with stopped := true}}
  | .invoke _ x,_ => nomatch x
```

#### ready_root_no_work

If no root debt remains, the well-founded engagement relation and credit invariant exclude any other engaged process.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorSafety.lean#L68)

```lean
/-- If the credit and parent invariants hold, becoming ready to report at
the root implies global work quiescence, including the physical FIFOs. -/
theorem ready_root_no_work {s : Config Node Edge}
    (credits : CreditsGoToRoot G root s) (ready : readyToReturn G root (localAt s root)) :
    ∀ e, (localAt s (G.source e)).work.pending e = [] ∧
      (transit s e).countP isWork = 0 := by
  intro e
  have stopped := noEngagementAtReadyRoot credits ready
  by_cases here : G.source e = root
  · have rootReady := ready e here
    have count := credits.exactCredit e
    rw [here,rootReady.2] at count
    unfold returnedCredit at count
    exact ⟨here.symm ▸ rootReady.1,by omega⟩
  · have idle : ¬ engaged root (G.source e) (localAt s (G.source e)) := by
      simp [engaged,here,stopped _ here]
    have noPending : (localAt s (G.source e)).work.pending e = [] := by
      by_contra work
      exact idle (credits.ownsPending e work)
    have noDebt : (localAt s (G.source e)).outstanding e = 0 := by
      by_contra! nonzero
      exact idle (credits.ownsDebt e (by omega))
    have count := credits.exactCredit e
    rw [noDebt] at count
    unfold returnedCredit at count
    exact ⟨noPending,by omega⟩
```

#### actual_inactivity

A nonroot without a held acknowledgment has neither pending work nor outstanding work debt.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorOwnership.lean#L93)

```lean
/-- Local ownership is preserved on every initialized execution, including
executions with stop inputs. For stop-free executions it provides both
ownership clauses of the termination invariant. -/
theorem actual_inactivity {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (n : Nat) (i : Node) :
    inactivitySound G root i (localAt (r.stateAt n) i) := by
  induction n with
  | zero =>
    have eq : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
    rw [eq]
    exact initial_inactivity i
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases atI : actor G a = i
      · subst i
        exact local_preserves_inactivity (actor_step step) ih
      · rw [other_endpoint step atI]
        exact ih
```

#### work_receive_credit

One work frame leaves the transit queue. Its credit moves to a held parent or a pending acknowledgment at the receiver.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorCreditSteps.lean#L174)

```lean
/-- A running work receiver consumes one transit item and transfers that
credit to its new parent latch or to a pending acknowledgment. -/
theorem work_receive_credit {s t : Config Node Edge} {d : Edge} {m : ℝ≥0}
    (move : (network G root w).step s (.receive d (.work m)) t)
    (running : (localAt s (G.target d)).work.stopped = false)
    (exactBefore : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e) :
    ∀ e, (localAt t (G.source e)).outstanding e = returnedCredit G t e := by
  obtain ⟨_,post⟩ := actor_step move
  simp only [actor] at post
  have notStopped : (localAt s (G.target d)).work.stopped ≠ true := by simp [running]
  have debtSame (i : Node) : (localAt t i).outstanding = (localAt s i).outstanding := by
    by_cases here : G.target d = i
    · subst i
      rw [post,workReceived,ite_eq_right notStopped]
      split <;> rfl
    · rw [other_endpoint move here]
  have transitAcks (e : Edge) : (transit t e).countP isAck = (transit s e).countP isAck := by
    by_cases here : d = e
    · subst e
      simp [remove_frame move,isAck]
    · rw [other_channel move (by simp [channelPort,here])]
  have readyOrNone : ¬(G.target d = root ∨ (localAt s (G.target d)).engagesVia.isSome) →
      (localAt s (G.target d)).engagesVia = none := by
    intro inactive
    cases status : (localAt s (G.target d)).engagesVia with
    | none => rfl
    | some link => exact (inactive (Or.inr (by simp [status]))).elim
  intro e
  have credit := exactBefore e
  unfold returnedCredit at credit ⊢
  rw [debtSame,transitAcks]
  by_cases here : d = e
  · subst e
    rw [remove_frame move,List.countP_cons] at credit
    simp only [isWork,ite_true] at credit
    rw [post,workReceived,ite_eq_right notStopped]
    by_cases active : G.target d = root ∨ (localAt s (G.target d)).engagesVia.isSome
    · rw [ite_eq_left active]
      change _ = _ + (if (localAt s (G.target d)).engagesVia = some d then 1 else 0) +
        Function.update (localAt s (G.target d)).acknowledgments (G.reverse d)
          ((localAt s (G.target d)).acknowledgments (G.reverse d)+1) (G.reverse d) + _
      rw [Function.update_self]
      omega
    · rw [ite_eq_right active]
      have fresh := readyOrNone active
      simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at credit
      simp only [ite_true]
      omega
  · rw [other_channel move (by simp [channelPort,here])]
    by_cases receiver : G.target d = G.target e
    · rw [← receiver,post,workReceived,ite_eq_right notStopped]
      rw [← receiver] at credit
      by_cases active : G.target d = root ∨ (localAt s (G.target d)).engagesVia.isSome
      · rw [ite_eq_left active]
        have different : G.reverse e ≠ G.reverse d := by
          intro equal
          apply here
          rw [← G.reverse_reverse d,← G.reverse_reverse e,equal]
        change _ = _ + (if (localAt s (G.target d)).engagesVia = some e then 1 else 0) +
          Function.update (localAt s (G.target d)).acknowledgments (G.reverse d)
            ((localAt s (G.target d)).acknowledgments (G.reverse d)+1) (G.reverse e) + _
        rw [Function.update_of_ne different]
        exact credit
      · rw [ite_eq_right active]
        have fresh := readyOrNone active
        simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at credit
        simp [Option.some.injEq,here,credit]
    · rw [other_endpoint move receiver]
      exact credit
```

#### actual_exact_credit

Each outstanding credit is represented by a work frame, the withheld parent acknowledgment, a waiting acknowledgment, or an acknowledgment on the reverse FIFO.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorAccounting.lean#L73)

```lean
/-- Every outstanding work credit on an actual stop-free execution is
exactly represented by one of its four concrete accounting locations. -/
theorem actual_exact_credit {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (n : Nat) :
    ∀ e, (localAt (r.stateAt n) (G.source e)).outstanding e = returnedCredit G (r.stateAt n) e := by
  induction n with
  | zero => exact (initial_credits run.1).exactCredit
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | stop i => exact (live n i t hit).elim
      | invoke _ x => exact x.elim
      | respond i x => cases x; exact report_credit step ih
      | internal i x =>
        cases x
        exact disengage_credit step (fun i e held => actual_parent_target run n i e held) ih
      | send d frame =>
        cases frame with
        | work m => exact work_send_credit step ih
        | acknowledgment => exact ack_send_credit step ih
      | receive d frame =>
        cases frame with
        | work m => exact work_receive_credit step (actual_running run live n _) ih
        | acknowledgment => exact ack_receive_credit step ih
```

#### actual_parent_order

A receiver that attaches is inactive and has no child. Its sender owes it a credit, so it attaches as a new leaf under an engaged process.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorTree.lean#L72)

```lean
/-- The actual acknowledgment parents form a well-founded relation.
An inactive receiver has no child, and can only attach as a new leaf
to a sender that already owns outstanding work. -/
theorem actual_parent_order {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (n : Nat) :
    WellFounded (parentRelation G (r.stateAt n)) := by
  induction n with
  | zero => exact (initial_credits run.1).rootedOrder
  | succ n before =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using before
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases receives : ∃ d m, a = .receive d (.work m)
      · obtain ⟨d,m,rfl⟩ := receives
        obtain ⟨_,post⟩ := actor_step move
        change localAt t (G.target d) =
          workReceived G root w (G.target d) d m (localAt (r.stateAt n) (G.target d)) at post
        have running := actual_running run live n (G.target d)
        have notStopped : (localAt (r.stateAt n) (G.target d)).work.stopped ≠ true := by simp [running]
        rw [workReceived,ite_eq_right notStopped] at post
        by_cases active : G.target d = root ∨ (localAt (r.stateAt n) (G.target d)).engagesVia.isSome
        · rw [ite_eq_left active] at post
          apply wf_subrelation before
          rintro p i ⟨e,source,parent⟩
          refine ⟨e,source,?_⟩
          by_cases here : G.target d = i
          · subst i
            simpa only [post] using parent
          · rwa [other_endpoint move here] at parent
        · rw [ite_eq_right active] at post
          apply wf_attach_leaf (leaf := G.target d) (parent := G.source d) before
          · rintro child ⟨e,source,held⟩
            have ends := actual_parent_target run n child e held
            have credit := actual_exact_credit run live n e
            unfold returnedCredit at credit
            rw [ends,held] at credit
            simp only [ite_true] at credit
            have positive : (localAt (r.stateAt n) (G.source e)).outstanding e > 0 := by omega
            have idle : ¬ engaged root (G.source e) (localAt (r.stateAt n) (G.source e)) := by
              rwa [source]
            have zero := (actual_inactivity run n (G.source e) idle e rfl).2
            omega
          · intro same
            have queued : transit (r.stateAt n) d = .work m :: transit t d := by
              have part : Participates (PointToPoint.fifo d : Automaton (List Frame) (Act Node Edge))
                  (transit (r.stateAt n) d) (.receive d (.work m)) (transit t d) := move.2 (.inr d)
              simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part
            have credit := actual_exact_credit run live n d
            unfold returnedCredit at credit
            rw [queued,List.countP_cons] at credit
            simp only [isWork,ite_true] at credit
            have positive : (localAt (r.stateAt n) (G.source d)).outstanding d > 0 := by omega
            have idle : ¬ engaged root (G.source d) (localAt (r.stateAt n) (G.source d)) := by
              rwa [same]
            have zero := (actual_inactivity run n (G.source d) idle d rfl).2
            omega
          · rintro p i ⟨e,source,parent⟩
            by_cases here : G.target d = i
            · subst i
              rw [post] at parent
              exact Or.inr ⟨(Option.some.inj parent) ▸ source.symm,rfl⟩
            · rw [other_endpoint move here] at parent
              exact Or.inl ⟨e,source,parent⟩
      · apply wf_subrelation before
        rintro p i ⟨e,source,parent⟩
        refine ⟨e,source,?_⟩
        by_cases here : actor G a = i
        · subst i
          exact retains_old_parent (actor_step move) parent (fun d m eq => receives ⟨d,m,eq⟩)
        · rwa [other_endpoint move here] at parent
```

#### actual_credits

Collect the exact credit balance, owner properties and well-founded parent edges on the actual prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorTree.lean#L146)

```lean
theorem actual_credits {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (n : Nat) :
    CreditsGoToRoot G root (r.stateAt n) := by
  refine ⟨actual_exact_credit run live n,actual_parent_target run n,actual_parent_order run live n,?_,?_⟩
  · intro e pending
    by_contra inactive
    exact pending ((actual_inactivity run n _ inactive) e rfl).1
  · intro e debt
    by_contra inactive
    have zero := ((actual_inactivity run n _ inactive) e rfl).2
    omega
```

#### actual_report_no_work

An actual completion action requires an empty local work queue and zero outgoing debt at the root. The global work state is quiescent at that event.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorTree.lean#L158)

```lean
/-- A real report in a stop-free execution certifies that all pending
work queues and all in-transit work frames are empty. -/
theorem actual_report_no_work {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) {n : Nat} {i : Node} {t : Config Node Edge}
    (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ ∀ e, (localAt (r.stateAt n) (G.source e)).work.pending e = [] ∧
      (transit (r.stateAt n) e).countP isWork = 0 :=
  completion_step_no_work (actual_credits run live n) (run.2 _ _ _ report)
```

#### finite_execution_projects

Filtering acknowledgment frames preserves FIFO work order, and detector-only actions leave the underlying relaxation state unchanged.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorProjection.lean#L150)

```lean
/-- Erasing detector actions from a finite legal execution preserves an
exact legal execution of the original weighted FIFO network. -/
theorem finite_execution_projects {s t : Config Node Edge} {labels : List (Act Node Edge)}
    (run : Execution (network G root w) s labels t) :
    Execution (AsyncBellmanFord.network G root w) (workState s) (labels.filterMap workAction) (workState t) := by
  induction run with
  | nil => exact .nil _
  | @cons s u t a as step _ ih =>
    have projected := step_projects step
    cases kept : workAction a with
    | none =>
      simp only [kept] at projected
      simpa only [List.filterMap_cons,kept,projected] using ih
    | some b =>
      simp only [kept] at projected
      simpa only [List.filterMap_cons,kept] using Execution.cons projected ih
```

#### actual_report_correct

The projected prefix is a valid terminal weakly fair run of the original relaxation, so its exact stored distances agree with the shortest-distance specification.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorReport.lean#L122)

```lean
/-- An actual completion report certifies the original protocol's shortest
distances. Erasing acknowledgments from the finite prefix yields a fair
terminal execution of the original algorithm. -/
theorem actual_report_correct {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ ∀ j, DistancesCorrect G root w (workState (r.stateAt n)) j := by
  obtain ⟨atRoot,done⟩ := actual_report_no_work run live report
  obtain ⟨labels,cut,_,clean⟩ := actual_prefix run live report
  obtain ⟨events,kept,legal,last⟩ := (finite_execution_projects cut).exists_path
  let q := Path.ofList (workState r.start) events
  have ends : q.stateAt events.length = workState (r.stateAt n) := last
  have past (k : Nat) (later : events.length ≤ k) : q.events.get? k = none :=
    List.getElem?_eq_none later
  have stays (k : Nat) (later : events.length ≤ k) : q.stateAt k = workState (r.stateAt n) := by
    induction later with
    | refl => exact ends
    | @step k before ih => simp [Path.stateAt,past k before,ih]
  have disabled := work_tasks_disabled (root := root) (w := w) (s := workState (r.stateAt n)) (fun e => (done e).1)
    (fun e => no_work_frames (done e).2)
  have fair : q.IsFairExecution (AsyncBellmanFord.tasks G root w) := by
    refine ⟨⟨initial_projects run.1,legal⟩,fun c => Or.inr ?_⟩
    intro k
    refine ⟨max k events.length,le_max_left _ _,?_⟩
    change ¬ (AsyncBellmanFord.tasks G root w).Enabled c (q.stateAt (max k events.length))
    rw [stays _ (le_max_right _ _)]
    exact disabled c
  have noStops : AsyncBellmanFord.NoStops q := by
    intro k j state hit
    change events[k]? = some (.stop j,state) at hit
    exact work_labels_stop_free clean j (kept ▸ List.mem_map.mpr
      ⟨(.stop j,state),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩)
  obtain ⟨anchor,correct⟩ := fair_converges_to_shortest fair noStops
  refine ⟨atRoot,?_⟩
  intro j
  have result := correct (max anchor events.length) (le_max_left _ _) j
  rw [stays _ (le_max_right _ _)] at result
  exact result
```

#### reported_iff_occurred

The root report latch is set exactly when a previous actual completion action occurred.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorLatch.lean#L112)

```lean
/-- The root latch witnesses an earlier actual completion report. -/
theorem reported_iff_occurred (run : r.IsExecution (network G root w)) (n : Nat) :
    (localAt (r.stateAt n) root).reported = true ↔
      ∃ (j : Nat) (_ : j < n) (t : Config Node Edge), r.events.get? j = some (.respond root (),t) := by
  induction n with
  | zero =>
    have init : localAt (r.stateAt 0) root = start G root root := run.1 (.inl root)
    simp [init,start]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none =>
      have same : r.stateAt (n+1) = r.stateAt n := by simp [Path.stateAt,hit]
      rw [same,ih]
      constructor
      · rintro ⟨j,earlier,t,occurs⟩
        exact ⟨j,earlier.trans (Nat.lt_succ_self _),t,occurs⟩
      · rintro ⟨j,earlier,t,occurs⟩
        have before : j < n := by
          by_contra! atOrAfter
          rw [show j = n by omega,hit] at occurs
          contradiction
        exact ⟨j,before,t,occurs⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,reported_iff_step (run.2 _ _ _ hit),ih]
      constructor
      · rintro (⟨j,earlier,u,occurs⟩ | rfl)
        · exact ⟨j,earlier.trans (Nat.lt_succ_self _),u,occurs⟩
        · exact ⟨n,Nat.lt_succ_self _,t,hit⟩
      · rintro ⟨j,earlier,u,occurs⟩
        by_cases same : j = n
        · subst j
          have pair := Option.some.inj (hit.symm.trans occurs)
          exact Or.inr (congrArg Prod.fst pair)
        · exact Or.inl ⟨j,by omega,u,occurs⟩
```

#### report_unique

The report must see a clear latch. Its first occurrence sets the latch, and subsequent transitions preserve it.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorLatch.lean#L148)

```lean
/-- Two actual completion reports from the root occur at the same event. -/
theorem report_unique (run : r.IsExecution (network G root w))
    {j k : Nat} {s t : Config Node Edge}
    (first : r.events.get? j = some (.respond root (),s))
    (second : r.events.get? k = some (.respond root (),t)) : j = k := by
  have impossible {a b : Nat} {x y : Config Node Edge}
      (earlier : a < b) (low : r.events.get? a = some (.respond root (),x))
      (high : r.events.get? b = some (.respond root (),y)) : False := by
    have reported := (reported_iff_occurred run b).mpr ⟨a,earlier,x,low⟩
    have componentStep := actor_step (run.2 _ _ _ high)
    obtain ⟨_,_,_,_,fresh,_⟩ := componentStep
    change (localAt (r.stateAt b) root).reported = false at fresh
    rw [reported] at fresh
    contradiction
  rcases Nat.lt_trichotomy j k with earlier | equal | later
  · exact (impossible earlier first second).elim
  · exact equal
  · exact (impossible later second first).elim
```

#### event_count_le_four_work_events_plus_one

Charge pending acknowledgments, transit acknowledgments and held parents with weights two, one and three. Work receipts add credit and control events spend it.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorEventBudget.lean#L224)

```lean
/-- At most four detector events per underlying work event, plus one
initial credit for the root report, suffice to account for every event. -/
theorem event_count_le_four_work_events_plus_one {s t : Config Node Edge} {labels : List (Act Node Edge)}
    (initial : (network G root w).initial s)
    (run : Execution (network G root w) s labels t) (clean : ∀ i, .stop i ∉ labels) :
    labels.length ≤ 1+4*(labels.filterMap workAction).length := by
  have charge := execution_reserve run clean
  rw [start_reserve initial] at charge
  omega
```

#### finite_detector_event_bound

Projection gives a finite upper bound on base work. The control reserve and the one initial report credit bound the whole path.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorEventBudget.lean#L234)

```lean
/-- Control traffic and detachments spend finite reserves earned by work
events. A single additional unit pays for the root report. -/
theorem finite_detector_event_bound (G : Wiring Node Edge) (root : Node) (w : Weights G) :
    ∃ cap, ∀ s t labels, (network G root w).initial s →
      Execution (network G root w) s labels t → (∀ i, .stop i ∉ labels) → labels.length ≤ cap := by
  obtain ⟨baseCap,baseBound⟩ := AsyncBellmanFord.finite_stop_free_event_bound G root w
  refine ⟨1+4*baseCap,?_⟩
  intro s t labels initial run clean
  have base := baseBound _ _ _ (initial_projects initial) (finite_execution_projects run) (projection_stop_free clean)
  have charge := event_count_le_four_work_events_plus_one initial run clean
  omega
```

#### eventually_no_detector_events

Each present later event would extend the legal prefix beyond the uniform bound.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorLiveness.lean#L13)

```lean
/-- The projection bounds work actions, and the credit reserve bounds the
remaining control actions. The entire stop-free path has a finite end. -/
theorem eventually_no_detector_events (run : r.IsExecution (network G root w)) (live : NoStops r) :
    ∃ k, ∀ j ≥ k, r.events.get? j = none := by
  obtain ⟨cap,bound⟩ := finite_detector_event_bound G root w
  refine ⟨cap,?_⟩
  intro j late
  cases hit : r.events.get? j with
  | none => rfl
  | some event =>
    obtain ⟨a,t⟩ := event
    obtain ⟨labels,initialRun,len,clean⟩ := actual_prefix run live hit
    have extend := initialRun.snoc (run.2 _ _ _ hit)
    have noStop (i : Node) : .stop i ∉ labels++[a] := by
      intro member
      rcases List.mem_append.mp member with before | last
      · exact clean i before
      · have eq : (.stop i : Act Node Edge) = a := List.mem_singleton.mp last
        exact live j i t (eq.symm ▸ hit)
    have fits := bound _ _ _ run.1 extend noStop
    rw [List.length_append,List.length_singleton,len] at fits
    omega
```

#### detector_eventually_quiescent

Weak fairness cannot leave an enabled task at a state that persists forever.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorLiveness.lean#L36)

```lean
theorem detector_eventually_quiescent (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ c, ¬ (tasks G root w).Enabled c (r.stateAt k) := by
  obtain ⟨k,done⟩ := eventually_no_detector_events fair.1 live
  have constant (j : Nat) (later : k ≤ j) : r.stateAt j = r.stateAt k := by
    induction later with
    | refl => rfl
    | @step n le ih => simp [Path.stateAt,done n le,ih]
  refine ⟨k,done,?_⟩
  intro c active
  rcases fair.2 c with progress | off
  · obtain ⟨j,later,a,t,hit,_⟩ := progress k
    rw [done j later] at hit
    contradiction
  · obtain ⟨j,later,disabled⟩ := off k
    exact disabled ((constant j later).symm ▸ active)
```

#### fair_reports_exactly_once

At quiescence every queue is empty. A retained engagement leaf would be able to return its acknowledgment. Therefore the root has already reported.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordDetectorLiveness.lean#L164)

```lean
/-- Every initialized weakly fair stop-free run performs an actual root
completion report, whose single occurrence certifies the exact distances. -/
theorem fair_reports_exactly_once (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k t, r.events.get? k = some (.respond root (),t) ∧
      (∀ j i u, r.events.get? j = some (.respond i (),u) → j = k ∧ i = root) ∧
      ∀ i, DistancesCorrect G root w (workState (r.stateAt k)) i := by
  obtain ⟨cut,_,quiet⟩ := detector_eventually_quiescent fair live
  let s := r.stateAt cut
  have credits := actual_credits fair.1 live cut
  have running := actual_running fair.1 live cut
  have closed := no_engagement_when_quiet credits (root_has_no_parent fair.1 cut) running quiet
  have ready : readyToReturn G root (localAt s root) := by
    intro e source
    refine ⟨source ▸ no_waiting_work credits running quiet e,?_⟩
    have ackZero := no_waiting_ack running quiet (G.reverse e)
    rw [G.source_reverse] at ackZero
    have debt := credits.exactCredit e
    unfold returnedCredit at debt
    rw [no_in_transit quiet e,no_in_transit quiet (G.reverse e),closed (G.target e),ackZero] at debt
    simpa only [List.countP_nil,reduceCtorEq,ite_false,Nat.zero_add,source] using debt
  have reported : (localAt s root).reported = true := by
    by_contra notYet
    have fresh : (localAt s root).reported = false := Bool.eq_false_of_not_eq_true notYet
    apply no_endpoint_activity quiet root (.inr (.inr true))
    refine ⟨.respond root (),{localAt s root with reported := true},?_,rfl,rfl,running root,ready,fresh,rfl⟩
    change taskOf G root (.respond root ()) = some (.inr (.inr true))
    simp [taskOf]
  obtain ⟨k,_,t,report⟩ := (reported_iff_occurred fair.1 cut).mp reported
  refine ⟨k,t,report,?_,(actual_report_correct fair.1 live report).2⟩
  intro j i u another
  have atRoot := (actual_report_no_work fair.1 live another).1
  subst i
  exact ⟨report_unique fair.1 another report,rfl⟩
```

<a id="async-layered-bfs"></a>

## section-15-4-layered-bfs · Why does a phased search finish with the exact BFS tree?

Follow one frontier, then the actual returns, termination notification and parent reports.

#### startLayer

The frontier queues searches. Interior nodes queue phase announcements along registered child ports. Each process records its local reply obligations.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSModel.lean#L70)

```lean
/-- Only the frontier searches. Previously discovered interior nodes instead
pass the phase down the existing child ports and wait for their returns. -/
def startLayer (i : Node) (h : Nat) (s : Local Edge) : Local Edge :=
  if s.depth = some h then
    {s with
      mode := .active h
      lastPhase := some h
      found := false
      waitAnswer := fun d => decide (searchEligible G i s d)
      waitDone := fun _ => false
      pending := fun d => if searchEligible G i s d then s.pending d ++ [.search h] else s.pending d}
  else
    {s with
      mode := .active h
      lastPhase := some h
      found := false
      waitAnswer := fun _ => false
      waitDone := fun d => decide (childPort G i s d)
      pending := fun d => if childPort G i s d then s.pending d ++ [.phase h] else s.pending d}
```

#### probe_receive_unique

Each physical FIFO handoff preserves the occurrence rank, which separates deliveries.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSProbeBudget.lean#L252)

```lean
/-- The physical link also delivers a tagged probe at most once. A
matching FIFO send has the delivery's rank, and actual delivery ranks are
strictly increasing across different positions. -/
theorem probe_receive_unique (run : r.IsExecution (network G root))
    (kind : ProbeKind) {h : Nat} {e : Edge} {j k : Nat} {s t : Config Node Edge}
    (first : r.events.get? j = some (.receive e (probe kind h),s))
    (second : r.events.get? k = some (.receive e (probe kind h),t)) : j = k := by
  let fifo : Automaton (List Frame) (Act Node Edge) := PointToPoint.fifo e
  let coord (s : Config Node Edge) : List Frame := s (.inr e)
  have exec : (r.project fifo coord).IsExecution fifo :=
    family_execution_projection (PointToPoint.compatible (endpoints G root)) r run (.inr e)
  have rank (a b : Nat) (prior : a < b) {u : Config Node Edge}
      (hit : r.events.get? a = some (.receive e (probe kind h),u)) :
      (PointToPoint.linkReceived r e a).length < (PointToPoint.linkReceived r e b).length :=
    LabeledFIFO.projected_receive_rank_strict (decode := PointToPoint.port e) (coord := coord)
      exec (m := probe kind h) prior hit (by simp [PointToPoint.port])
  obtain ⟨a,_,u,firstSend,rankA⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run first
  obtain ⟨b,_,v,secondSend,rankB⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run second
  have same := probe_send_unique run kind firstSend secondSend
  rw [same,rankB] at rankA
  rcases lt_trichotomy j k with small | eq | large
  · exact (Nat.ne_of_lt (rank j k small first) rankA.symm).elim
  · exact eq
  · exact (Nat.ne_of_lt (rank k j large second) rankA).elim
```

#### root_completion_covers_known_tree

Induction down registered edges forces every old frontier node to complete by the root.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTreeBarrier.lean#L64)

```lean
/-- Root completion reduces over the full previously registered subtree
within the phase's depth, without assuming a global simultaneous response. -/
theorem root_completion_covers_known_tree
    (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} {i : Node}
    (before : ∀ v, stamp (node (r.stateAt a) v) ≤ h)
    (closed : CompletedAt r root h b)
    (tree : Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root i) :
    ∃ k ≤ b, CompletedAt r i h k := by
  induction tree with
  | refl => exact ⟨b,Nat.le_refl _,closed⟩
  | @tail p c _ link ih =>
    obtain ⟨j,beforeRoot,done⟩ := ih
    obtain ⟨k,earlier,childDone⟩ := a_known_child_completed run live (before p) done link
    exact ⟨k,earlier.le.trans beforeRoot,childDone⟩
```

#### every_root_completion_exact

Induction on actual closure indices uses either initialization or a predecessor closure.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSAllLayers.lean#L127)

```lean
/-- Every actual root completion, in an arbitrary stop-free execution of
the initialized protocol, certifies the full exact next layer and reciprocal
parent registration. This proves the phase invariant for any number of
rounds, without assuming a schedule or a graph diameter. -/
theorem every_root_completion_exact (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (closed : CompletedAt r root h b) :
    ExactThrough (G := G) (root := root) (r.stateAt b) (h+1) ∧ Reciprocal G (r.stateAt b) := by
  induction b using Nat.strong_induction_on generalizing h with
  | ind b ih =>
    obtain ⟨a,before,ready⟩ := root_active_has_advance run closed.1
    apply root_completion_preserves_layer_invariant run live before.le ready _ closed
    cases h with
    | zero =>
      exact layer_invariant_carries_to_advance run (Nat.zero_le a) (initial_layer_invariant run) ready
    | succ h =>
      obtain ⟨j,earlier,previous⟩ := root_advance_has_previous_completion run ready
      exact layer_invariant_carries_to_advance run earlier.le (ih j (earlier.trans before) previous) ready
```

#### pending_eventually_delivered

Other actions preserve the queue prefix. Fair sends move the frame into a fair physical FIFO.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSDelivery.lean#L197)

```lean
/-- Every actual pending frame is sent and delivered on its port. -/
theorem pending_eventually_delivered (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {e : Edge} {a : Nat} {packet : Frame} (waiting : packet ∈ (node (r.stateAt a) (G.source e)).pending e) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e packet,t) := by
  obtain ⟨p,index⟩ := List.mem_iff_getElem?.mp waiting
  obtain ⟨j,later,t,send⟩ := pending_eventually_sent fair live (e := e) index
  obtain ⟨k,after,s,received,_⟩ := PointToPoint.network_send_eventually_received
    (endpoints G root) (processTasks G root) r e fair send
  exact ⟨k,later.trans after.le,s,received⟩
```

#### frontier_eventually_completes

Fair transport discharges its finite set of search obligations.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairFrontier.lean#L29)

```lean
/-- In every stop-free weakly fair execution, a started frontier node
actually completes its phase. All eligible searches are delivered, their
answers return, and there are finitely many port obligations. -/
theorem frontier_eventually_completes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {i : Node} {s : Local Edge}
    (entry : node (r.stateAt a) i = startLayer G i h s) (frontier : s.depth = some h) :
    ∃ b ≥ a, CompletedAt r i h b := by
  classical
  have first : (node (r.stateAt a) i).mode = .active h := by
    rw [entry]
    simp [startLayer,frontier]
  apply active_completion_of_clear_waits fair live first
  intro absent
  have stays {p q : Nat} (began : a ≤ p) (later : p ≤ q)
      (active : (node (r.stateAt p) i).mode = .active h) :=
    active_stays_until_completion fair.1 later active (fun k lo _ => absent k (began.trans lo))
  have activeAt (b : Nat) (after : a ≤ b) : (node (r.stateAt b) i).mode = .active h :=
    (stays (Nat.le_refl _) after first).1
  have clearSearch (e : Edge) : ∃ cut ≥ a, ∀ b ≥ cut, waiting .search (node (r.stateAt b) i) e = false := by
    by_cases eligible : searchEligible G i s e
    · have queued : Frame.search h ∈ (node (r.stateAt a) (G.source e)).pending e := by
        rw [eligible.1,entry]
        simp [startLayer,frontier,eligible]
      obtain ⟨j,after,_,search⟩ := pending_eventually_delivered fair live queued
      obtain ⟨found,replyQueued⟩ := delivered_search_queues_answer fair.1 live search
      obtain ⟨k,later,t,replyHit⟩ := pending_eventually_delivered fair live replyQueued
      have afterReply : a ≤ k+1 := after.trans ((Nat.le_succ j).trans (later.trans (Nat.le_succ k)))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [eligible.1]
        exact activeAt k (after.trans ((Nat.le_succ j).trans later))
      have cleared := delivered_reply_clears_wait fair.1 live .search (e := e) (found := found)
        (t := t) replyHit pre
      rw [eligible.1] at cleared
      exact ⟨k+1,afterReply,fun b later => (stays afterReply later (activeAt (k+1) afterReply)).2 .search e cleared⟩
    · have clear : waiting .search (node (r.stateAt a) i) e = false := by
        rw [entry]
        simp [waiting,startLayer,frontier,eligible]
      exact ⟨a,le_rfl,fun b later => (stays le_rfl later first).2 .search e clear⟩
  choose cut _ clears using clearSearch
  let last := max a (Finset.univ.sup cut)
  have later : a ≤ last := Nat.le_max_left _ _
  refine ⟨last,later,fun e _ => ⟨?_,?_⟩⟩
  · have sufficient : cut e ≤ last := le_trans (Finset.le_sup (s := Finset.univ) (f := cut) (Finset.mem_univ e))
      (Nat.le_max_right _ _)
    exact clears e last sufficient
  · have noChild : waiting .child (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,frontier]
    exact (stays le_rfl later first).2 .child e noChild
```

#### started_root_phase_admits_child

Earlier phase completion, the stamp bound, and the one-delivery result force a live child to be ready for its fresh tag.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSAdmission.lean#L117)

```lean
/-- During an active root phase the unique incoming announcement of that
phase admits any previously discovered child, on its actual parent port. -/
theorem started_root_phase_admits_child (run : r.IsExecution (network G root)) (live : NoStops r)
    {a j h d : Nat} {e : Edge} {t : Config Node Edge}
    (before : a ≤ j)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (rootActive : (node (r.stateAt j) root).mode = .active h)
    (nonroot : G.target e ≠ root)
    (oldDepth : (node (r.stateAt a) (G.target e)).depth = some d) (within : d ≤ h)
    (oldParent : (node (r.stateAt a) (G.target e)).parent = some e)
    (hit : r.events.get? j = some (.receive e (.phase h),t)) :
    node (r.stateAt (j+1)) (G.target e) = startLayer G (G.target e) h (node (r.stateAt j) (G.target e)) := by
  have parent := parent_persists run before oldParent
  have depth := depth_persists run before oldDepth
  have fresh : stamp (node (r.stateAt j) (G.target e)) ≤ h := by
    by_contra! prior
    have rootBound := root_stamp_dominates run j (G.target e)
    rw [active_stamp run rootActive] at rootBound
    have exactStamp : stamp (node (r.stateAt j) (G.target e)) = h+1 := by omega
    obtain ⟨k,earlier,g,active,tag⟩ :=
      recorded_stamp_activation run (G.target e) (Nat.zero_lt_succ h) exactStamp
    have same : h = g := Nat.succ.inj tag
    subst g
    obtain ⟨p,old,event,u,earlierHit,_,trigger⟩ := active_has_activation run active
    rcases trigger with ⟨_,atRoot⟩ | ⟨f,rfl,earlierParent,_⟩
    · exact nonroot atRoot
    · have still := parent_persists run (old.le.trans earlier) earlierParent
      have samePort : f = e := Option.some.inj (still.symm.trans parent)
      subst f
      have eq := probe_receive_unique run .phase earlierHit hit
      exact (Nat.ne_of_lt (old.trans_le earlier)) eq
  have idle : (node (r.stateAt j) (G.target e)).mode = .idle := by
    cases current : (node (r.stateAt j) (G.target e)).mode with
    | idle => rfl
    | advance g => exact (nonroot_no_advance run j nonroot g current).elim
    | done =>
      have impossible := terminal_node_implies_root_terminal run current
      rw [rootActive] at impossible
      cases impossible
    | active g =>
      have bounds := active_stamp run current
      rw [bounds] at fresh
      obtain ⟨d',range,installed⟩ := active_nonroot_depth run nonroot current
      have same := Option.some.inj (installed.symm.trans depth)
      subst d'
      cases h with
      | zero => omega
      | succ h =>
        obtain ⟨k,older,closed⟩ := old_node_completed_previous_phase run live ready oldDepth (by omega)
        have beforeJ := older.trans_le before
        have cap : stamp (node (r.stateAt k) (G.target e)) ≤ stamp (node (r.stateAt j) (G.target e)) :=
          actual_stamp_mono run (G.target e) beforeJ.le
        rw [active_stamp run closed.1,bounds] at cap
        have sameTag : g = h := by omega
        subst g
        exact (phase_complete_deactivates run closed
          (active_between run closed.1 current (Nat.le_succ _) beforeJ)).elim
  exact delivered_phase_enters run live hit idle parent depth within fresh
```

#### begun_root_phase_eventually_completes

Induction on the remaining depth combines frontier transport with matching child returns.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairPhase.lean#L37)

```lean
/-- Every phase that the root begins in a stop-free weakly fair run has an
actual completion. Interior obligations are discharged by induction on
remaining tree height; frontier obligations follow from reliable delivery. -/
theorem begun_root_phase_eventually_completes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {t : Config Node Edge}
    (begin : r.events.get? a = some (.internal root .begin,t))
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b > a, CompletedAt r root h b := by
  obtain ⟨_,_,_,g,tag,post⟩ := actor_step (fair.1.2 _ _ _ begin)
  change (node (r.stateAt a) root).mode = .advance g at tag
  change node t root = startLayer G root g (node (r.stateAt a) root) at post
  rw [ready] at tag
  cases tag
  have rootEntry : node (r.stateAt (a+1)) root = startLayer G root h (node (r.stateAt a) root) :=
    (congrArg (fun s => node s root) (Path.poststate begin)).trans post
  have first : (node (r.stateAt (a+1)) root).mode = .active h := by
    rw [rootEntry]
    unfold startLayer
    split <;> rfl
  by_contra! absent
  have stays {b : Nat} (later : a+1 ≤ b) : (node (r.stateAt b) root).mode = .active h :=
    (active_stays_until_completion fair.1 later first (fun k lo _ => absent k lo)).1
  have snapshot := (every_root_advance_invariant fair.1 live ready).1
  have visit (measure : Nat) :
      ∀ {q d : Nat} {i : Node} {s : Local Edge},
        h-d = measure → a+1 ≤ q → d ≤ h → s.depth = some d →
        node (r.stateAt q) i = startLayer G i h s →
        ∃ b ≥ q, CompletedAt r i h b := by
    induction measure using Nat.strong_induction_on with
    | ind measure ih =>
      intro q d i s exactly after within depth entry
      by_cases frontier : d = h
      · subst d
        exact frontier_eventually_completes fair live entry depth
      · have interior : s.depth ≠ some h := by simp [depth,frontier]
        apply interior_eventually_completes_of_children fair live entry interior
        intro e child
        have registered : (node (r.stateAt q) i).children e = true := by
          rw [entry]
          simp [startLayer,interior,child.2]
        obtain ⟨source,parent⟩ := registered_child_has_parent fair.1 live q i e registered
        obtain ⟨_,p,sourceD,childD⟩ := actual_parent_depth fair.1 q parent
        have current : (node (r.stateAt q) i).depth = some d := by
          rw [entry]
          simp [startLayer,depth,frontier]
        rw [source,current] at sourceD
        have same : d = p := Option.some.inj sourceD
        subst p
        have childWithin : d+1 ≤ h := by omega
        have nonroot : G.target e ≠ root := by
          intro atRoot
          rw [atRoot,root_depth_zero fair.1 q] at childD
          cases childD
        have initial : a ≤ q := (Nat.le_succ a).trans after
        have oldDepth := exact_snapshot_already_contains fair.1 initial snapshot childD childWithin
        have oldParent := (known_parent_constant fair.1 initial oldDepth).symm.trans parent
        have queued : Frame.phase h ∈ (node (r.stateAt q) (G.source e)).pending e := by
          rw [source,entry]
          simp [startLayer,interior,child]
        obtain ⟨j,ordered,u,delivered⟩ := pending_eventually_delivered fair live queued
        have childEntry := started_root_phase_admits_child fair.1 live (initial.trans ordered)
          ready (stays (after.trans ordered)) nonroot oldDepth childWithin oldParent delivered
        have atDelivery := depth_persists fair.1 ordered childD
        have decreases : h-(d+1) < measure := by omega
        obtain ⟨b,afterEntry,completed⟩ := ih (h-(d+1)) decreases rfl
          (after.trans (ordered.trans (Nat.le_succ j))) childWithin atDelivery childEntry
        have late : q ≤ b := ordered.trans ((Nat.le_succ j).trans afterEntry)
        exact ⟨b,late,completed,parent_persists fair.1 late parent,nonroot⟩
  obtain ⟨b,later,closed⟩ :=
    visit (h-0) rfl le_rfl (Nat.zero_le h) (root_depth_zero fair.1 a) rootEntry
  exact absent b later closed
```

#### root_discovery_flag_exact

The root receives a discovery exactly when there is a vertex in the next layer.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSDiscoveryFlag.lean#L347)

```lean
theorem root_discovery_flag_exact (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (closed : CompletedAt r root h b) :
    (node (r.stateAt b) root).found = true ↔ ∃ i, i ∈ frontier G root (h+1) :=
  ⟨root_flag_certifies_new_layer run live closed,fun ⟨_,new⟩ => new_layer_sets_root_flag run live closed new⟩
```

#### root_eventually_finishes

Otherwise each successive positive phase witnesses a distinct nonempty minimum-hop layer.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSRootTermination.lean#L39)

```lean
/-- On a finite graph the root must actually finish. Otherwise each
successive phase completes with a positive flag and witnesses a different
nonempty minimum-hop layer, injecting the natural numbers into the nodes. -/
theorem root_eventually_finishes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b h, RootFinishesAt r root b h := by
  classical
  by_contra! never
  have every (h : Nat) : ∃ b, CompletedAt r root h b := by
    induction h with
    | zero =>
      obtain ⟨b,completed,_⟩ := first_phase_completes_with_exact_layer fair live
      exact ⟨b,completed⟩
    | succ h ih =>
      obtain ⟨b,completed⟩ := ih
      rcases root_completion_outcome fair.1 completed with finish | next
      · exact (never b h finish).elim
      · obtain ⟨j,_,completed⟩ := root_advance_eventually_completes fair live next.2
        exact ⟨j,completed⟩
  have each (h : Nat) : ∃ i, i ∈ frontier G root (h+1) := by
    obtain ⟨b,completed⟩ := every h
    rcases root_completion_outcome fair.1 completed with finish | next
    · exact (never b h finish).elim
    · exact (root_discovery_flag_exact fair.1 live completed).mp next.1
  choose vertex inLayer using each
  have injective : Function.Injective vertex := by
    intro a b eq
    have atA := inLayer a
    have atB := inLayer b
    rw [eq] at atA
    rcases lt_trichotomy a b with less | same | greater
    · exact (atB.2 (a+1) (Nat.succ_lt_succ less) atA.1).elim
    · exact same
    · exact (atA.2 (b+1) (Nat.succ_lt_succ greater) atB.1).elim
  exact (Finite.of_injective vertex injective).false
```

#### root_finish_reaches_every_reachable_node

Finish queues and fair FIFO sends carry the decision along the registered parent edges.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFinishBroadcast.lean#L117)

```lean
/-- Every root-reachable node receives the terminal decision and enters
its own finish transition in a weakly fair stop-free execution. The proof
uses the actual registered tree, queued frames and FIFO deliveries. -/
theorem root_finish_reaches_every_reachable_node
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {b h : Nat} (finish : RootFinishesAt r root b h)
    {i : Node} {d : Nat} (walk : HopWalk G root i d) :
    ∃ j ≥ b, node (r.stateAt (j+1)) i = finishNotify G i (node (r.stateAt j) i) := by
  have finished := finish
  obtain ⟨active,t,hit,_⟩ := finished
  let closure : CompletedAt r root h b := ⟨active,t,hit⟩
  obtain ⟨a,earlier,ready⟩ := root_active_has_advance fair.1 active
  obtain ⟨exactStart,reciprocal⟩ := every_root_advance_invariant fair.1 live ready
  obtain ⟨g,within,minPath⟩ := reachable_in_terminal_old_ball fair.1 live finish walk
  have known := (exactStart i g).mpr ⟨within,minPath⟩
  have tree := recorded_in_known_tree fair.1 reciprocal known within
  have before := root_entry_has_no_later_phase fair.1 ready
  clear walk minPath known
  induction tree with
  | refl => exact ⟨b,le_rfl,finished_root_entry fair.1 finish⟩
  | @tail p c prior link ih =>
    obtain ⟨q,after,entry⟩ := ih
    obtain ⟨e,depth,source,target,flag,registeredDepth,range⟩ := link
    have nonroot : c ≠ root := by
      obtain ⟨_,installed⟩ := registered_child_has_parent fair.1 live a p e flag
      intro equal
      rw [target,equal] at installed
      have init : node (r.stateAt 0) root = start root root := fair.1.1 (.inl root)
      have zero := depth_persists fair.1 (Nat.zero_le a) (i := root) (by simp [init,start] : _ = some 0)
      obtain ⟨_,g,_,childValue⟩ := actual_parent_depth fair.1 a installed
      rw [zero] at childValue
      cases childValue
    have reg := child_registration_persists fair.1 (earlier.le.trans after) flag
    have queued : Frame.finished ∈ (node (r.stateAt (q+1)) (G.source e)).pending e := by
      rw [source,entry]
      exact finished_entry_queues_children ⟨source,reg⟩
    obtain ⟨j,late,u,delivery⟩ := pending_eventually_delivered fair live queued
    by_cases already : (node (r.stateAt j) c).mode = .done
    · obtain ⟨k,_,opened,_⟩ := nonroot_done_has_finish_entry fair.1 nonroot already
      have kAfter : b ≤ k := by
        by_contra! old
        have became : (node (r.stateAt (k+1)) c).mode = .done := by rw [opened]; rfl
        have rootDone := terminal_node_implies_root_terminal fair.1 became
        have impossible := done_persists fair.1 old rootDone
        rw [active] at impossible
        cases impossible
      exact ⟨k,kAfter,opened⟩
    · have linked : Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root c :=
        .tail prior ⟨e,depth,source,target,flag,registeredDepth,range⟩
      obtain ⟨k,old,childDone⟩ := root_completion_covers_known_tree fair.1 live before closure linked
      have idle := (child_idle_or_done_after_root_finish fair.1 finish nonroot childDone old
        ((Nat.succ_le_succ after).trans late)).resolve_right already
      obtain ⟨_,parent⟩ := registered_child_has_parent fair.1 live a p e flag
      have still := parent_persists fair.1 ((earlier.le.trans after).trans ((Nat.le_succ q).trans late)) parent
      have entered := idle_child_enters_finish fair.1 live delivery (target.symm ▸ idle) still
      rw [target] at entered
      exact ⟨j,after.trans ((Nat.le_succ q).trans late),entered⟩
```

#### fair_layered_bfs_correct

The root reaches an actual finish with every minimum-hop distance exact. Each reachable process outputs its stored parent once after that finish, and any reporting process is reachable.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutput.lean#L240)

```lean
/-- End-to-end termination and reporting on a finite graph: the root
actually finishes with the exact minimum-hop distances, and every reachable
endpoint emits its stored parent exactly once, after that root finish. -/
theorem fair_layered_bfs_correct
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b h, RootFinishesAt r root b h ∧
      (∀ i d, (node (r.stateAt b) i).depth = some d ↔ i ∈ frontier G root d) ∧
      (∀ j i p t, r.events.get? j = some (.respond i p,t) → ∃ d, HopWalk G root i d) ∧
      ∀ i d, HopWalk G root i d →
        ∃ j > b, ∃ p t, r.events.get? j = some (.respond i p,t) ∧
          p = (node (r.stateAt j) i).parent ∧
          ∀ k q u, r.events.get? k = some (.respond i q,u) → k = j := by
  obtain ⟨b,h,finished,exactState⟩ := fair_run_reaches_exact_root_finish fair live
  refine ⟨b,h,finished,exactState,(fun _ _ _ _ => response_witnesses_reachability fair.1),?_⟩
  intro i d walk
  obtain ⟨j,p,t,hit,parent,unique⟩ := reachable_node_reports_once fair live finished walk
  have after : b < j := by
    by_contra! earlier
    obtain ⟨_,_,notified,_,_,_⟩ := actor_step (fair.1.2 _ _ _ hit)
    have terminal := terminal_node_implies_root_terminal fair.1 (notified_implies_done fair.1 j i notified)
    have before := done_persists fair.1 earlier terminal
    rw [finished.1] at before
    cases before
  exact ⟨j,after,p,t,hit,parent,unique⟩
```

<a id="async-layered-bfs-messages"></a>

## section-15-4-layered-bfs-messages · Where does layered BFS save messages?

Count search traffic by physical port and the remaining sends by phase and final tree edge.

#### search_send_once_per_port

The source keeps its depth, which fixes the only possible search tag on every outgoing port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSSearchCost.lean#L20)

```lean
/-- A directed port carries at most one actual search send across all
phases, since its source depth persists and fixes the only possible tag. -/
theorem search_send_once_per_port (run : r.IsExecution (network G root))
    {e : Edge} {a b h j : Nat} {s t : Config Node Edge}
    (first : r.events.get? a = some (.send e (.search h),s))
    (second : r.events.get? b = some (.send e (.search j),t)) : a = b := by
  have left := actual_search_send_depth run first
  have right := actual_search_send_depth run second
  have tag : h = j := by
    rcases le_total a b with earlier | later
    · exact Option.some.inj ((depth_persists run earlier left).symm.trans right)
    · exact Option.some.inj (left.symm.trans (depth_persists run later right))
  subst j
  exact probe_send_unique run .search first second
```

#### answer_credit_balance

Queued answers and prior answer sends consume credit only from search deliveries on the reverse port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSAnswerCost.lean#L105)

```lean
/-- All queued and sent search answers on a port can be charged one-for-one
to actual search deliveries on its paired reverse port. -/
theorem answer_credit_balance (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    queuedAnswers e (node (r.stateAt k) (G.source e)) + occurrences r (sentOn e isAnswer) k ≤
      occurrences r (deliveredOn (G.reverse e) isSearch) k := by
  induction k with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    simp [initial,start,queuedAnswers,occurrences]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      simpa [same,occurrences,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      simp only [occurrences,hit]
      by_cases here : actor G a = G.source e
      · have localMove := actor_step step
        rw [here] at localMove
        have accounted := answer_step localMove e
        omega
      · have noSend : sentOn e isAnswer a = 0 := by
          cases a <;> simp [sentOn]
          case send d m => intro eq; exact (here (congrArg G.source eq)).elim
        rw [other_endpoint step here,noSend,Nat.add_zero]
        omega
```

#### exploration_messages_le_two_per_port

Summing over the directed ports gives an edge-linear exploration term.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSExplorationCost.lean#L64)

```lean
/-- Across an arbitrary legal prefix there are at most two exploration
messages per directed port in aggregate: one search and one answer. -/
theorem exploration_messages_le_two_per_port (run : r.IsExecution (network G root)) (k : Nat) :
    occurrences r (countSent isExploration) k ≤ 2 * Fintype.card Edge := by
  have search : (∑ e, occurrences r (sentOn e isSearch) k) ≤ Fintype.card Edge := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun e _ => search_send_count_le_one run e k)
  have answer : (∑ e, occurrences r (sentOn e isAnswer) k) ≤ Fintype.card Edge := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun e _ => answer_send_count_le_one run e k)
  rw [exploration_occurrences_add,sum_port_occurrences,sum_port_occurrences]
  omega
```

#### terminal_phase_is_eccentricity

The final empty expansion has no farther layer, and every positive predecessor phase witnessed a nonempty layer.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseLimit.lean#L27)

```lean
/-- The zero-based root terminal phase is exactly the root eccentricity
of the reachable component. The phase index is derived from actual closes. -/
theorem terminal_phase_is_eccentricity (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (finish : RootFinishesAt r root b h) :
    IsEccentricity G root h := by
  have active := finish.1
  have finished := finish
  obtain ⟨_,t,hit,done⟩ := finished
  let closed : CompletedAt r root h b := ⟨active,t,hit⟩
  have globallyExact := root_finish_certifies_shortest_hops run live hit active done
  have stateExact := (every_root_completion_exact run live closed).1
  refine ⟨?_,?_⟩
  · cases h with
    | zero => exact ⟨root,.zero,fun _ early => (Nat.not_lt_zero _ early).elim⟩
    | succ h =>
      obtain ⟨a,earlier,ready⟩ := root_active_has_advance run active
      obtain ⟨j,prior,previous⟩ := root_advance_has_previous_completion run ready
      rcases root_completion_outcome run previous with prevFinish | next
      · obtain ⟨_,u,occurred,wasDone⟩ := prevFinish
        have priorDone : (node (r.stateAt (j+1)) root).mode = .done :=
          (congrArg (fun s => (node s root).mode) (Path.poststate occurred)).trans wasDone
        have impossible := done_persists run (prior.trans earlier) priorDone
        rw [active] at impossible
        cases impossible
      · exact (root_discovery_flag_exact run live previous).mp next.1
  · intro i d layer
    have stored := (globallyExact i d).mpr layer
    have upper := ((stateExact i d).mp stored).1
    by_contra! larger
    have same : d = h+1 := by omega
    subst d
    have yes := (root_discovery_flag_exact run live closed).mpr ⟨i,layer⟩
    rw [terminal_flag_clear run finish] at yes
    cases yes
```

#### tree_ports_le_nonroot_count

Target endpoints inject the final parent ports into the nonroot nodes, even with parallel ports.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFinalTree.lean#L50)

```lean
/-- The physical port set of installed parents has at most one port per
nonroot node; parallel edge identities do not change the cardinality bound. -/
theorem tree_ports_le_nonroot_count (run : r.IsExecution (network G root)) (q : Nat) :
    (treePorts G (r.stateAt q)).card ≤ Fintype.card Node - 1 := by
  classical
  let edges := treePorts G (r.stateAt q)
  have usePort : ∀ e ∈ edges, (node (r.stateAt q) (G.target e)).parent = some e := by
    intro e mem
    exact (Finset.mem_filter.mp mem).2
  have inj : Set.InjOn G.target (↑edges : Set Edge) := by
    intro e inE d inD same
    have one := usePort e inE
    rw [same] at one
    exact Option.some.inj (one.symm.trans (usePort d inD))
  have rootDepth : (node (r.stateAt q) root).depth = some 0 := by
    have init : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    exact depth_persists run (Nat.zero_le q) (by simp [init,start])
  have inside : edges.image G.target ⊆ (Finset.univ.erase root : Finset Node) := by
    intro i member
    obtain ⟨e,has,eq⟩ := Finset.mem_image.mp member
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ i⟩
    intro atRoot
    have installed := usePort e has
    obtain ⟨_,g,_,depth⟩ := actual_parent_depth run q installed
    rw [eq,atRoot,rootDepth] at depth
    cases depth
  have cardinal := Finset.card_le_card inside
  rw [Finset.card_image_of_injOn inj,Finset.card_erase_of_mem (Finset.mem_univ root)] at cardinal
  exact cardinal
```

#### downward_send_in_final_tree

Each phase announcement or finish notification originates on a registered child port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSControlSupport.lean#L148)

```lean
/-- Downward control traffic always uses actual final-tree child ports. -/
theorem downward_send_in_final_tree (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h j : Nat} {e : Edge} {m : Frame} {t : Config Node Edge}
    (finish : RootFinishesAt r root b h) (hit : r.events.get? j = some (.send e m,t))
    (down : flowsDown m = true) :
    (node (r.stateAt b) (G.target e)).parent = some e := by
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ hit)
  change (node (r.stateAt j) (G.source e)).pending e = m :: tail at head
  have loaded : m ∈ (node (r.stateAt j) (G.source e)).pending e := by rw [head]; exact List.mem_cons_self
  have child := queued_down_control_is_child run j down loaded
  have parent := (registered_child_has_parent run live j (G.source e) e child.2).2
  exact every_installed_parent_in_final_tree run live finish parent
```

#### upward_send_in_final_tree

The completion that generated a return had a stored parent on the paired port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSControlSupport.lean#L161)

```lean
/-- Upward returns only traverse the reverse ports of final-tree edges. -/
theorem upward_send_in_final_tree (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h j tag : Nat} {e : Edge} {found : Bool} {t : Config Node Edge}
    (finish : RootFinishesAt r root b h) (hit : r.events.get? j = some (.send e (.done tag found),t)) :
    (node (r.stateAt b) (G.target (G.reverse e))).parent = some (G.reverse e) := by
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ hit)
  change (node (r.stateAt j) (G.source e)).pending e = .done tag found :: tail at head
  have loaded : reply .child tag found ∈ (node (r.stateAt j) (G.source e)).pending e := by
    rw [head]
    exact List.mem_cons_self
  obtain ⟨p,_,_,_,_,origin⟩ := pending_reply_origin run .child loaded
  have parent := origin.2.2.1
  have onReverse : (node (r.stateAt p) (G.target (G.reverse e))).parent = some (G.reverse e) := by
    rw [G.target_reverse]
    exact parent
  exact every_installed_parent_in_final_tree run live finish onReverse
```

#### return_send_count_le_one

The local queue and sends are charged to the sender’s at-most-one completion of that layer.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSReturnCost.lean#L184)

```lean
/-- A given sender can complete each active phase once, so a directed port
carries at most one actual convergecast return with that phase's tag. -/
theorem return_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (h k : Nat) :
    occurrences r (sentOn e (returnTag h)) k ≤ 1 := by
  classical
  have budget := return_credit_balance run e h k
  have atMost : (phaseCompletions r (G.source e) h k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a inA b inB
    have first := (Finset.mem_filter.mp inA).2
    have second := (Finset.mem_filter.mp inB).2
    have noEarlier {a b : Nat} (lt : a < b) (left : CompletedAt r (G.source e) h a)
        (right : CompletedAt r (G.source e) h b) : False :=
      phase_complete_deactivates run left
        (active_between run left.1 right.1 (Nat.le_succ _) lt)
    rcases lt_trichotomy a b with early | same | late
    · exact (noEarlier early first second).elim
    · exact same
    · exact (noEarlier late second first).elim
  omega
```

#### finish_send_count_le_one

A node enters terminal mode once and can queue a terminal frame only at entry.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFinishCost.lean#L131)

```lean
theorem finish_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (sentOn e isFinish) k ≤ 1 := by
  have bound := finish_credit_bound run e k
  unfold finishCredit at bound
  split at bound <;> omega
```

#### layered_bfs_message_bound

Add the edge-linear exploration count to per-phase traffic over the final tree and one final notification per tree port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L183)

```lean
/-- Prefix message bound for the actual layered BFS. The exploration part
costs at most two sends per directed port. Each final tree edge can contribute
one downward phase announcement, one upward return per phase, and one
downward finish notification. The final zero-based phase is eccentricity H. -/
theorem layered_bfs_message_bound
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {b H : Nat} (finish : RootFinishesAt r root b H) (k : Nat) :
    occurrences r (countSent (fun _ => true)) k ≤
      2 * Fintype.card Edge + (2 * (H+1) + 1) * (Fintype.card Node - 1) := by
  classical
  let tree := treePorts G (r.stateAt b)
  let reverseTree := tree.image G.reverse
  have downward (accept : Frame → Bool) (bound : Nat)
      (marked : ∀ m, accept m = true → flowsDown m = true)
      (perPort : ∀ e, occurrences r (sentOn e accept) k ≤ bound) :
      occurrences r (countSent accept) k ≤ tree.card * bound := by
    apply count_only_on_support accept tree k bound _ (fun e _ => perPort e)
    intro j _ e m t hit yes
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,downward_send_in_final_tree fair.1 live finish hit (marked m yes)⟩
  have phases := downward (fun m => (phaseNumber m).isSome) (H+1)
    (by intro m yes; cases m <;> simp_all [phaseNumber,flowsDown])
    (fun e => phase_count_bound fair finish e k)
  have fins := downward isFinish 1 (by intro m yes; cases m <;> simp_all [isFinish,flowsDown])
    (fun e => finish_send_count_le_one fair.1 e k)
  have returns : occurrences r (countSent fun m => (returnNumber m).isSome) k ≤ reverseTree.card * (H+1) := by
    apply count_only_on_support _ reverseTree k (H+1) _ (fun e _ => return_count_bound fair.1 finish e k)
    intro j _ e m t hit yes
    have shape : ∃ h f, m = .done h f := by cases m <;> simp_all [returnNumber]
    obtain ⟨h,f,rfl⟩ := shape
    have parent := upward_send_in_final_tree fair.1 live finish hit
    apply Finset.mem_image.mpr
    exact ⟨G.reverse e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,parent⟩,G.reverse_reverse e⟩
  have reversible : Function.Injective G.reverse := fun a b same => by
    have both := congrArg G.reverse same
    simpa only [G.reverse_reverse] using both
  have sizes : reverseTree.card = tree.card := Finset.card_image_of_injective _ reversible
  rw [sizes] at returns
  have treeBound := tree_ports_le_nonroot_count fair.1 b
  have exploration := exploration_messages_le_two_per_port fair.1 k
  rw [messages_partition]
  calc
    _ ≤ 2 * Fintype.card Edge + tree.card * (H+1) + tree.card * (H+1) + tree.card * 1 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add exploration phases) returns) fins
    _ = 2 * Fintype.card Edge + tree.card * (2 * (H+1) + 1) := by ring
    _ ≤ _ := Nat.add_le_add_left (by rw [Nat.mul_comm tree.card]; exact Nat.mul_le_mul_left _ treeBound) _
```

#### fair_layered_bfs_messages

Weak fairness supplies a real root finish, whose tag equals the graph eccentricity. The bound holds for every prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L229)

```lean
/-- The eccentricity-sensitive bound applies to every prefix of every
finite stop-free weakly fair run, using the actual terminal phase. -/
theorem fair_layered_bfs_messages
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      ∀ k, occurrences r (countSent (fun _ => true)) k ≤
        2 * Fintype.card Edge + (2 * (H+1) + 1) * (Fintype.card Node - 1) := by
  obtain ⟨b,H,finish⟩ := root_eventually_finishes fair live
  exact ⟨b,H,finish,terminal_phase_is_eccentricity fair.1 live finish,
    fun k => layered_bfs_message_bound fair live finish k⟩
```

<a id="async-layered-bfs-time"></a>

## section-15-4-layered-bfs-time · How long do layered BFS and its parent reports take?

Bound each round, then add the deadlines for termination and notification on the BFS tree.

#### pending_sent_by

A frame at position k is sent after at most k+1 local send intervals.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSLocalClock.lean#L63)

```lean
/-- A frame already in the local FIFO is sent within one task
deadline per preceding entry, including the frame itself. -/
theorem pending_sent_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {ell : Duration}
    (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    (ahead : List Frame) {start : Nat} {m : Frame} {tail : List Frame}
    (queued : (node (r.stateAt start) (G.source e)).pending e = ahead++m::tail) :
    ∃ j ≥ start, ∃ t, r.events.get? j = some (.send e m,t) ∧
      time (j+1) ≤ time start+(↑(ahead.length+1) : ℝ≥0)*ell.val := by
  induction ahead generalizing start tail with
  | nil =>
    obtain ⟨j,later,t,_,hit,due,_⟩ := first_send_by run live clock e cap queued
    exact ⟨j,later,t,hit,by simpa using due⟩
  | cons first rest ih =>
    have head : (node (r.stateAt start) (G.source e)).pending e = first::(rest++m::tail) := queued
    obtain ⟨j,later,t,extra,hit,due,remaining⟩ := first_send_by run live clock e cap head
    have still : (node (r.stateAt (j+1)) (G.source e)).pending e = rest++m::(tail++extra) := by
      rw [Path.poststate hit,remaining,List.append_assoc]
      rfl
    obtain ⟨k,after,u,send,deadline⟩ := ih still
    have sum : time (k+1) ≤ time start+(↑(rest.length+1) : ℝ≥0)*ell.val+ell.val := by
      have next := add_le_add_left due ((↑(rest.length+1) : ℝ≥0)*ell.val)
      exact deadline.trans (by simpa [add_assoc,add_comm,add_left_comm] using next)
    exact ⟨k,by omega,u,send,by
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using sum⟩
```

#### frontier_completes_by_of_pending_cap

A two-delivery exchange clears each outgoing wait and a local completion closes the frontier.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontierClock.lean#L68)

```lean
/-- With a uniform pending-frame delivery cap, a frontier phase completes
after at most two such intervals and its local completion-task deadline. -/
theorem frontier_completes_by_of_pending_cap
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0}
    (delivery : PendingDeliveryCap G r time delta)
    {a h : Nat} {i : Node} {s : Local Edge} {ell : Duration}
    (completeCap : bound (clockCommandTask G root i .complete) = some ell)
    (entry : node (r.stateAt a) i = startLayer G i h s) (frontier : s.depth = some h) :
    ∃ b ≥ a, CompletedAt r i h b ∧ time (b+1) ≤ time a+delta+delta+ell.val := by
  classical
  by_contra! absent
  have first : (node (r.stateAt a) i).mode = .active h := by rw [entry]; simp [startLayer,frontier]
  let limit := time a+delta+delta
  have onTime : time a ≤ limit := by unfold limit; exact (le_self_add ..).trans (le_self_add ..)
  have noEarlier (b : Nat) (due : time b ≤ limit) :
      ∀ j, a ≤ j → j < b → ¬ CompletedAt r i h j := by
    intro j lower upper completed
    exact (not_lt_of_ge ((clock.mono upper).trans (due.trans (le_self_add ..)))) (absent j lower completed)
  have witness (e : Edge) :
      ∃ q ≥ a, time q ≤ limit ∧ waiting .search (node (r.stateAt q) i) e = false := by
    by_cases eligible : searchEligible G i s e
    · have queued : Frame.search h ∈ (node (r.stateAt a) (G.source e)).pending e := by
        rw [eligible.1,entry]
        simp [startLayer,frontier,eligible]
      obtain ⟨j,after,_,search,bySend⟩ := delivery e a _ queued
      obtain ⟨found,replyQueued⟩ := delivered_search_queues_answer run live search
      obtain ⟨k,later,t,replyHit,byReply⟩ := delivery (G.reverse e) (j+1) _ replyQueued
      have afterReply : a ≤ k := after.trans ((Nat.le_succ j).trans later)
      have due : time (k+1) ≤ limit := by
        unfold limit
        exact byReply.trans (add_le_add bySend le_rfl)
      have beforeReply := active_stays_until_completion run afterReply first
        (noEarlier k ((clock.mono (Nat.le_succ _)).trans due))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [eligible.1]
        exact beforeReply.1
      have cleared := delivered_reply_clears_wait run live .search (e := e) (found := found)
        (t := t) replyHit pre
      rw [eligible.1] at cleared
      exact ⟨k+1,afterReply.trans (Nat.le_succ k),due,cleared⟩
    · refine ⟨a,le_rfl,onTime,?_⟩
      rw [entry]
      simp [waiting,startLayer,frontier,eligible]
  choose cut after timed cleared using witness
  obtain ⟨b,afterB,upper,due⟩ := finite_boundary_max onTime cut timed
  have untilB := noEarlier b due
  have active := (active_stays_until_completion run afterB first untilB).1
  have allReady : localDone G i (node (r.stateAt b) i) := by
    intro e _
    have atCut := (active_stays_until_completion run (after e) first (fun j lo hi =>
      untilB j lo (hi.trans_le (upper e)))).1
    have preserve := active_stays_until_completion run (upper e) atCut
      (fun j lo hi => untilB j ((after e).trans lo) hi)
    have childClear : waiting .child (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,frontier]
    exact ⟨preserve.2 .search e (cleared e),
      (active_stays_until_completion run afterB first untilB).2 .child e childClear⟩
  obtain ⟨j,later,done,deadline⟩ := active_completes_by run live clock i completeCap active allReady
  exact (not_lt_of_ge (deadline.trans (add_le_add due le_rfl))) (absent j (afterB.trans later) done)
```

#### interior_completes_by_of_child_completions

After the children complete, their queued returns take one service interval, followed by a local completion.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSInteriorClock.lean#L16)

```lean
/-- If every registered child in an interior phase completes by one
absolute time, then the parent finishes by that time plus one return
delivery and one completion-task deadline. -/
theorem interior_completes_by_of_child_completions
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0}
    (delivery : PendingDeliveryCap G r time delta)
    {a h : Nat} {i : Node} {s : Local Edge} {ell : Duration} {limit : ℝ≥0}
    (completeCap : bound (clockCommandTask G root i .complete) = some ell)
    (entry : node (r.stateAt a) i = startLayer G i h s) (interior : s.depth ≠ some h)
    (startOnTime : time a ≤ limit)
    (children : ∀ e, childPort G i s e →
      ∃ b ≥ a, CompletedAt r (G.target e) h b ∧
        (node (r.stateAt b) (G.target e)).parent = some e ∧ G.target e ≠ root ∧
        time (b+1) ≤ limit) :
    ∃ b ≥ a, CompletedAt r i h b ∧ time (b+1) ≤ limit+delta+ell.val := by
  classical
  by_contra! absent
  have first : (node (r.stateAt a) i).mode = .active h := by rw [entry]; simp [startLayer,interior]
  have noEarlier (b : Nat) (due : time b ≤ limit+delta) :
      ∀ j, a ≤ j → j < b → ¬ CompletedAt r i h j := by
    intro j lower upper completed
    exact (not_lt_of_ge ((clock.mono upper).trans (due.trans (le_self_add ..)))) (absent j lower completed)
  have witness (e : Edge) :
      ∃ q ≥ a, time q ≤ limit+delta ∧ waiting .child (node (r.stateAt q) i) e = false := by
    by_cases child : childPort G i s e
    · obtain ⟨j,after,closed,parent,nonroot,byChild⟩ := children e child
      have queued := child_completion_queues_return run nonroot closed parent
      obtain ⟨k,later,t,returned,byReturn⟩ := delivery (G.reverse e) (j+1) _ queued
      have afterReply : a ≤ k := after.trans ((Nat.le_succ j).trans later)
      have due : time (k+1) ≤ limit+delta := by
        exact byReturn.trans (add_le_add byChild le_rfl)
      have beforeReply := active_stays_until_completion run afterReply first
        (noEarlier k ((clock.mono (Nat.le_succ _)).trans due))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [child.1]
        exact beforeReply.1
      have cleared := delivered_reply_clears_wait run live .child (e := e)
        (found := (node (r.stateAt j) (G.target e)).found) (t := t) returned pre
      rw [child.1] at cleared
      exact ⟨k+1,afterReply.trans (Nat.le_succ k),due,cleared⟩
    · refine ⟨a,le_rfl,startOnTime.trans (le_self_add ..),?_⟩
      rw [entry]
      simp [waiting,startLayer,interior,child]
  choose cut after timed cleared using witness
  obtain ⟨b,afterB,upper,due⟩ := finite_boundary_max (startOnTime.trans (le_self_add ..)) cut timed
  have untilB := noEarlier b due
  have active := (active_stays_until_completion run afterB first untilB).1
  have allReady : localDone G i (node (r.stateAt b) i) := by
    intro e _
    have atCut := (active_stays_until_completion run (after e) first (fun j lo hi =>
      untilB j lo (hi.trans_le (upper e)))).1
    have preserve := active_stays_until_completion run (upper e) atCut
      (fun j lo hi => untilB j ((after e).trans lo) hi)
    have searchClear : waiting .search (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,interior]
    exact ⟨(active_stays_until_completion run afterB first untilB).2 .search e searchClear,
      preserve.2 .child e (cleared e)⟩
  obtain ⟨j,later,done,deadline⟩ := active_completes_by run live clock i completeCap active allReady
  exact (not_lt_of_ge (deadline.trans (add_le_add due le_rfl))) (absent j (afterB.trans later) done)
```

#### root_advance_completes_by

The full phase budget starts before the root enters the active phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClockBound.lean#L129)

```lean
/-- The elapsed time from an advance boundary includes one begin-task
deadline and the corresponding round duration. -/
theorem root_advance_completes_by
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b ≥ a, CompletedAt r root h b ∧ time (b+1) ≤ time a+ell.val+roundDuration h delta ell.val := by
  obtain ⟨j,after,t,began,pre,due⟩ := root_begins_by run live clock beginCap ready
  obtain ⟨b,late,completed,byPhase⟩ :=
    begun_root_phase_completes_by run live clock delivery completeCap began pre
  exact ⟨b,after.trans late.le,completed,byPhase.trans (add_le_add due le_rfl)⟩
```

#### root_completion_within_cumulative_budget

Earlier phase closures can be recovered from the execution and satisfy the inductive budgets.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L41)

```lean
/-- Every actual root close of phase h has the cumulative deadline for
phases zero through h, including each actual root begin. -/
theorem root_completion_within_cumulative_budget
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    {b h : Nat} (closed : CompletedAt r root h b) :
    time (b+1) ≤ phaseSeriesBudget (h+1) delta ell.val := by
  induction h generalizing b with
  | zero =>
    have initial : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    have ready : (node (r.stateAt 0) root).mode = .advance 0 := by simp [initial,start]
    obtain ⟨j,_,did,deadline⟩ :=
      root_advance_completes_by run live clock delivery beginCap completeCap ready
    have eq := same_phase_completion_unique run did closed
    subst j
    rw [phaseSeriesBudget_succ]
    simpa [clock.origin,phaseSeriesBudget] using deadline
  | succ h ih =>
    obtain ⟨a,earlier,ready⟩ := root_active_has_advance run closed.1
    obtain ⟨p,previous,old⟩ := root_advance_has_previous_completion run ready
    have previousDeadline := ih old
    rcases root_completion_outcome run old with finished | next
    · obtain ⟨_,t,hit,done⟩ := finished
      have firstDone : (node (r.stateAt (p+1)) root).mode = .done :=
        (congrArg (fun s => (node s root).mode) (Path.poststate hit)).trans done
      have impossible := done_persists run (previous.trans earlier) firstDone
      rw [closed.1] at impossible
      cases impossible
    · obtain ⟨j,_,did,deadline⟩ :=
        root_advance_completes_by run live clock delivery beginCap completeCap next.2
      have eq := same_phase_completion_unique run did closed
      subst j
      rw [phaseSeriesBudget_succ]
      exact deadline.trans (add_le_add (add_le_add previousDeadline le_rfl) le_rfl)
```

#### layered_bfs_root_finish_time

Weak fairness supplies termination, and the terminal tag is the root eccentricity.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L82)

```lean
/-- In the explicit service-cap model, a fair finite layered BFS execution
reaches an actual certified root finish within the quadratic phase budget. -/
theorem layered_bfs_root_finish_time
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      time (b+1) ≤ phaseSeriesBudget (H+1) delta ell.val := by
  obtain ⟨b,H,finish⟩ := root_eventually_finishes fair live
  refine ⟨b,H,finish,terminal_phase_is_eccentricity fair.1 live finish,?_⟩
  obtain ⟨active,t,hit,_⟩ := finish
  exact root_completion_within_cumulative_budget fair.1 live clock delivery beginCap completeCap
    ⟨active,t,hit⟩
```

#### terminal_notification_by_depth

Induction on exact depth gives one service interval per tree edge.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutputClock.lean#L15)

```lean
/-- After the root finishes, the notification reaches a node of
minimum-hop depth d within d pending-delivery intervals. -/
theorem terminal_notification_by_depth
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0}
    (delivery : PendingDeliveryCap G r time delta)
    {b h : Nat} (finish : RootFinishesAt r root b h)
    {i : Node} {d : Nat} (shortest : i ∈ frontier G root d) :
    ∃ j ≥ b, node (r.stateAt (j+1)) i = finishNotify G i (node (r.stateAt j) i) ∧
      time (j+1) ≤ time (b+1)+(d : ℝ≥0)*delta := by
  have frozen := finish
  obtain ⟨active,t,hit,_⟩ := frozen
  let closure : CompletedAt r root h b := ⟨active,t,hit⟩
  obtain ⟨a,earlier,ready⟩ := root_active_has_advance run active
  obtain ⟨exactStart,reciprocal⟩ := every_root_advance_invariant run live ready
  obtain ⟨g,within,eqLayer⟩ := reachable_in_terminal_old_ball run live finish shortest.1
  have same : g = d := le_antisymm
    (Nat.le_of_not_gt (fun lt => eqLayer.2 d lt shortest.1))
    (Nat.le_of_not_gt (fun lt => shortest.2 g lt eqLayer.1))
  subst g
  have known := (exactStart i d).mpr ⟨within,shortest⟩
  have tree := recorded_in_known_tree run reciprocal known within
  have before := root_entry_has_no_later_phase run ready
  clear shortest eqLayer within
  induction tree generalizing d with
  | refl =>
    have original : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    have zero : (node (r.stateAt a) root).depth = some 0 :=
      depth_persists run (Nat.zero_le a) (by simp [original,start])
    have equal := Option.some.inj (known.symm.trans zero)
    subst d
    exact ⟨b,le_rfl,finished_root_entry run finish,by simp⟩
  | @tail p c prior link ih =>
    obtain ⟨e,record,source,target,flag,atDepth,range⟩ := link
    obtain ⟨_,installed⟩ := registered_child_has_parent run live a p e flag
    obtain ⟨_,n,parentDepth,childDepth⟩ := actual_parent_depth run a installed
    rw [source] at parentDepth
    rw [target,known] at childDepth
    have oneMore : d = n+1 := Option.some.inj childDepth
    obtain ⟨q,after,entry,due⟩ := ih parentDepth
    have reg := child_registration_persists run (earlier.le.trans after) flag
    have queued : Frame.finished ∈ (node (r.stateAt (q+1)) (G.source e)).pending e := by
      rw [source,entry]
      exact finished_entry_queues_children ⟨source,reg⟩
    obtain ⟨j,late,u,event,wire⟩ := delivery e (q+1) _ queued
    have byDepth : time (j+1) ≤ time (b+1)+(d : ℝ≥0)*delta := by
      rw [oneMore,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact wire.trans (add_le_add due le_rfl)
    have nonroot : c ≠ root := by
      intro equal
      have original : node (r.stateAt 0) root = start root root := run.1 (.inl root)
      have zero : (node (r.stateAt a) root).depth = some 0 :=
        depth_persists run (Nat.zero_le a) (by simp [original,start])
      rw [equal,zero] at known
      have eq := Option.some.inj known
      omega
    by_cases already : (node (r.stateAt j) c).mode = .done
    · obtain ⟨k,old,opened,_⟩ := nonroot_done_has_finish_entry run nonroot already
      have kAfter : b ≤ k := by
        by_contra! early
        have became : (node (r.stateAt (k+1)) c).mode = .done := by rw [opened]; rfl
        have rootDone := terminal_node_implies_root_terminal run became
        have impossible := done_persists run early rootDone
        rw [active] at impossible
        cases impossible
      exact ⟨k,kAfter,opened,(clock.mono (Nat.succ_le_succ old.le)).trans byDepth⟩
    · have linked : Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root c :=
        .tail prior ⟨e,record,source,target,flag,atDepth,range⟩
      obtain ⟨k,old,childDone⟩ := root_completion_covers_known_tree run live before closure linked
      have idle := (child_idle_or_done_after_root_finish run finish nonroot childDone old
        ((Nat.succ_le_succ after).trans late)).resolve_right already
      have still := parent_persists run ((earlier.le.trans after).trans ((Nat.le_succ q).trans late)) installed
      have entered := idle_child_enters_finish run live event (target.symm ▸ idle) still
      rw [target] at entered
      exact ⟨j,after.trans ((Nat.le_succ q).trans late),entered,byDepth⟩
```

#### local_queue_length_le_port_budget

An actual port can send at most one search, answer and finish, and an announcement and return per possible phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSQueueClock.lean#L92)

```lean
/-- The actual local outgoing queues require at most one entry for each
search, answer, and finish class, and one announcement and return per
possible phase tag. The bound follows from distinct future sends. -/
theorem local_queue_length_le_port_budget
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {ell : Duration}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some ell)
    {b H : Nat} (finish : RootFinishesAt r root b H) (a : Nat) (e : Edge) :
    ((node (r.stateAt a) (G.source e)).pending e).length ≤ 2*(H+1)+3 := by
  obtain ⟨k,_,count⟩ := pending_prefix_forces_send_increase fair.1 live clock e (sendCap e)
    ((node (r.stateAt a) (G.source e)).pending e) (a := a) (rest := []) (by simp)
  have budget := port_sends_le_terminal_budget fair finish e k
  omega
```

#### layered_bfs_reports_within_time_of_wire

Combine the queued-frame deadline, actual phase termination and per-depth terminal dissemination.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSQueueClock.lean#L127)

```lean
/-- The wire-cap model gives the same terminal phase and a deadline for
every reachable parent report, using the proved local queue bound. -/
theorem layered_bfs_reports_within_time_of_wire
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {d : ℝ≥0} {ell wireSend : Duration} (wire : WireDeliveryCap r time d)
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some wireSend)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    (outputCap : ∀ i, bound (clockOutputTask G root i) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      let delta := (↑(2*(H+1)+3) : ℝ≥0)*wireSend.val+d
      time (b+1) ≤ phaseSeriesBudget (H+1) delta ell.val ∧
      ∀ i depth, i ∈ frontier G root depth →
        ∃ j p t, r.events.get? j = some (.respond i p,t) ∧
          time (j+1) ≤ phaseSeriesBudget (H+1) delta ell.val+(depth : ℝ≥0)*delta+ell.val := by
  obtain ⟨b,H,finish,eccentricity,rootDue⟩ :=
    layered_bfs_root_finish_time_of_wire fair live clock wire sendCap beginCap completeCap
  let delta := (↑(2*(H+1)+3) : ℝ≥0)*wireSend.val+d
  refine ⟨b,H,finish,eccentricity,rootDue,?_⟩
  intro i depth shortest
  have queueLimit := local_queue_length_le_port_budget fair live clock sendCap finish
  have delivery : PendingDeliveryCap G r time delta :=
    pending_cap_from_wire fair.1 live clock _ sendCap wire queueLimit
  obtain ⟨a,_,entry,notificationDue⟩ :=
    terminal_notification_by_depth fair.1 live clock delivery finish shortest
  have notified : (node (r.stateAt (a+1)) i).notified = true := by rw [entry]; rfl
  obtain ⟨j,p,t,hit,reportDue⟩ := notified_reports_by fair.1 live clock (outputCap i) notified
  exact ⟨j,p,t,hit,reportDue.trans (add_le_add (notificationDue.trans (add_le_add rootDue le_rfl)) le_rfl)⟩
```

<a id="async-hybrid-bfs-block"></a>

## section-15-4-hybrid-bfs-block · How can asynchronous search add more than one BFS layer at a time?

Bound the within-block search, then prove exact distances and parent ports after its messages drain.

#### seed

A node at the old radius can advertise on each outgoing port with one hop still available.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L44)

```lean
/-- Seed only from the exact old frontier. Other activations come from
receiving a bounded search while this block is in flight. -/
def seed (G : Wiring Node Edge) (i : Node) (b : Block) (s : Local Edge) : Local Edge :=
  if s.distance = some b.base then {s with pending := advertise G i b b.base s.pending} else s
```

#### receive

The phase tag, the new depth interval and strict improvement govern each update and advertisement.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L49)

```lean
/-- A search is accepted on the current block tag, inside the new
distance interval, and only for a strict improvement. A later shorter
route changes the parent and immediately advertises the improved label. -/
def receive (G : Wiring Node Edge) (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) : Local Edge :=
  let candidate := frame.distance + 1
  if frame.base = b.base ∧ b.base < candidate ∧ candidate ≤ b.limit ∧
      Better candidate s.distance then
    { distance := some candidate
      parent := some e
      pending := advertise G i b candidate s.pending }
  else s
```

#### work_sound_at

Induct through the endpoint and FIFO parts of sends and receives.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkSafety.lean#L166)

```lean
/-- Every stored or in-flight label has a rooted walk of the advertised
length. Every packet retains the block tag, even across unrelated traffic. -/
theorem work_sound_at (run : r.IsExecution (network G b old parents))
    (exactOld : ∀ i n, old i = some n → n ≤ b.base ∧ i ∈ frontier G root n) (k : Nat) :
    WorkSound G root b (r.stateAt k) := by
  induction k with
  | zero => exact initial_sound _ run.1 exactOld
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact step_preserves_sound (run.2 _ _ _ hit) ih
```

#### work_port_cost

The two-way account includes remaining local opportunities, pending frames and frames on the wire.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkBudget.lean#L61)

```lean
/-- The per-port budget charges every actual send. Two units of the
local budget pay for the send and its matching physical receive. -/
theorem work_port_cost (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (e : Edge) (k : Nat) :
    sendsOn r e k + localBudget G b (r.stateAt k) e ≤ b.width ∧
      trafficOn r e k + 2*localBudget G b (r.stateAt k) e +
        (transit (r.stateAt k) e).length ≤ 2*b.width := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) (G.source e) = initial G b old parents (G.source e) :=
      run.1 (.inl (G.source e))
    have empty : transit (r.stateAt 0) e = [] := run.1 (.inr e)
    have bound := initial_port_budget (G := G) old parents (G.source e) e (oldWithin _)
    have prior : localBudget G b (r.stateAt 0) e ≤ b.width := by
      simpa [localBudget,start] using bound
    simp only [sendsOn,trafficOn,Word.rank,Nat.zero_add,empty,List.length_nil,Nat.add_zero]
    omega
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [sendsOn,trafficOn,Word.rank,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | invoke _ x | internal _ x | respond _ x => exact x.elim
      | stop i => exact (live k i t hit).elim
      | send d m =>
        have charge := send_budget_step move e
        by_cases same : d = e
        · subst d
          have sent : sendsOn r e (k+1) = sendsOn r e k+1 := by
            simp [sendsOn,Word.rank,hit]
          have traffic : trafficOn r e (k+1) = trafficOn r e k+1 := by
            simp [trafficOn,Word.rank,hit,trafficPort]
          rw [sent,traffic,sent_appends move,List.length_append]
          simp only [ite_true,List.length_singleton] at charge ⊢
          omega
        · have sent : sendsOn r e (k+1) = sendsOn r e k := by
            simp [sendsOn,Word.rank,hit,same]
          have traffic : trafficOn r e (k+1) = trafficOn r e k := by
            simp [trafficOn,Word.rank,hit,trafficPort,same]
          rw [sent,traffic,channel_unchanged move (by simp [trafficPort,same])]
          simp only [ite_eq_right same,Nat.add_zero] at charge
          rw [charge]
          exact ih
      | receive d m =>
        have charge := receive_budget_step move e
        have sent : sendsOn r e (k+1) = sendsOn r e k := by
          simp [sendsOn,Word.rank,hit]
        by_cases same : d = e
        · subst d
          have traffic : trafficOn r e (k+1) = trafficOn r e k+1 := by
            simp [trafficOn,Word.rank,hit,trafficPort]
          have queue := congrArg List.length (received_removes move)
          simp only [List.length_cons] at queue
          rw [sent,traffic]
          omega
        · have traffic : trafficOn r e (k+1) = trafficOn r e k := by
            simp [trafficOn,Word.rank,hit,trafficPort,same]
          rw [sent,traffic,channel_unchanged move (by simp [trafficPort,same])]
          omega
```

#### work_message_bound

The cap holds for every finite prefix of a stop-free block.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkBudget.lean#L157)

```lean
/-- At most width times the number of directed ports actual exploration
sends occur in any finite prefix of a stop-free block. -/
theorem work_message_bound (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge*b.width := by
  rw [work_total_sends_eq_ports]
  calc
    (∑ e : Edge, sendsOn r e k) ≤ ∑ _e : Edge, b.width := by
      apply Finset.sum_le_sum
      intro e _
      exact (Nat.le_add_right _ _).trans (work_port_cost run live oldWithin e k).1
    _ = Fintype.card Edge*b.width := by simp
```

#### fair_work_drains

The constant suffix cannot leave any local send or delivery task continuously enabled.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkQuiet.lean#L41)

```lean
/-- A fair stop-free block has a finite settled boundary with no work
at either end of a port or in transit on any physical channel. -/
theorem fair_work_drains (fair : r.IsFairExecution (tasks G b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, WorkDrained G (r.stateAt cut) ∧ ∀ k ≥ cut, r.events.get? k = none := by
  obtain ⟨cut,done⟩ := work_eventually_stops_moving fair.1 live oldWithin
  have constant (k : Nat) (later : cut ≤ k) : r.stateAt k = r.stateAt cut := by
    induction later with
    | refl => rfl
    | @step n le ih => simp [Path.stateAt,done n le,ih]
  have disabled (c : (tasks G b old parents).Task) :
      ¬ (tasks G b old parents).Enabled c (r.stateAt cut) := by
    intro enabled
    rcases fair.2 c with progress | off
    · obtain ⟨j,later,a,t,hit,_⟩ := progress cut
      rw [done j later] at hit
      contradiction
    · obtain ⟨j,later,disabled⟩ := off cut
      exact disabled ((constant j later).symm ▸ enabled)
  refine ⟨cut,?_ ,done⟩
  intro e
  exact ⟨Classical.byContradiction (fun pending =>
    disabled _ (send_enabled e (nodes_running fair.1 live cut _) pending)),
    Classical.byContradiction (fun wire => disabled _ (link_enabled e wire))⟩
```

#### work_advertised_at

A source improvement queues a frame, and its actual receipt satisfies the edge bound.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkComplete.lean#L137)

```lean
/-- Each current in-block label has either been advertised successfully
to a neighbor or still has a corresponding local or in-flight frame. -/
theorem work_advertised_at (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (k : Nat) :
    Advertised G b (r.stateAt k) := by
  induction k with
  | zero => exact initial_advertised run.1 oldWithin
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have legal := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | invoke _ x | internal _ x | respond _ x => exact x.elim
      | stop i => exact (live k i t hit).elim
      | send e m => exact advertised_after_send legal ih
      | receive e m => exact advertised_after_receive legal (nodes_running run live k _) ih
```

#### fair_block_exact_with_parents

A fair block drains with exact distances through the new radius and actual shortest-path parent ports for each added node.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkParents.lean#L93)

```lean
/-- A single fair asynchronous block reaches the new exact ball with
shortest-path parent ports for every node added by the block. -/
theorem fair_block_exact_with_parents (fair : r.IsFairExecution (tasks G b old parents))
    (live : NoStops r)
    (exactOld : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d) :
    ∃ k, WorkDrained G (r.stateAt k) ∧ (∀ j ≥ k, r.events.get? j = none) ∧
      (∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d) ∧
      ∀ i d, b.base < d → (node (r.stateAt k) i).search.distance = some d →
        ∃ e p, (node (r.stateAt k) i).search.parent = some e ∧ G.target e = i ∧ p+1 = d ∧
          (node (r.stateAt k) (G.source e)).search.distance = some p := by
  obtain ⟨k,drained,quiet,exactCut⟩ := fair_block_exact fair live exactOld
  exact ⟨k,drained,quiet,exactCut,fun _ _ new stored =>
    new_parent_is_shortest_at_exact_boundary fair.1 live
      (fun i d => (exactOld i d).mp) exactCut new stored⟩
```

<a id="async-hybrid-bfs-report"></a>

## section-15-4-hybrid-bfs-report · How can the root certify a full hybrid BFS block?

Follow work credits and wake messages to the root report, then check its physical search state.

#### actual_exact_credit

Induction covers all actual endpoint and FIFO actions, including the root’s start and report.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlAccounting.lean#L36)

```lean
/-- Wake and search both use the same accounting. At every live boundary
each unit of outstanding work is represented in exactly one of the
physical, withheld, pending acknowledgment, or returning locations. -/
theorem actual_exact_credit {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    ∀ e, (node (r.stateAt n) (G.source e)).outstanding e = credit G (r.stateAt n) e := by
  induction n with
  | zero => exact (initial_credit _ run.1).balanced
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | stop i => exact (live n i t hit).elim
      | invoke _ x => exact x.elim
      | respond i x => cases x; exact report_credit move ih
      | internal i cmd =>
        cases cmd with
        | begin => exact begin_credit move ih
        | release => exact disengage_credit move (actual_parent_target run n) ih
      | send d frame =>
        cases frame with
        | work job => exact work_send_credit move ih
        | acknowledgment => exact ack_send_credit move ih
      | receive d frame =>
        cases frame with
        | work job => exact work_receive_credit move (actual_running run live n _) ih
        | acknowledgment => exact ack_receive_credit move ih
```

#### actual_engagement_wellFounded

The receiver adds a parent only when it is unengaged and has no engagement children.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTree.lean#L40)

```lean
theorem actual_engagement_wellFounded {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    WellFounded (holdsCreditFor G (r.stateAt n)) := by
  induction n with
  | zero => exact (initial_credit _ run.1).acyclic
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      let s := r.stateAt n
      have retainedOrNew (p i : Node) (after : holdsCreditFor G t p i) :
          holdsCreditFor G s p i ∨
          ∃ d job, a = .receive d (.work job) ∧ G.source d = p ∧ G.target d = i ∧
            ¬ owns root i (node s i) := by
        obtain ⟨e,source,held⟩ := after
        by_cases here : actor G a = i
        · subst i
          rcases local_parent_retained_or_received (actor_step move) held with
            prior | ⟨job,event,target,idle⟩
          · exact Or.inl ⟨e,source,prior⟩
          · exact Or.inr ⟨e,job,event,source,target,idle⟩
        · rw [other_endpoint move here] at held
          exact Or.inl ⟨e,source,held⟩
      by_cases newLeaf : ∃ d job, a = .receive d (.work job) ∧
          ¬ owns root (G.target d) (node s (G.target d))
      · obtain ⟨d,job,rfl,idle⟩ := newLeaf
        apply wf_attach_leaf (leaf := G.target d) (parent := G.source d) ih
        · rintro child ⟨e,source,held⟩
          have target := actual_parent_target run n child e held
          have balanced := actual_exact_credit run live n e
          unfold credit at balanced
          rw [target,held] at balanced
          simp only [ite_true] at balanced
          have inactive : ¬ owns root (G.source e) (node s (G.source e)) := source.symm ▸ idle
          have zero := (actual_inactivity run n _ inactive e rfl).2.2
          omega
        · intro same
          have head := remove_frame move
          have balanced := actual_exact_credit run live n d
          unfold credit at balanced
          rw [head,List.countP_cons] at balanced
          simp only [isWork,ite_true] at balanced
          have inactive : ¬ owns root (G.source d) (node s (G.source d)) := same.symm ▸ idle
          have zero := (actual_inactivity run n _ inactive d rfl).2.2
          omega
        · intro p i edge
          rcases retainedOrNew p i edge with unchanged | ⟨e,other,event,source,target,_⟩
          · exact Or.inl unchanged
          · cases event
            exact Or.inr ⟨source.symm,target.symm⟩
      · apply wf_subrelation ih
        intro p i edge
        rcases retainedOrNew p i edge with kept | ⟨d,job,event,_,target,idle⟩
        · exact kept
        · exact (newLeaf ⟨d,job,event,target.symm ▸ idle⟩).elim
```

#### actual_report_no_work

The real root report has no pending wakes or searches anywhere and no work left on a physical link.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTree.lean#L113)

```lean
theorem actual_report_no_work {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ (node (r.stateAt n) root).search.started = true ∧
      ∀ e, (node (r.stateAt n) (G.source e)).wakePending e = false ∧
        (node (r.stateAt n) (G.source e)).search.work.pending e = [] ∧
        (transit (r.stateAt n) e).countP isWork = 0 := by
  have move := run.2 _ _ _ report
  have localReport : localStep G root b old parents i (node (r.stateAt n) i) (.respond i ()) (node t i) :=
    actor_step move
  obtain ⟨_,isRoot,_,started,_,_,_⟩ := localReport
  subst i
  exact ⟨rfl,started,actual_report_no_work_if_credit move (actual_credits run live n)⟩
```

#### report_old_tree_started

No wake remains queued or in transit, and the root has started. Induct through its old parent tree.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlWake.lean#L195)

```lean
theorem report_old_tree_started {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t))
    {v : Node} (inTree : Relation.ReflTransGen (TreeEdge G parents) root v) :
    (node (r.stateAt n) v).search.started = true := by
  obtain ⟨_,rootStart,drained⟩ := actual_report_no_work run live report
  induction inTree with
  | refl => exact rootStart
  | @tail p j _ link ih =>
    obtain ⟨e,source,target,registered⟩ := link
    have prior : (node (r.stateAt n) (G.source e)).search.started = true := source.symm ▸ ih
    have progress := wake_obligation run live n e (target.symm ▸ registered) prior
    obtain ⟨notWaiting,_,noWire⟩ := drained e
    rcases progress with waiting | queued | started
    · rw [notWaiting] at waiting
      contradiction
    · exact (no_work_members noWire queued).elim
    · exact target ▸ started
```

#### step_projects

Combine endpoint and channel projections into a legal eager work transition or an unchanged projected state.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlErasure.lean#L169)

```lean
/-- Each detector transition either is a legal underlying network step
or leaves the complete underlying network state unchanged. -/
theorem step_projects {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root block old parents).step s a t)
    (valid : ∀ i, FrontierInvariant block old i (node s i)) :
    match searchAction a with
    | none => projectConfig G block old t = projectConfig G block old s
    | some b => (HybridBFS.network G block old parents).step (projectConfig G block old s) b (projectConfig G block old t) := by
  cases kept : searchAction a with
  | none =>
    funext c
    cases c with
    | inl i =>
      change (projectWork G block old i (node t i)) = (projectWork G block old i (node s i))
      simpa only [kept] using endpoint_projection i (step.2 (.inl i)) (valid i)
    | inr e =>
      change (transit t e).filterMap searchFrame = (transit s e).filterMap searchFrame
      simpa only [kept] using channel_projection e (step.2 (.inr e))
  | some b =>
    constructor
    · intro absent
      apply step.1
      apply (familyRole_absent_iff _ _).mpr
      intro c
      have componentAbsent := (familyRole_absent_iff _ _).mp absent c
      rw [PointToPoint.family_role] at componentAbsent ⊢
      exact (work_role c kept).trans componentAbsent
    · intro c
      cases c with
      | inl i =>
        change Participates (HybridBFS.process G block old parents i) (projectWork G block old i (node s i)) b (projectWork G block old i (node t i))
        simpa only [kept] using endpoint_projection i (step.2 (.inl i)) (valid i)
      | inr e =>
        change Participates (PointToPoint.fifo e : Automaton (List HybridBFS.Frame) (HybridBFS.Act Node Edge))
          ((transit s e).filterMap searchFrame) b ((transit t e).filterMap searchFrame)
        simpa only [kept] using channel_projection e (step.2 (.inr e))
```

#### actual_prefix_projects

Induct over actual events to get a legal finite stop-free search execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlReport.lean#L48)

```lean
/-- A finite prefix of the actual controlled run projects to a legal
prefix with all wake and acknowledgment actions erased. -/
theorem actual_prefix_projects (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    ∃ labels, Execution (HybridBFS.network G b old parents)
      (projectConfig G b old r.start) labels (projectConfig G b old (r.stateAt n)) ∧
        ∀ i, .stop i ∉ labels := by
  induction n with
  | zero => exact ⟨[],.nil _,by simp⟩
  | succ n ih =>
    obtain ⟨labels,prefixRun,nonstop⟩ := ih
    cases hit : r.events.get? n with
    | none =>
      refine ⟨labels,?_,nonstop⟩
      simpa [Path.stateAt,hit] using prefixRun
    | some event =>
      obtain ⟨a,t⟩ := event
      have projected := step_projects (run.2 _ _ _ hit) (actual_frontier_invariant run n)
      rw [Path.poststate hit]
      cases kept : searchAction a with
      | none =>
        simp only [kept] at projected
        exact ⟨labels,projected.symm ▸ prefixRun,nonstop⟩
      | some search =>
        simp only [kept] at projected
        refine ⟨labels++[search],prefixRun.snoc projected,?_⟩
        intro i stopped
        rw [List.mem_append,List.mem_singleton] at stopped
        rcases stopped with before | current
        · exact nonstop i before
        · exact live n i t ((erasure_does_not_introduce_stop (current ▸ kept)) ▸ hit)
```

#### report_projects_to_drained

Every known frontier node is awake and all physical work queues have drained.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlReport.lean#L90)

```lean
theorem report_projects_to_drained (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d → i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ (∀ v, project G b old v (node (r.stateAt n) v) = (node (r.stateAt n) v).search.work) ∧
      WorkDrained G (projectConfig G b old (r.stateAt n)) := by
  obtain ⟨atRoot,_,drained⟩ := actual_report_no_work run live report
  have physical (v : Node) :
      project G b old v (node (r.stateAt n) v) = (node (r.stateAt n) v).search.work := by
    by_cases frontier : old v = some b.base
    · have inTree := recorded_old_vertex_in_tree oldExact oldParents frontier
      have started := report_old_tree_started run live report inTree
      simp [project,DelayedSeed.project,frontier,started]
    · simp [project,DelayedSeed.project,frontier]
  refine ⟨atRoot,physical,?_⟩
  intro e
  obtain ⟨_,pending,wire⟩ := drained e
  change (project G b old (G.source e) (node (r.stateAt n) (G.source e))).pending e = [] ∧
    (transit (r.stateAt n) e).filterMap searchFrame = []
  rw [physical]
  exact ⟨pending,no_search_frames wire⟩
```

#### actual_report_exact_with_parents

Apply the eager block’s drained-state theorem to its projected prefix and read the physical state.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlReport.lean#L112)

```lean
/-- The root's real report certifies exact depths through the next
radius and the actual minimum-hop parent of every new endpoint. The
result uses a legal finite work projection, so requires no fairness
assumption for this safety direction. -/
theorem actual_report_exact_with_parents (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧
      (∀ j d, (node (r.stateAt n) j).search.work.distance = some d ↔
        d ≤ b.limit ∧ j ∈ frontier G root d) ∧
      (∀ j d, old j = some d → (node (r.stateAt n) j).search.work.parent = parents j) ∧
      ∀ j d, b.base < d → (node (r.stateAt n) j).search.work.distance = some d →
        ∃ e p, (node (r.stateAt n) j).search.work.parent = some e ∧ G.target e = j ∧ p+1 = d ∧
          (node (r.stateAt n) (G.source e)).search.work.distance = some p := by
  obtain ⟨atRoot,physical,drained⟩ := report_projects_to_drained run live
    (fun j d has => ((oldExact j d).mp has).2) oldParents report
  obtain ⟨labels,projection,nonstop⟩ := actual_prefix_projects run live n
  obtain ⟨events,kept,legal,last⟩ := projection.exists_path
  let q := Path.ofList (projectConfig G b old r.start) events
  have workRun : q.IsExecution (HybridBFS.network G b old parents) := ⟨initial_projects run.1,legal⟩
  have ends : q.stateAt events.length = projectConfig G b old (r.stateAt n) := last
  have noStops : HybridBFS.NoStops q := by
    intro k j state event
    change events[k]? = some (.stop j,state) at event
    exact nonstop j (kept ▸ List.mem_map.mpr
      ⟨(.stop j,state),List.mem_iff_getElem?.mpr ⟨k,event⟩,rfl⟩)
  have quiet : WorkDrained G (q.stateAt events.length) := ends.symm ▸ drained
  have exactCut := drained_block_exact workRun noStops oldExact quiet
  have readProjection (j : Node) :
      (HybridBFS.node (q.stateAt events.length) j).search = (node (r.stateAt n) j).search.work := by
    rw [ends]
    exact physical j
  refine ⟨atRoot,?_,?_,?_⟩
  · intro j d
    simpa only [readProjection] using exactCut j d
  · intro j d known
    have keeps := (old_label_preserved workRun j known
      ((oldExact j d).mp known).1 events.length).2
    simpa only [readProjection] using keeps
  · intro j d deeper known
    have atWork : (HybridBFS.node (q.stateAt events.length) j).search.distance = some d := by
      rw [readProjection]
      exact known
    have witness := new_parent_is_shortest_at_exact_boundary workRun noStops
      (fun j d => (oldExact j d).mp) exactCut deeper atWork
    simpa only [readProjection] using witness
```

<a id="async-hybrid-bfs-liveness"></a>

## section-15-4-hybrid-bfs-liveness · Why does a hybrid BFS block eventually report?

Count actual communication and rule out a constant suffix before the root report.

#### controller_search_message_bound

The projected eager search gives at most width times directed ports search messages in any finite prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlSearchCost.lean#L86)

```lean
/-- The actual controller's search transmissions retain the width-times-
edges bound. Wake and acknowledgment frames are erased from this count. -/
theorem controller_search_message_bound (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (n : Nat) :
    searchSendCount r n ≤ Fintype.card Edge*b.width := by
  obtain ⟨labels,exec,counts,exec_stop_free⟩ := actual_prefix_projects_with_send_count run live n
  -- Work stops only appear as projections of actual stop events. Make
  -- the stop-free witness part of the counted induction.
  obtain ⟨events,kept,legal,_⟩ := exec.exists_path
  let q := Path.ofList (projectConfig G b old r.start) events
  have workRun : q.IsExecution (HybridBFS.network G b old parents) := ⟨initial_projects run.1,legal⟩
  have good : HybridBFS.NoStops q := by
    intro k i s hit
    have member : .stop i ∈ labels := by
      change events[k]? = some (.stop i,s) at hit
      exact kept ▸ List.mem_map.mpr ⟨(.stop i,s),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩
    exact exec_stop_free i member
  have bound := work_message_bound workRun good oldWithin events.length
  have total := send_count_list (start := projectConfig G b old r.start) events le_rfl
  rw [List.take_length,kept,counts] at total
  exact total ▸ bound
```

#### actual_wake_cost

Starting consumes its activation opportunity and sending clears the pending wake.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlWakeCost.lean#L95)

```lean
/-- Each oriented port sends at most one wake in an initialized block.
Counting uses actual sends, including those whose receivers have not yet started. -/
theorem actual_wake_cost {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (e : Edge) (n : Nat) :
    wakeSendsOn r e n + wakeBudget (node (r.stateAt n) (G.source e)) e ≤ 1 := by
  induction n with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = makeInitial old parents (G.source e) :=
      run.1 (.inl _)
    simp [wakeSendsOn,Word.rank,initial,wakeBudget,makeInitial]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [wakeSendsOn,Word.rank,hit,Path.stateAt] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      have count : wakeSendsOn r e (n+1) = wakeSendsOn r e n + (if countsWake e a then 1 else 0) := by
        simp [wakeSendsOn,Word.rank,hit]
      have spends : wakeBudget (node t (G.source e)) e + (if countsWake e a then 1 else 0) ≤
          wakeBudget (node (r.stateAt n) (G.source e)) e := by
        by_cases source : actor G a = G.source e
        · have action := actor_step move
          rw [source] at action
          exact local_wake_budget action e
        · rw [other_endpoint move source]
          have other : countsWake e a = false := by
            cases a with
            | send d frame =>
              cases frame with
              | acknowledgment => rfl
              | work job =>
                cases job with
                | search m => rfl
                | wake tag =>
                  have off : d ≠ e := fun same => source (same ▸ rfl)
                  simp [countsWake,off]
            | invoke | respond | stop | internal | receive => rfl
          simp [other]
      rw [count]
      omega
```

#### actual_ack_cost

An acknowledgment sent on the reverse port corresponds to one work receipt.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTraffic.lean#L200)

```lean
/-- Each acknowledgment is charged to one actual work delivery, which
is itself charged to a prior work send on the paired port. -/
theorem actual_ack_cost (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (e : Edge) (n : Nat) :
    sentOn (G.reverse e) isAck r n ≤ recvOn e isWork r n ∧
      recvOn e isWork r n ≤ sentOn e isWork r n ∧
      recvOn (G.reverse e) isAck r n ≤ sentOn (G.reverse e) isAck r n := by
  have sent := channel_traffic_balance run e isWork n
  have returned := channel_traffic_balance run (G.reverse e) isAck n
  have debt := outstanding_traffic_balance run live e n
  have accounted := actual_exact_credit run live n e
  unfold credit at accounted
  omega
```

#### actual_communication_exhausts

Take a common cutoff over the finite set of directed ports.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlExhaustion.lean#L90)

```lean
/-- All actual link traffic stops after a finite boundary. This bound
uses the eager work projection for searches and acknowledgment conservation
for the credit traffic. -/
theorem actual_communication_exhausts (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, ∀ k ≥ cut, ∀ a t, r.events.get? k = some (a,t) → channelPort a = none := by
  classical
  have stable (e : Edge) : ∃ cut, ∀ k ≥ cut,
      (r.events.get? k).map (fun event => channelPort event.1) ≠ some (some e) := by
    let seen := communicationOn r e
    let reached (n : Nat) := ∃ k, seen k = n
    have fits (k : Nat) : seen k ≤ 4*(Fintype.card Edge*b.width+1) :=
      communication_on_bound run live oldWithin e k
    obtain ⟨cut,top⟩ := Nat.findGreatest_spec (P := reached) (fits 0) ⟨0,rfl⟩
    refine ⟨cut,?_⟩
    intro k later active
    cases hit : r.events.get? k with
    | none => simp [hit] at active
    | some event =>
      have onPort : channelPort event.1 = some e := by simpa [hit] using active
      have inc : seen (k+1) = seen k+1 := by simp [seen,communicationOn,Word.rank,hit,onPort]
      have mono : seen cut ≤ seen k := Word.rank_mono _ later
      have peak : seen (k+1) ≤ seen cut := by
        rw [top]
        exact Nat.le_findGreatest (P := reached) (fits (k+1)) ⟨_,rfl⟩
      omega
  choose cut finished using stable
  refine ⟨Finset.univ.sup cut,?_⟩
  intro k after a t hit
  cases active : channelPort a with
  | none => rfl
  | some e =>
    have past : cut e ≤ k := (Finset.le_sup (f := cut) (Finset.mem_univ e)).trans after
    exact (finished e k past (by simp [hit,active])).elim
```

#### actual_controller_exhausts

After all link events, actual starts, releases and reports strictly decrease a finite state measure.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlLiveness.lean#L97)

```lean
/-- The initialized controller has a finite quiet suffix in any
stop-free execution, before imposing weak fairness. -/
theorem actual_controller_exhausts (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, ∀ k ≥ cut, r.events.get? k = none := by
  obtain ⟨cut,noCommunication⟩ := actual_communication_exhausts run live oldWithin
  obtain ⟨k,_,firstEmpty⟩ := controls_exhaust_after_communication run live noCommunication
  exact ⟨k,fun j after => r.events.none_of_le firstEmpty after⟩
```

#### fair_quiet_has_report

Every task must be disabled at a constant fair boundary, and the report latch witnesses a real event.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlQuiet.lean#L254)

```lean
/-- In a fair stop-free execution with a finite quiet suffix the root
has actually reported. Boundedness of the controller traffic supplies
the remaining finite-suffix hypothesis separately. -/
theorem fair_quiet_has_report {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G root b old parents)) (live : NoStops r)
    {cut : Nat} (quiet : ∀ k ≥ cut, r.events.get? k = none) :
    ∃ n < cut, ∃ t, r.events.get? n = some (.respond root (),t) := by
  have constant (j : Nat) (after : cut ≤ j) : r.stateAt j = r.stateAt cut := by
    induction after with
    | refl => rfl
    | @step k later ih => simp [Path.stateAt,quiet k later,ih]
  have disabled (c : (tasks G root b old parents).Task) :
      ¬ (tasks G root b old parents).Enabled c (r.stateAt cut) := by
    intro ready
    rcases fair.2 c with occurs | off
    · obtain ⟨j,after,a,t,hit,_⟩ := occurs cut
      rw [quiet j after] at hit
      contradiction
    · obtain ⟨j,after,impossible⟩ := off cut
      exact impossible ((constant j after).symm ▸ ready)
  exact latched_has_report fair.1 cut (report_latched_at_disabled fair.1 live cut disabled)
```

#### fair_controller_exact_with_parents

Combine eventual reporting and report safety in the actual controlled FIFO block.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlLiveness.lean#L118)

```lean
/-- A fair controlled block reaches an actual root report with exact
depths through the new radius, shortest parent ports for the newly
reached nodes, and the old parent ports intact. -/
theorem fair_controller_exact_with_parents
    (fair : r.IsFairExecution (tasks G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents) :
    ∃ n t, r.events.get? n = some (.respond root (),t) ∧
      (∀ i d, (node (r.stateAt n) i).search.work.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d) ∧
      (∀ i d, old i = some d → (node (r.stateAt n) i).search.work.parent = parents i) ∧
      ∀ i d, b.base < d → (node (r.stateAt n) i).search.work.distance = some d →
        ∃ e p, (node (r.stateAt n) i).search.work.parent = some e ∧ G.target e = i ∧ p+1 = d ∧
          (node (r.stateAt n) (G.source e)).search.work.distance = some p := by
  obtain ⟨n,t,reports⟩ := fair_controller_reports fair live
    (fun i d has => ((oldExact i d).mp has).1)
  exact ⟨n,t,reports,(actual_report_exact_with_parents fair.1 live oldExact oldParents reports).2⟩
```

<a id="async-hybrid-bfs-registration"></a>

## section-15-4-hybrid-bfs-registration · How does a completed hybrid block prepare the next tree?

Trace parent corrections through reverse FIFOs and check what an empty new layer certifies.

#### actual_parent_correction

A change in parent identifies the receiver and incoming port of a real search event.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSParentUpdates.lean#L82)

```lean
theorem Control.actual_parent_correction {s t : Control.Config Node Edge} {a : Control.Act Node Edge} {i : Node}
    (move : (Control.network G root b old parents).step s a t)
    (changed : reportParents t i ≠ reportParents s i) :
    ∃ e frame, a = .receive e (.work (.search frame)) ∧ G.target e = i ∧ reportParents t i = some e := by
  by_cases acts : Control.actor G a = i
  · have step := Control.actor_step move
    rw [acts] at step
    exact Control.local_parent_correction step changed
  · exact (changed (congrArg (fun s : Control.LocalState Edge => s.search.work.parent)
      (Control.other_endpoint move acts))).elim
```

#### registration_step

The sequence of receiver flag, in-transit notices and waiting notices predicts the current parent choice.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationSafety.lean#L40)

```lean
/-- Each port's registered child flag, after applying its still-pending
notices in FIFO order, agrees with the child's actual parent choice. -/
theorem registration_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G oldParent registered).step s a t)
    (prior : ∀ e, predictedChild G s e = decide ((node s (G.target e)).parent = some e)) :
    ∀ e, predictedChild G t e = decide ((node t (G.target e)).parent = some e) := by
  have action := actor_step move
  intro e
  have old := prior e
  cases a with
  | internal _ x | respond _ x => exact x.elim
  | stop i =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have nodes (j : Node) : node t j = node s j := by
      by_cases here : i = j
      · subst j
        exact post
      · exact other_node move here
    simpa only [predictedChild,nodes,channel_unchanged move (by simp [channelPort])] using old
  | invoke i choice =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have children (j : Node) : (node t j).children = (node s j).children := by
      by_cases here : i = j
      · subst j
        rw [post]
        exact change_parent_keeps_children _ _ _
      · rw [other_node move here]
    unfold predictedChild at old ⊢
    rw [children,channel_unchanged move (by simp [channelPort])]
    by_cases here : i = G.target e
    · subst i
      rw [post]
      exact change_parent_predicts old
    · rw [other_node move here]
      exact old
  | send d m =>
    obtain ⟨_,tail,head,post⟩ := action
    simp only [actor] at head post
    have children (i : Node) : (node t i).children = (node s i).children := by
      by_cases here : G.source d = i
      · subst i
        rw [post]
      · rw [other_node move here]
    have parent (i : Node) : (node t i).parent = (node s i).parent := by
      by_cases here : G.source d = i
      · subst i
        rw [post]
      · rw [other_node move here]
    unfold predictedChild at old ⊢
    rw [children,parent]
    by_cases atPort : d = G.reverse e
    · subst d
      rw [G.source_reverse] at head post
      rw [sent_appends move,post]
      simp only [Function.update_self,List.append_assoc,List.singleton_append]
      rwa [head] at old
    · rw [channel_unchanged move (by simp [channelPort,atPort])]
      by_cases sameNode : G.source d = G.target e
      · rw [← sameNode,post]
        rw [← sameNode] at old
        simpa only [Function.update_of_ne (Ne.symm atPort)] using old
      · rwa [other_node move sameNode]
  | receive d m =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have pending (i : Node) : (node t i).pending = (node s i).pending := by
      by_cases here : G.target d = i
      · subst i
        rw [post]
        rfl
      · rw [other_node move here]
    have parent (i : Node) : (node t i).parent = (node s i).parent := by
      by_cases here : G.target d = i
      · subst i
        rw [post]
        rfl
      · rw [other_node move here]
    unfold predictedChild at old ⊢
    rw [pending,parent]
    by_cases atPort : d = G.reverse e
    · subst d
      rw [G.target_reverse] at post
      rw [post]
      simp only [receiveFlag,G.reverse_reverse,Function.update_self]
      simpa [received_removes move] using old
    · rw [channel_unchanged move (by simp [channelPort,atPort])]
      by_cases sameNode : G.target d = G.source e
      · rw [← sameNode,post]
        rw [← sameNode] at old
        have off : e ≠ G.reverse d := by
          intro same
          exact atPort (by rw [same,G.reverse_reverse])
        simpa [receiveFlag,Function.update_of_ne off] using old
      · rwa [other_node move sameNode]
```

#### fair_registration_drains

Once choices stop, finite traffic and weak fairness drain both queues on every port.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationDrain.lean#L156)

```lean
/-- Once changes stop, weak fairness eventually drains both registration
queues. The reciprocal child flags are then ready for a later phase. -/
theorem fair_registration_drains
    (fair : r.IsFairExecution (tasks (G := G) (oldParent := oldParent) (registered := registered)))
    (cut : Nat) (noChoices : ∀ k ≥ cut, ∀ i p t, r.events.get? k ≠ some (.invoke i p,t)) :
    ∃ k ≥ cut, ∀ e, (node (r.stateAt k) (G.source e)).pending e = [] ∧ transit (r.stateAt k) e = [] := by
  obtain ⟨k,after,noTraffic⟩ := actual_registration_traffic_exhausts fair.1 cut noChoices
  have constant (j : Nat) (later : k ≤ j) : r.stateAt j = r.stateAt k := by
    induction later with
    | refl => rfl
    | @step n prev ih =>
      cases hit : r.events.get? n with
      | none => simpa [Path.stateAt,hit] using ih
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := fair.1.2 _ _ _ hit
        have absent := noTraffic n prev a t hit
        rw [Path.poststate hit,← ih]
        cases a with
        | internal _ x | respond _ x => exact x.elim
        | send | receive => contradiction
        | invoke i p => exact (noChoices n (after.trans prev) i p t hit).elim
        | stop i =>
          obtain ⟨_,post⟩ := actor_step move
          simp only [actor] at post
          funext component
          cases component with
          | inl j =>
            change node t j = node (r.stateAt n) j
            by_cases here : i = j
            · subst j; exact post
            · exact other_node move here
          | inr e => exact channel_unchanged move (by simp [channelPort])
  let P := PointToPoint.localTasks (endpoints G oldParent registered) processTasks
  have disabled (c : (tasks (G := G) (oldParent := oldParent) (registered := registered)).Task) :
      ¬ tasks.Enabled c (r.stateAt k) := by
    intro enabled
    rcases fair.2 c with progress | idle
    · obtain ⟨j,later,a,t,hit,member⟩ := progress k
      have absent := noTraffic j later a t hit
      cases c with
      | mk component task =>
        cases component with
        | inl i =>
          cases a with
          | send | receive => contradiction
          | invoke | respond | stop | internal => exact (show False from member)
        | inr e =>
          change ∃ m, PointToPoint.port e a = some (.receive,m) at member
          obtain ⟨m,decoded⟩ := member
          cases a <;> simp_all [PointToPoint.port,channelPort]
    · obtain ⟨j,later,off⟩ := idle k
      exact off ((constant j later).symm ▸ enabled)
  refine ⟨k,after,?_⟩
  intro e
  constructor
  · cases pending : (node (r.stateAt k) (G.source e)).pending e with
    | nil => rfl
    | cons m tail =>
      have enabled := (family_task_enabled_iff (PointToPoint.compatible (endpoints G oldParent registered))
        P (r.stateAt k) (.inl (G.source e)) ⟨e,rfl⟩).mpr
          ⟨.send e m,{node (r.stateAt k) (G.source e) with
            pending := Function.update (node (r.stateAt k) (G.source e)).pending e tail},rfl,rfl,tail,pending,rfl⟩
      exact (disabled _ enabled).elim
  · by_contra queued
    have locally := (LabeledFIFO.deliveryTask_enabled_iff (Act := Act Node Edge) (PointToPoint.port e)
      (.receive e) (fun m => by simp [PointToPoint.port]) (transit (r.stateAt k) e)).mpr queued
    exact disabled ⟨.inr e,()⟩ ((family_task_enabled_iff
      (PointToPoint.compatible (endpoints G oldParent registered)) P (r.stateAt k) (.inr e) ()).mpr locally)
```

#### register_actual_prefix

The replay extends without further choices and drains with reciprocal physical flags.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationBridge.lean#L158)

```lean
/-- A replay of real parent choices followed by a fair registration
suffix yields actual reciprocal child flags for exactly those choices. -/
theorem register_actual_prefix
    (run : r.IsExecution (Control.network G root b old parents)) (n : Nat)
    (registered : Edge → Bool) (initially : ∀ e, registered e = decide (parents (G.target e) = some e)) :
    ∃ (q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)) (k : Nat),
      q.IsFairExecution (Registration.tasks (G := G) (oldParent := parents) (registered := registered)) ∧
      (∀ i, (Registration.node (q.stateAt k) i).parent = reportParents (r.stateAt n) i) ∧
      ∀ e, (Registration.node (q.stateAt k) (G.source e)).children e = true ↔
        reportParents (r.stateAt n) (G.target e) = some e := by
  obtain ⟨last,labels,prefixRun,recorded⟩ := registration_inputs_from_actual_prefix run registered n
  obtain ⟨events,_,legal,lastEq⟩ := prefixRun.exists_path
  let p := Path.ofList (Registration.startConfig G parents registered) events
  have runPrefix : p.IsExecution (Registration.network G parents registered) :=
    ⟨Registration.startConfig_initial registered,legal⟩
  have emptyInput : InputWord (Registration.network G parents registered) (Word.ofList []) := by
    intro k a event
    simp [Word.ofList] at event
  obtain ⟨suffix,q,joined,inputs⟩ := fair_execution_extension_with_inputs
    (Registration.tasks (G := G) (oldParent := parents) (registered := registered)) runPrefix
    (show p.events = Word.ofList events from rfl) emptyInput
  have noChoices (k : Nat) (after : events.length ≤ k) (i : Node) (choice : Option Edge)
      (u : Registration.Config Node Edge) :
      q.events.get? k ≠ some (.invoke i choice,u) := by
    have absent := Registration.no_invoke_without_inputs inputs (k-events.length) i choice u
    intro hit
    rw [joined.path_eq] at hit
    rw [← Nat.add_sub_of_le after] at hit
    change (Word.prepend events suffix.events).get? (events.length+(k-events.length)) =
      some (.invoke i choice,u) at hit
    rw [Word.prepend_get?_add] at hit
    exact absent hit
  obtain ⟨k,after,drained⟩ := Registration.fair_registration_drains joined.execution events.length noChoices
  have finish : q.stateAt events.length = last := joined.boundary.trans (joined.suffix_start.trans lastEq)
  have still (i : Node) : (Registration.node (q.stateAt k) i).parent = reportParents (r.stateAt n) i := by
    rw [Registration.parent_fixed_without_choice joined.execution.1 events.length noChoices k after i,finish]
    exact recorded i
  refine ⟨q,k,joined.execution,still,?_⟩
  intro e
  rw [← still]
  exact Registration.drained_registrations_are_reciprocal joined.execution.1 initially drained e
```

#### fair_block_and_registration_supply_next_snapshot

A fair controlled block and a fair registration replay yield the next exact labels, shortest parents and reciprocal flags.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationBridge.lean#L200)

```lean
/-- A fair search block followed by a fair replay of its local parent
changes supplies a usable next snapshot. The replay execution is a
separate registration layer. -/
theorem fair_block_and_registration_supply_next_snapshot
    [Fintype Node]
    (fair : r.IsFairExecution (Control.tasks G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ LayeredBFS.frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents)
    (registered : Edge → Bool) (initially : ∀ e, registered e = decide (parents (G.target e) = some e)) :
    ∃ (n : Nat) (t : Control.Config Node Edge) (q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)) (k : Nat),
      r.events.get? n = some (.respond root (),t) ∧
      q.IsFairExecution (Registration.tasks (G := G) (oldParent := parents) (registered := registered)) ∧
      (∀ j d, reportLabels (r.stateAt n) j = some d ↔ d ≤ b.limit ∧ j ∈ LayeredBFS.frontier G root d) ∧
      Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) ∧
      (∀ j, (Registration.node (q.stateAt k) j).parent = reportParents (r.stateAt n) j) ∧
      ∀ e, (Registration.node (q.stateAt k) (G.source e)).children e = true ↔
        reportParents (r.stateAt n) (G.target e) = some e := by
  obtain ⟨n,t,report⟩ := Control.fair_controller_reports fair live
    (fun i d installed => ((oldExact i d).mp installed).1)
  obtain ⟨q,k,regFair,registeredParents,childFlags⟩ := register_actual_prefix fair.1 n registered initially
  have exact := (Control.actual_report_exact_with_parents fair.1 live oldExact oldParents report).2.1
  have valid := Control.report_builds_next_parents fair.1 live oldExact oldParents report
  exact ⟨n,t,q,k,report,regFair,exact,valid,registeredParents,childFlags⟩
```

#### no_growth_report_covers_component

Apply the empty-layer argument to the exact distances certified by the report.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlockProgress.lean#L37)

```lean
/-- A report with no newly labeled node certifies full reachability
and the exact distance and parent outputs for that component. -/
theorem Control.no_growth_report_covers_component [DecidableEq Node] [DecidableEq Edge]
    {old : Node → Option Nat} {parents : Node → Option Edge}
    {r : Path (Control.Config Node Edge) (Control.Act Node Edge)}
    (run : r.IsExecution (Control.network G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents) (positive : 0 < b.width)
    {n : Nat} {i : Node} {t : Control.Config Node Edge} (report : r.events.get? n = some (.respond i (),t))
    (noNew : ∀ i d, reportLabels (r.stateAt n) i = some d → d ≤ b.base) :
    (∀ j k, HopWalk G root j k → j ∈ ball G root b.base) ∧
    (∀ j d, reportLabels (r.stateAt n) j = some d ↔ j ∈ frontier G root d) ∧
    Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) := by
  have exact := (Control.actual_report_exact_with_parents run live oldExact oldParents report).2.1
  have covers := no_growth_covers_component (G := G) (root := root) (b := b) positive
    (fun j d past limit layer => (Nat.not_lt_of_ge (noNew j d ((exact j d).mpr ⟨limit,layer⟩)) past))
  refine ⟨covers,?_,Control.report_builds_next_parents run live oldExact oldParents report⟩
  intro j d
  constructor
  · intro installed
    exact ((exact j d).mp installed).2
  · intro layer
    obtain ⟨k,inside,walk⟩ := covers j d layer.1
    have least : d ≤ k := Nat.le_of_not_gt fun smaller => layer.2 k smaller walk
    exact (exact j d).mpr ⟨least.trans (inside.trans (Nat.le_add_right _ _)),layer⟩
```

<a id="async-hs-linear-time"></a>

## §15.1.2 · Asynchronous Hirschberg–Sinclair timing · Why does Hirschberg–Sinclair still finish in linear time?

Summing geometric probe radii across doubled phases bounds the maximum identifier's total per-side hops by 5n, yielding a linear elapsed-time bound under explicit task deadlines.

#### hs_maximum_announces_within_linear_time

Under explicit task-deadline caps on sends, announcements, phase advances, and hop deliveries, the maximum identifier announces within (5n)Δ + (⌈log₂ n⌉ + 1)ℓ.

[Lean source](../DistributedAlgorithms/IOA/AsyncHSFullTime.lean#L471)

```lean
/-- §15.1.2 End-to-end `O(n * (ℓ + d))` elapsed-time bound for asynchronous
Hirschberg–Sinclair leader election: under per-hop latency cap `Δ` (e.g.
`Q * ell + d` from `pendingHopCap_of_wireCap`) and local task deadlines `ell`
on `advancePhase` and `announce`, the maximum-UID node `top` announces its
election by `time 0 + (5 * n) * Δ + (Nat.clog 2 n + 1) * ell`. -/
theorem hs_maximum_announces_within_linear_time
    (distinct : Function.Injective uid) (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    (live : NoStops r) {Δ : ℝ≥0} (hopCap : PendingHopCap r time Δ)
    {top : Fin n} (maximal : ∀ i, uid i ≤ uid top)
    {ell : Duration}
    (advCap : bound (hsAdvanceTask uid top) = some ell)
    (annCap : bound (hsAnnounceTask uid top) = some ell) :
    ∃ j, AnnounceAt r top j ∧
      time (j + 1) ≤ time 0 + (5 * n : ℝ≥0) * Δ + ((Nat.clog 2 n + 1 : Nat) : ℝ≥0) * ell.val := by
  have reachPhase : ∀ p ≤ Nat.clog 2 n, ∃ k,
      time k ≤ time 0 + (((Finset.range p).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
        (p : ℝ≥0) * ell.val ∧
      ((node (r.stateAt k) top).search.elected = true ∨ launchedAt (uid := uid) r top p k) := by
    intro p
    induction p with
    | zero =>
      intro _
      exact ⟨0, by simp, Or.inr (initial_launch_local run top)⟩
    | succ p ih =>
      intro hle
      obtain ⟨k, deadK, elecK | launchK⟩ := ih (Nat.le_of_succ_le hle)
      · refine ⟨k, ?_, Or.inl elecK⟩
        have hsum : (Finset.range p).sum (fun i => 2^(i + 1)) ≤
            (Finset.range (p + 1)).sum (fun i => 2^(i + 1)) := by
          rw [Finset.sum_range_succ]; exact Nat.le_add_right ..
        calc time k
            ≤ time 0 + (((Finset.range p).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ + (p : ℝ≥0) * ell.val := deadK
          _ ≤ time 0 + (((Finset.range (p + 1)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ + ((p + 1 : Nat) : ℝ≥0) * ell.val := by
              gcongr
              exact Nat.le_succ p
      · have short : 2^p < n := by
          by_contra hge
          have hclog : Nat.clog 2 n ≤ p := Nat.clog_le_of_le_pow (Nat.le_of_not_gt hge)
          omega
        obtain ⟨k', deadNext, res⟩ :=
          timed_short_phase_progress distinct run clock live hopCap maximal advCap short launchK
        refine ⟨k', ?_, res⟩
        calc time k'
            ≤ time k + ((2^(p + 1) : Nat) : ℝ≥0) * Δ + ell.val := deadNext
          _ ≤ (time 0 + (((Finset.range p).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ + (p : ℝ≥0) * ell.val) +
                ((2^(p + 1) : Nat) : ℝ≥0) * Δ + ell.val := by gcongr
          _ = time 0 + (((Finset.range (p + 1)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
                ((p + 1 : Nat) : ℝ≥0) * ell.val := by
              rw [Finset.sum_range_succ, Nat.cast_add, add_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              ring
  obtain ⟨k, deadK, elecOrLaunch⟩ := reachPhase (Nat.clog 2 n) le_rfl
  have electedBy : ∃ m, (node (r.stateAt m) top).search.elected = true ∧
      time m ≤ time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
    have hopBound := hs_top_per_side_hops_le_five_n n
    rcases elecOrLaunch with elecK | launchK
    · refine ⟨k, elecK, ?_⟩
      have hle : (Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) ≤ 5 * n :=
        le_trans (Nat.le_add_right _ n) hopBound
      calc time k
          ≤ time 0 + (((Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
              (Nat.clog 2 n : ℝ≥0) * ell.val := deadK
        _ ≤ time 0 + ((5 * n : Nat) : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            gcongr
        _ = time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            simp [Nat.cast_mul]
    · have long : n ≤ 2^(Nat.clog 2 n) := Nat.le_pow_clog (by decide : 1 < 2) n
      obtain ⟨m, _, elecM, deadM⟩ :=
        timed_maximum_long_probe_elects distinct run live hopCap maximal long (launchK.2 .left)
      refine ⟨m, elecM, ?_⟩
      calc time m
          ≤ time k + (n : ℝ≥0) * Δ := deadM
        _ ≤ (time 0 + (((Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) : Nat) : ℝ≥0) * Δ +
              (Nat.clog 2 n : ℝ≥0) * ell.val) + (n : ℝ≥0) * Δ := add_le_add_left deadK _
        _ = time 0 + (((Finset.range (Nat.clog 2 n)).sum (fun i => 2^(i + 1)) + n : Nat) : ℝ≥0) * Δ +
              (Nat.clog 2 n : ℝ≥0) * ell.val := by
            rw [Nat.cast_add, add_mul]; ring
        _ ≤ time 0 + ((5 * n : Nat) : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            gcongr
        _ = time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := by
            simp [Nat.cast_mul]
  obtain ⟨m, elecM, deadM⟩ := electedBy
  by_cases rep : (node (r.stateAt m) top).reported = true
  · obtain ⟨j, jm, annJ⟩ := reported_has_announcement_local run rep
    refine ⟨j, annJ, ?_⟩
    calc time (j + 1)
        ≤ time m := clock.mono jm
      _ ≤ time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val := deadM
      _ ≤ time 0 + (5 * n : ℝ≥0) * Δ + ((Nat.clog 2 n + 1 : Nat) : ℝ≥0) * ell.val := by
          gcongr
          omega
  · have unrep : (node (r.stateAt m) top).reported = false := Bool.eq_false_iff.mpr rep
    obtain ⟨j, _, t, hit, deadAnn⟩ :=
      hs_announce_deadline run clock annCap (fun h _ => never_stopped run live top h) elecM unrep
    refine ⟨j, ⟨t, hit⟩, ?_⟩
    calc time (j + 1)
        ≤ time m + ell.val := deadAnn
      _ ≤ (time 0 + (5 * n : ℝ≥0) * Δ + (Nat.clog 2 n : ℝ≥0) * ell.val) + ell.val :=
          add_le_add_left deadM _
      _ = time 0 + (5 * n : ℝ≥0) * Δ + ((Nat.clog 2 n + 1 : Nat) : ℝ≥0) * ell.val := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
```

<a id="async-broadcast-shared-fifo"></a>

## §15.2 · Shared-FIFO general-network election · Can diameter-free election run on one shared FIFO per directed edge?

Tagging logical candidate streams onto a single physical FIFO channel per directed edge preserves weak fairness and unique maximum election.

#### shared_elects_unique_maximum

Refines tagged broadcast-ack election onto one shared physical FIFO channel and delivery task per directed edge, preserving unique maximum election under weak fairness.

[Lean source](../DistributedAlgorithms/IOA/AsyncBroadcastAckSharedFIFO.lean#L904)

```lean
/-- §15.2 Unknown-diameter general-network leader election over a single shared
physical FIFO per directed edge: in every stop-free fair execution of
`sharedNetwork G uid` on a connected network with distinct UIDs, the unique
maximum-UID node `top` elects itself exactly once and no other node ever elects. -/
theorem shared_elects_unique_maximum [Countable Node] [Countable Edge] [Nonempty Node]
    {ρ : Path (SharedConfig Node Edge) (SharedAct Node Edge)}
    (fair : ρ.IsFairExecution (sharedTasks G uid)) (live : NoSharedStops ρ)
    (connected : ∀ i j, Relation.ReflTransGen (Neighbor G) i j)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top) :
    ∃ k t, ρ.events.get? k = some (.respond top (top, uid top), t) ∧
      ∀ i j s a, ρ.events.get? j = some (a, s) → sharedElects uid i a → i = top ∧ j = k := by
  obtain ⟨fairProj, noStopsProj⟩ := shared_fair_projects G uid fair live
  obtain ⟨k, _, hitProj, uniqProj⟩ :=
    elects_unique_maximum G uid fairProj noStopsProj connected distinct maximum
  cases hk : ρ.events.get? k with
  | none =>
    change (ρ.events.get? k).map _ = some _ at hitProj
    simp [hk] at hitProj
  | some ev =>
    rcases ev with ⟨a, t⟩
    have actEq : projectAct a = (top, .respond top (uid top)) := by
      have := projectPath_event ρ hk
      have eq := this.symm.trans hitProj
      exact congrArg Prod.fst (Option.some.inj eq)
    have aEq : a = .respond top (top, uid top) := by
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | stop j => exact (live k j t hk).elim
      | send _ p => rcases p with ⟨r, m⟩; simp [projectAct] at actEq
      | receive _ p => rcases p with ⟨r, m⟩; simp [projectAct] at actEq
      | respond j p =>
        rcases p with ⟨r, y⟩
        simp only [projectAct, Prod.mk.injEq, PointToPoint.Action.respond.injEq] at actEq
        obtain ⟨rfl, rfl, rfl⟩ := actEq
        rfl
    subst aEq
    refine ⟨k, t, hk, ?_⟩
    intro i j s a' ev' el
    subst el
    exact uniqProj i j (projectState s) (i, .respond i (uid i)) (projectPath_event ρ ev') rfl
```

<a id="async-bellman-ford-notify"></a>

## §15.4 · Global shortest-distance notification · How do non-root processes learn that Bellman–Ford has converged?

Once root completion detection triggers, flooding a one-shot notification message lets every reachable process announce its exact shortest-path distance.

#### fair_all_reachable_announce_exact_distance

Extends root completion detection with post-detection notification flooding so every reachable node announces its exact shortest-path distance once.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordNotifyLiveness.lean#L891)

```lean
/-- §15.4 Bellman–Ford with termination detection and non-root notification:
in every stop-free fair execution on a finite graph:
1. Root detects convergence at a unique earliest step `k`;
2. Every reachable node `i` (root AND every reachable non-root!) announces
   `.respond i d` **exactly once**, after `k`, with `d` equal to the exact
   shortest-path distance from `root` to `i`;
3. No unreachable node ever announces. -/
theorem fair_all_reachable_announce_exact_distance
    [Fintype Node] [Fintype Edge] [Countable Node] [Countable Edge]
    {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k u, r.events.get? k = some (.internal root true, u) ∧
      (∀ i, (∃ c, WalkCost G w root i c) →
        ∃ j > k, ∃ d t, r.events.get? j = some (.respond i d, t) ∧
          WalkCost G w root i d ∧ (∀ c, WalkCost G w root i c → d ≤ c) ∧
          ∀ j' d' t', r.events.get? j' = some (.respond i d', t') → j' = j ∧ d' = d) ∧
      (∀ i, (¬ ∃ c, WalkCost G w root i c) →
        ∀ j d t, r.events.get? j ≠ some (.respond i d, t)) := by
  classical
  have exDet := root_detects_eventually G root w fair live
  let k := Nat.find exDet
  have hkEx : ∃ u, r.events.get? k = some (.internal root true, u) := Nat.find_spec exDet
  obtain ⟨u, hkEv⟩ := hkEx
  have beforeK : ∀ j < k, ∀ v, r.events.get? j ≠ some (.internal root true, v) :=
    fun j jk v hv => Nat.find_min exDet jk ⟨v, hv⟩
  have quietUpToK : ∀ j ≤ k, QuietNotify (r.stateAt j) :=
    fun j jk => quiet_notify_before_root_detect G root w fair.1 j (fun m mj v => beforeK m (mj.trans_le jk) v)
  -- Project the finite prefix `truncatePath r (k + 1)` to `Detector.network`.
  let pref := projectDetectorPath (truncatePath r (k + 1))
  have prefExec : pref.IsExecution (Detector.network G root w) := by
    refine ⟨?_, ?_⟩
    · intro c
      cases c with
      | inl i =>
        have hi : localAt r.start i = start G root i := fair.1.1 (.inl i)
        simp only [pref, projectDetectorPath, truncatePath, detectorState, PointToPoint.family,
          Detector.endpoints, Detector.process]
        exact congrArg Local.det hi
      | inr e =>
        have he : transit r.start e = [] := fair.1.1 (.inr e)
        simp only [pref, projectDetectorPath, truncatePath, detectorState, he, List.filterMap_nil,
          PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, SerialFIFO.channel, SerialFIFO.single]
    · intro j a t hit
      change ((if j < k + 1 then r.events.get? j else none).map
        (fun e => (detectorAct e.1, detectorState e.2))) = some (a, t) at hit
      by_cases jk : j < k + 1
      · rw [ite_eq_left jk] at hit
        cases h : r.events.get? j with
        | none => simp [h] at hit
        | some ev =>
          rcases ev with ⟨a', t'⟩
          simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
          obtain ⟨rfl, rfl⟩ := hit
          rw [projectDetectorPath_state, truncatePath_state r (Nat.le_of_lt jk)]
          exact quiet_step_projects_to_detector G root w (quietUpToK j (Nat.le_of_lt_succ jk)) (fair.1.2 j a' t' h)
      · rw [ite_eq_right jk] at hit; simp at hit
  have prefLive : Detector.NoStops pref := by
    intro j i t hit
    change ((if j < k + 1 then r.events.get? j else none).map
      (fun e => (detectorAct e.1, detectorState e.2))) = some (.stop i, t) at hit
    by_cases jk : j < k + 1
    · rw [ite_eq_left jk] at hit
      cases h : r.events.get? j with
      | none => simp [h] at hit
      | some ev =>
        rcases ev with ⟨a', t'⟩
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
        cases a' with
        | invoke _ x => exact x.elim
        | stop l => exact live j l t' h
        | send _ frame => cases frame <;> simp [detectorAct] at hit
        | receive _ frame => cases frame <;> simp [detectorAct] at hit
        | internal _ b => cases b <;> simp [detectorAct] at hit
        | respond _ _ => simp [detectorAct] at hit
    · rw [ite_eq_right jk] at hit; simp at hit
  have prefRep : pref.events.get? k = some (.respond root (), detectorState u) := by
    change ((if k < k + 1 then r.events.get? k else none).map
      (fun e => (detectorAct e.1, detectorState e.2))) = some (.respond root (), detectorState u)
    rw [ite_eq_left (Nat.lt_succ_self k), hkEv]
    rfl
  have ⟨_, noWorkPref⟩ := Detector.actual_report_no_work prefExec prefLive prefRep
  have ⟨_, distCorrectPref⟩ := Detector.actual_report_correct prefExec prefLive prefRep
  have prefStateK : pref.stateAt k = detectorState (r.stateAt k) := by
    rw [projectDetectorPath_state, truncatePath_state r (Nat.le_succ k)]
  rw [prefStateK] at noWorkPref distCorrectPref
  have noWorkK : NoWorkLeft G (r.stateAt k) := by
    intro e
    obtain ⟨hpend, htrans⟩ := noWorkPref e
    refine ⟨hpend, ?_⟩
    have hq := (quietUpToK k le_rfl).2 e
    -- Every element in `transit (r.stateAt k) e` is `.detector f`, so `countP isWorkFrame` matches `countP Detector.isWork`.
    have countEq : ∀ l : List Frame, Frame.notify ∉ l →
        l.countP isWorkFrame = (l.filterMap (fun | .detector f => some f | .notify => none)).countP Detector.isWork := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        cases hd with
        | notify => exact (hl (List.mem_cons_self ..)).elim
        | detector f =>
          have htl : Frame.notify ∉ tl := fun m => hl (List.mem_cons_of_mem _ m)
          cases f <;> simp [List.countP_cons, isWorkFrame, Detector.isWork, ih htl]
    rw [countEq _ hq]
    exact htrans
  have frozen := no_work_and_distances_frozen G root w fair.1 noWorkK
  -- Every `.respond i d` occurs strictly after `k`.
  have respAfterK : ∀ j i d t, r.events.get? j = some (.respond i d, t) → k < j := by
    intro j i d t ev
    by_contra notLt
    have jk : j ≤ k := Nat.le_of_not_gt notLt
    have hs := notify_local_step G root w (fair.1.2 j _ t ev) (i := i)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    have hnot := hs.2.2.1
    rw [((quietUpToK j jk).1 i).1] at hnot
    cases hnot
  -- Uniqueness of `.respond` per node via `announced` latch.
  have respUnique : ∀ i j1 j2 d1 d2 t1 t2,
      r.events.get? j1 = some (.respond i d1, t1) →
      r.events.get? j2 = some (.respond i d2, t2) → j1 = j2 ∧ d1 = d2 := by
    have leCase : ∀ i j1 j2 d1 d2 t1 t2, j1 < j2 →
        r.events.get? j1 = some (.respond i d1, t1) →
        r.events.get? j2 = some (.respond i d2, t2) → False := by
      intro i j1 j2 d1 d2 t1 t2 lt ev1 ev2
      have hs1 := notify_local_step G root w (fair.1.2 j1 _ t1 ev1) (i := i)
        (by simp [process, PointToPoint.role, PointToPoint.control])
      have ann1 : (localAt (r.stateAt (j1 + 1)) i).announced = true := by
        have stEq : r.stateAt (j1 + 1) = t1 := by simp [Path.stateAt, ev1]
        rw [stEq, hs1.2.2.2.2.2]
      have ann2 := announced_persists G root w fair.1 lt ann1
      have hs2 := notify_local_step G root w (fair.1.2 j2 _ t2 ev2) (i := i)
        (by simp [process, PointToPoint.role, PointToPoint.control])
      have hfalse := hs2.2.2.2.1
      rw [ann2] at hfalse
      cases hfalse
    intro i j1 j2 d1 d2 t1 t2 ev1 ev2
    rcases lt_trichotomy j1 j2 with lt | rfl | gt
    · exact (leCase i j1 j2 d1 d2 t1 t2 lt ev1 ev2).elim
    · have eq := Option.some.inj (ev1.symm.trans ev2)
      exact ⟨rfl, (PointToPoint.Action.respond.inj (congrArg Prod.fst eq)).2⟩
    · exact (leCase i j2 j1 d2 d1 t2 t1 gt ev2 ev1).elim
  -- Every reachable node eventually becomes `notified = true`.
  have rootNotified : (localAt (r.stateAt (k + 1)) root).notified = true := by
    have stEq : r.stateAt (k + 1) = u := by simp [Path.stateAt, hkEv]
    have hs := notify_local_step G root w (fair.1.2 k _ u hkEv) (i := root)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    obtain ⟨_, _, hu⟩ := hs
    rw [stEq, hu]
  have notifyStep : ∀ {m : Nat} {u v : Node} (e : Edge), G.source e = u → G.target e = v →
      (localAt (r.stateAt m) u).notified = true →
      ∃ n, (localAt (r.stateAt n) v).notified = true := by
    intro m u v e src tgt hnU
    have sentNotify : ∃ s t, r.events.get? s = some (.send e .notify, t) := by
      rcases (notified_and_announced_invariants G root w fair.1 m).1 u hnU |>.2 e src with pend | ⟨s, _, t, ev⟩
      · rcases fair.2 ⟨.inl u, .inr (.inl ⟨e, src⟩)⟩ with occ | dis
        · obtain ⟨s, _, a, t, ev, mem⟩ := occ m
          cases a with
          | invoke _ x => exact x.elim
          | send e' frame =>
            cases frame with
            | detector f =>
              cases f <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
            | notify =>
              have eEq : e' = e := by
                by_cases h : G.source e' = u
                · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, h] at mem
                  exact mem
                · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, h] at mem
              subst e'
              exact ⟨s, t, ev⟩
          | internal _ b =>
            cases b <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
          | receive _ _ | respond _ _ | stop _ =>
            simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
        · obtain ⟨j, mj, off⟩ := dis m
          have hnJ := notified_persists G root w fair.1 mj hnU
          rcases (notified_and_announced_invariants G root w fair.1 j).1 u hnJ |>.2 e src with pendJ | ⟨s, _, t, ev⟩
          · exfalso
            apply off
            let t' : Config Node Edge := fun comp => match comp with
              | .inl x => if x = u then {localAt (r.stateAt j) u with notifyPending := Function.update (localAt (r.stateAt j) u).notifyPending e false} else localAt (r.stateAt j) x
              | .inr e' => if e' = e then transit (r.stateAt j) e ++ [.notify] else transit (r.stateAt j) e'
            refine ⟨.send e .notify, t', ?_, ?_, ?_⟩
            · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, src]
            · exact familyRole_ne_absent_of _ (.inl u)
                (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, src])
            · intro comp
              cases comp with
              | inl x =>
                by_cases xu : x = u
                · subst xu
                  have part : (process G root w x).role (.send e .notify) ≠ .absent := by
                    simp [process, PointToPoint.role, PointToPoint.control, src]
                  simp only [Participates, PointToPoint.family, endpoints, part, ↓reduceIte, t']
                  exact ⟨src, not_stopped_of_no_stops G root w fair.1 live j x, pendJ, rfl⟩
                · have npart : (process G root w x).role (.send e .notify) = .absent := by
                    simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src, Ne.symm xu]
                  simp [Participates, PointToPoint.family, endpoints, npart, t', xu, localAt]
              | inr e' =>
                by_cases ee : e' = e
                · subst e'
                  simp [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
                    PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, transit, t']
                  rfl
                · have npart : (PointToPoint.fifo e' : Automaton (List Frame) (Act Node Edge)).role (.send e .notify) = .absent := by
                    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
                  simp [Participates, PointToPoint.family, npart, transit, t', ee]
          · exact ⟨s, t, ev⟩
      · exact ⟨s, t, ev⟩
    obtain ⟨s, t, sentEv⟩ := sentNotify
    obtain ⟨d, _, rx, recvEv, _⟩ :=
      PointToPoint.network_send_eventually_received (endpoints G root w) (processTasks G root w) r e fair sentEv
    have hs := notify_local_step G root w (fair.1.2 d _ rx recvEv) (i := v)
      (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt])
    obtain ⟨_, hrx⟩ := hs
    have stEq : r.stateAt (d + 1) = rx := by simp [Path.stateAt, recvEv]
    refine ⟨d + 1, ?_⟩
    rw [stEq, hrx]
    have nstop := not_stopped_of_no_stops G root w fair.1 live d v
    by_cases already : (localAt (r.stateAt d) v).notified = true
    · simp [nstop, already]
    · have hf : (localAt (r.stateAt d) v).notified = false := Bool.eq_false_iff.mpr already
      simp [nstop, hf]
  have reachNotified : ∀ i c, WalkCost G w root i c → ∃ m, (localAt (r.stateAt m) i).notified = true := by
    intro i c wc
    induction wc with
    | zero => exact ⟨k + 1, rootNotified⟩
    | @extend e c' _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact notifyStep e rfl rfl hm
  refine ⟨k, u, hkEv, ?_, ?_⟩
  · -- Reachable node `i` announces exact shortest distance once, after `k`.
    intro i ⟨c0, wc0⟩
    obtain ⟨m0, hn0⟩ := reachNotified i c0 wc0
    let m := max m0 (k + 1)
    have hnM := notified_persists G root w fair.1 (le_max_left m0 (k + 1)) hn0
    have mk : k ≤ m := (Nat.le_succ k).trans (le_max_right m0 (k + 1))
    -- Extract exact shortest distance `d` from `distCorrectPref i`.
    obtain ⟨noneIff, someSpec⟩ := distCorrectPref i
    have distSome : ∃ d, (localAt (r.stateAt k) i).det.work.distance = some d := by
      cases hd : (localAt (r.stateAt k) i).det.work.distance with
      | none => exact ((noneIff.mp hd) ⟨c0, wc0⟩).elim
      | some d => exact ⟨d, rfl⟩
    obtain ⟨d, hdK⟩ := distSome
    obtain ⟨wcD, minD⟩ := someSpec d hdK
    -- Show `.respond i _` occurs via weak fairness of `(.inl i, .inr (.inr ()))`.
    have hasResp : ∃ j d' t, r.events.get? j = some (.respond i d', t) := by
      rcases fair.2 ⟨.inl i, .inr (.inr ())⟩ with occ | dis
      · obtain ⟨j, _, a, t, ev, mem⟩ := occ m
        cases a with
        | invoke _ x => exact x.elim
        | respond l d' =>
          have li : l = i := by
            by_cases h : l = i
            · exact h
            · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, h] at mem
          subst li
          exact ⟨j, d', t, ev⟩
        | send _ frame =>
          cases frame with
          | notify => simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
          | detector f => cases f <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
        | internal _ b =>
          cases b <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
        | receive _ _ | stop _ =>
          simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
      · obtain ⟨j, mj, off⟩ := dis m
        by_cases annJ : (localAt (r.stateAt j) i).announced = true
        · obtain ⟨j', _, d', t, ev⟩ := announced_has_respond G root w fair.1 annJ
          exact ⟨j', d', t, ev⟩
        · exfalso
          apply off
          have annFalse : (localAt (r.stateAt j) i).announced = false := Bool.eq_false_iff.mpr annJ
          have hnJ := notified_persists G root w fair.1 mj hnM
          have hdJ : (localAt (r.stateAt j) i).det.work.distance = some d :=
            ((frozen j (mk.trans mj)).2 i).trans hdK
          let t' : Config Node Edge := fun comp => match comp with
            | .inl x => if x = i then {localAt (r.stateAt j) i with announced := true} else localAt (r.stateAt j) x
            | .inr e' => transit (r.stateAt j) e'
          refine ⟨.respond i d, t', ?_, ?_, ?_⟩
          · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf]
          · exact familyRole_ne_absent_of _ (.inl i)
              (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control])
          · intro comp
            cases comp with
            | inl x =>
              by_cases xi : x = i
              · subst xi
                have part : (process G root w x).role (.respond x d) ≠ .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control]
                simp only [Participates, PointToPoint.family, endpoints, part, ↓reduceIte, t']
                exact ⟨rfl, not_stopped_of_no_stops G root w fair.1 live j x, hnJ, annFalse, hdJ, rfl⟩
              · have npart : (process G root w x).role (.respond i d) = .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm xi]
                simp [Participates, PointToPoint.family, endpoints, npart, t', xi, localAt]
            | inr e' =>
              have npart : (PointToPoint.fifo e' : Automaton (List Frame) (Act Node Edge)).role (.respond i d) = .absent := by
                simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
              simp [Participates, PointToPoint.family, npart, transit, t']
    obtain ⟨j, d', t, ev⟩ := hasResp
    have kj : k < j := respAfterK j i d' t ev
    have hs := notify_local_step G root w (fair.1.2 j _ t ev) (i := i)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    have hd'Eq : some d' = some d :=
      hs.2.2.2.2.1.symm.trans (((frozen j kj.le).2 i).trans hdK)
    have d'Eq : d' = d := Option.some.inj hd'Eq
    subst d'Eq
    exact ⟨j, kj, d', t, ev, wcD, minD, fun j' d'' t' ev' => respUnique i j' j d'' d' t' t ev' ev⟩
  · -- Unreachable node `i` never announces.
    intro i unreach j d t ev
    have hs := notify_local_step G root w (fair.1.2 j _ t ev) (i := i)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    exact unreach ((notified_and_announced_invariants G root w fair.1 j).1 i hs.2.2.1).1
```

<a id="async-hybrid-bfs-parallel-time"></a>

## §15.4 · Multi-epoch hybrid BFS and parallel critical-path time · How does multi-epoch hybrid BFS achieve an edge-independent parallel time bound?

Per-port traffic bounds (at most 2w + 1 work sends, 2w + 1 ack sends, and 4w + 2 queued packets per port) combine with FIFO wire-flush caps and four-phase critical-path folding to eliminate |E| from the elapsed-time bound.

#### fair_hybrid_bfs_correct

Every weakly fair, stop-free, positive-width execution reaches root finish and causes each reachable node to output its exact minimum-hop distance once.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSEpochTerminalOutput.lean#L200)

```lean
/-- The composed protocol returns the exact minimum-hop distance once at
each reachable process. A return at an unreachable process is impossible. -/
theorem fair_hybrid_bfs_correct (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) (positive : 0 < width) :
    ∃ n, finishedAt r G root n ∧
      (∀ i d, i ∈ frontier G root d ↔ ∃ k > n, ∃ t, r.events.get? k = some (.respond i d,t)) ∧
      ∀ i j k d d' s t, r.events.get? j = some (.respond i d,s) →
        r.events.get? k = some (.respond i d',t) → j = k := by
  obtain ⟨n,completed⟩ := fair_hybrid_root_finishes fair noStops positive
  refine ⟨n,completed,?_,?_⟩
  · intro i d
    constructor
    · intro exactDepth
      exact labeled_vertex_eventually_outputs fair noStops completed ((completed.2.1.1 i d).mpr exactDepth)
    · rintro ⟨k,after,t,output⟩
      obtain ⟨⟨s,finish⟩,snapshot,cut,running,epochs⟩ := completed
      have known := (actual_output_after_root_finish fair.1 output).1
      rw [(terminal_from_root_finish fair.1 noStops finish cut k after).core] at known
      exact (snapshot.1 i d).mp known
  · intro i j k d d' s t a b
    rcases Nat.lt_trichotomy j k with earlier | same | later
    · exact (no_second_terminal_output fair.1 noStops completed earlier a b).elim
    · exact same
    · exact (no_second_terminal_output fair.1 noStops completed later b a).elim
```

#### fair_hybrid_total_sends_hop_bound

Bounds all physical sends across every finite prefix by (⌈H/w⌉ + 1) · 2(3|E|w + |E|) + |E|.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSEpochGlobalCost.lean#L141)

```lean
/-- If H bounds the shortest-hop depths of all root-reachable vertices,
at most ceil(H / width) growth rounds and one final round are charged. -/
theorem fair_hybrid_total_sends_hop_bound (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) (positive : 0 < width) (H : Nat)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) (length : Nat) :
    PointToPoint.sendCount r length ≤ (((H+width-1)/width)+1) *
      roundSendBudget (Fintype.card Edge) width + Fintype.card Edge := by
  let cap := (H+width-1)/width
  have decreases (h : Nat) (before next : Node → Option Nat)
      (kept : ∀ i, (before i).isSome = true → (next i).isSome = true)
      (growth : ∃ i, before i = none ∧ (next i).isSome = true)
      (layer : ∃ i d, (blockAt width h).base < d ∧ i ∈ frontier G root d) :
      cap-(h+1) < cap-h := by
    obtain ⟨i,d,beyond,found⟩ := layer
    have within := reachableWithin i d found
    change h*width < d at beyond
    have nextFits : h+1 ≤ cap := by
      apply (Nat.le_div_iff_mul_le positive).mpr
      rw [Nat.add_mul,Nat.one_mul]
      omega
    omega
  have sends := whole_run_sends_bound fair noStops positive
    (allowance := fun h _ => cap-h) decreases length
  simpa only [Nat.sub_zero] using sends
```

#### terminal_all_reachable_output_within_parallel_bound

After root finish, every reachable node at hop distance at most H outputs its exact distance within H(ℓ + wireD) + ℓ.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSTerminalParallelTime.lean#L331)

```lean
/-- End-to-end parallel terminal dissemination bound: once root finishes at `n`,
every reachable vertex within hop depth `H` outputs its exact shortest-path
distance within `H * (ell + wireD) + ell` elapsed time. -/
theorem terminal_all_reachable_output_within_parallel_bound
    (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (clock : r.Admissible (tasks G root width) bound time)
    {ell wireD : ℝ≥0}
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e),.inr (.inr (.inl ⟨e,rfl⟩))⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Node, ∃ b, bound ⟨.inl i,.inr (.inr (.inr (.inr ())))⟩ = some b ∧ b.val ≤ ell)
    {n H : Nat} (completed : finishedAt r G root n)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) :
    ∀ i d, i ∈ frontier G root d →
      ∃ j > n, ∃ t, r.events.get? j = some (.respond i d,t) ∧
        time (j+1) ≤ time (n+1) + (H : ℝ≥0) * (ell + wireD) + ell := by
  intro i d mem
  have known : (node (r.stateAt n) i).core.search.work.distance = some d :=
    (completed.2.1.1 i d).mpr mem
  obtain ⟨j,after,t,hit,boundTime⟩ :=
    terminal_labeled_outputs_by run noStops clock wire sendCap respCap completed known
  have dLeH : (d : ℝ≥0) ≤ (H : ℝ≥0) := Nat.cast_le.mpr (reachableWithin i d mem)
  refine ⟨j,after,t,hit,boundTime.trans ?_⟩
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right dLeH zero_le)) le_rfl
```

#### wire_delivery_cap_of_fifo_cap

Derives an explicit WireDeliveryCap of Q · d_wire from concrete FIFO head-delivery caps d_wire and global transit occupancy at most Q.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSEpochPortBounds.lean#L1184)

```lean
/-- Concrete FIFO head-delivery cap `d_wire` + per-port transit occupancy bound `Q` yields
`WireDeliveryCap r time (Q * d_wire)` directly from `Admissible`. -/
theorem wire_delivery_cap_of_fifo_cap
    (run : r.IsExecution (network G root width))
    (clock : r.Admissible (tasks G root width) bound time)
    {Q : Nat} {d_wire : ℝ≥0}
    (hTransitLe : ∀ e n, (transit (r.stateAt n) e).length ≤ Q)
    (fifoCap : ∀ e : Edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire) :
    WireDeliveryCap r time ((Q : ℝ≥0) * d_wire) := by
  intro e i p s hSend
  obtain ⟨bDur, hbEq, hbLe⟩ := fifoCap e
  have hPost : r.stateAt (i + 1) = s := by simp [Path.stateAt, hSend]
  have hApp : transit s e = transit (r.stateAt i) e ++ [p] :=
    fifo_appended (run.2 i (.send e p) s hSend)
  have hLen1 : (transit (r.stateAt i) e).length + 1 ≤ Q := by
    have hL := hTransitLe e (i + 1)
    rw [hPost, hApp, List.length_append, List.length_singleton] at hL
    exact hL
  have hFifoEnabled : ∀ k hd tl, transit (r.stateAt k) e = hd :: tl →
      (tasks G root width).Enabled ⟨.inr e, ()⟩ (r.stateAt k) := by
    intro k hd tl hEq
    let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    have hNonempty : transit (r.stateAt k) e ≠ [] := by rw [hEq]; exact List.cons_ne_nil hd tl
    have hLoc := (LabeledFIFO.deliveryTask_enabled_iff (Act := Act Node Edge)
      (PointToPoint.port e) (PointToPoint.Action.receive e)
      (fun packet => by simp [PointToPoint.port]) (transit (r.stateAt k) e)).mpr hNonempty
    exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
      (r.stateAt k) (.inr e) ()).mpr hLoc
  have hHeadDeliver : ∀ k hd tl, transit (r.stateAt k) e = hd :: tl →
      ∃ j ≥ k, ∃ t suf, r.events.get? j = some (.receive e hd, t) ∧
        transit (r.stateAt (j + 1)) e = tl ++ suf ∧
        time (j + 1) ≤ time k + d_wire := by
    intro k hd tl hEq
    obtain ⟨j, hkj, ⟨actJ, tJ, hEvJ, hMemJ | hDisJ⟩, hTimeJ, hNoClose⟩ :=
      clock.firstClose hbEq (hFifoEnabled k hd tl hEq)
    all_goals
      have hBefore : ∀ m, k ≤ m → m ≤ j → ∃ suf, transit (r.stateAt m) e = hd :: (tl ++ suf) := by
        intro m hkm hmj
        induction m, hkm using Nat.le_induction with
        | base => exact ⟨[], by simpa using hEq⟩
        | succ m' hm' ihM =>
          obtain ⟨suf, hEq'⟩ := ihM (by omega)
          cases hEvM : r.events.get? m' with
          | none => exact ⟨suf, by simpa [Path.stateAt, hEvM] using hEq'⟩
          | some evM =>
            rcases evM with ⟨actM, uM⟩
            have hPM : r.stateAt (m' + 1) = uM := by simp [Path.stateAt, hEvM]
            have hStepM := run.2 m' actM uM hEvM
            cases actM with
            | send e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                have hA := fifo_appended hStepM
                exact ⟨suf ++ [p'], by rw [hPM, hA, hEq']; simp [List.append_assoc]⟩
              · have hO := fifo_other_action hStepM (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
                exact ⟨suf, by rw [hPM, hO]; exact hEq'⟩
            | receive e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                exfalso
                exact hNoClose m' hm' (by omega)
                  ⟨.receive e p', uM, hEvM, Or.inl (by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port])⟩
              · have hO := fifo_other_action hStepM (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
                exact ⟨suf, by rw [hPM, hO]; exact hEq'⟩
            | internal _ _ | respond _ _ | stop _ =>
              have hO := fifo_other_action (e := e) hStepM (fun _ => ⟨by simp, by simp⟩)
              exact ⟨suf, by rw [hPM, hO]; exact hEq'⟩
            | invoke _ x => exact x.elim
      obtain ⟨sufJ, hEqJ⟩ := hBefore j hkj le_rfl
    · cases actJ with
      | receive e' p' =>
        have hEqE : e' = e := by
          simpa [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] using hMemJ
        subst e'
        have hHd := fifo_received_head (run.2 j (.receive e p') tJ hEvJ)
        rw [hEqJ] at hHd
        obtain ⟨hpEq, hTlEq⟩ := List.cons.inj hHd
        subst hpEq
        have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
        exact ⟨j, hkj, tJ, sufJ, hEvJ, hPJ ▸ hTlEq.symm, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
      | _ => simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] at hMemJ
    · rw [← Path.poststate hEvJ] at hDisJ
      have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
      have hStepJ := run.2 j actJ tJ hEvJ
      cases actJ with
      | send e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hA := fifo_appended hStepJ
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ ++ [p']) (by rw [hPJ, hA, hEqJ]; simp [List.append_assoc]))
        · have hO := fifo_other_action hStepJ (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | receive e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hHd := fifo_received_head hStepJ
          rw [hEqJ] at hHd
          obtain ⟨hpEq, hTlEq⟩ := List.cons.inj hHd
          subst hpEq
          exact ⟨j, hkj, tJ, sufJ, hEvJ, hPJ ▸ hTlEq.symm, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
        · have hO := fifo_other_action hStepJ (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | internal _ _ | respond _ _ | stop _ =>
        have hO := fifo_other_action (e := e) hStepJ (fun _ => ⟨by simp, by simp⟩)
        exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | invoke _ x => exact x.elim
  have hTrack : ∀ (preLen : Nat) (k : Nat) (pre suf : List Packet),
      pre.length ≤ preLen →
      transit (r.stateAt k) e = pre ++ p :: suf →
      ∃ j ≥ k, ∃ t, r.events.get? j = some (.receive e p, t) ∧
        time (j + 1) ≤ time k + ((preLen + 1 : Nat) : ℝ≥0) * d_wire := by
    intro preLen
    induction preLen with
    | zero =>
      intro k pre suf hPre0 hEq
      have hNil : pre = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hPre0)
      subst hNil; simp only [List.nil_append] at hEq
      obtain ⟨j, hkj, t, _, hEv, _, hTime⟩ := hHeadDeliver k p suf hEq
      exact ⟨j, hkj, t, hEv, by simpa using hTime⟩
    | succ preLen' ih =>
      intro k pre suf hPre hEq
      cases pre with
      | nil =>
        simp only [List.nil_append] at hEq
        obtain ⟨j, hkj, t, _, hEv, _, hTime⟩ := hHeadDeliver k p suf hEq
        refine ⟨j, hkj, t, hEv, hTime.trans (add_le_add le_rfl ?_)⟩
        have h1 : (1 : ℝ≥0) ≤ ((preLen' + 1 + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos (preLen' + 1)
        simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ d_wire)
      | cons hd pre' =>
        simp only [List.cons_append] at hEq
        obtain ⟨j1, hkj1, _, suf1, _, hNext1, hTime1⟩ := hHeadDeliver k hd (pre' ++ p :: suf) hEq
        have hNextEq : transit (r.stateAt (j1 + 1)) e = pre' ++ p :: (suf ++ suf1) := by
          rw [hNext1, List.append_assoc, List.cons_append]
        obtain ⟨j2, hj12, t2, hEv2, hTime2⟩ := ih (j1 + 1) pre' (suf ++ suf1) (by simp at hPre; omega) hNextEq
        refine ⟨j2, by omega, t2, hEv2, ?_⟩
        calc time (j2 + 1) ≤ time (j1 + 1) + ((preLen' + 1 : Nat) : ℝ≥0) * d_wire := hTime2
          _ ≤ (time k + d_wire) + ((preLen' + 1 : Nat) : ℝ≥0) * d_wire := add_le_add hTime1 le_rfl
          _ = time k + ((preLen' + 1 + 1 : Nat) : ℝ≥0) * d_wire := by push_cast; ring
  have hInitEq : transit (r.stateAt (i + 1)) e = transit (r.stateAt i) e ++ p :: [] := by
    rw [hPost, hApp]
  obtain ⟨j, hij, t, hRecv, hTime⟩ :=
    hTrack (transit (r.stateAt i) e).length (i + 1) (transit (r.stateAt i) e) [] le_rfl hInitEq
  refine ⟨j, by omega, t, hRecv, hTime.trans (add_le_add le_rfl ?_)⟩
  have hLeQ : (((transit (r.stateAt i) e).length + 1 : Nat) : ℝ≥0) ≤ (Q : ℝ≥0) := by exact_mod_cast hLen1
  exact mul_le_mul_of_nonneg_right hLeQ (zero_le : (0 : ℝ≥0) ≤ d_wire)
```

#### wire_flush_cap_of_fifo_cap

Derives WireFlushCap (peeling all pre-existing queued packets within Q · d_wire even with duplicate identical payloads) from concrete FIFO head-delivery caps d_wire.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSEpochParallelTime.lean#L2392)

```lean
/-- Concrete FIFO head-delivery cap `d_wire` + global transit occupancy bound `Q` yields
`WireFlushCap r time (Q * d_wire)` directly from `Admissible`. -/
theorem wire_flush_cap_of_fifo_cap
    (run : r.IsExecution (network G root width))
    (clock : r.Admissible (tasks G root width) bound time)
    {Q : Nat} {d_wire : ℝ≥0}
    (hTransitLe : ∀ e n, (transit (r.stateAt n) e).length ≤ Q)
    (fifoCap : ∀ e : Edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire) :
    WireFlushCap r time ((Q : ℝ≥0) * d_wire) := by
  intro e k0
  obtain ⟨bDur, hbEq, hbLe⟩ := fifoCap e
  have hFifoEnabled : ∀ k hd tl, transit (r.stateAt k) e = hd :: tl →
      (tasks G root width).Enabled ⟨.inr e, ()⟩ (r.stateAt k) := by
    intro k hd tl hEq
    let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    have hNonempty : transit (r.stateAt k) e ≠ [] := by rw [hEq]; exact List.cons_ne_nil hd tl
    have hLoc := (LabeledFIFO.deliveryTask_enabled_iff (Act := Act Node Edge)
      (PointToPoint.port e) (PointToPoint.Action.receive e)
      (fun packet => by simp [PointToPoint.port]) (transit (r.stateAt k) e)).mpr hNonempty
    exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
      (r.stateAt k) (.inr e) ()).mpr hLoc
  have hHeadPop : ∀ k hd tl, transit (r.stateAt k) e = hd :: tl →
      ∃ j ≥ k, ∃ suf, transit (r.stateAt (j + 1)) e = tl ++ suf ∧
        (∀ p ∈ suf, ∃ sIdx, k ≤ sIdx ∧ sIdx ≤ j ∧ ∃ u, r.events.get? sIdx = some (.send e p, u)) ∧
        time (j + 1) ≤ time k + d_wire := by
    intro k hd tl hEq
    obtain ⟨j, hkj, ⟨actJ, tJ, hEvJ, hMemJ | hDisJ⟩, hTimeJ, hNoClose⟩ :=
      clock.firstClose hbEq (hFifoEnabled k hd tl hEq)
    all_goals
      have hBefore : ∀ m, k ≤ m → m ≤ j → ∃ suf, transit (r.stateAt m) e = hd :: (tl ++ suf) ∧
          ∀ p ∈ suf, ∃ sIdx, k ≤ sIdx ∧ sIdx < m ∧ ∃ u, r.events.get? sIdx = some (.send e p, u) := by
        intro m hkm hmj
        induction m, hkm using Nat.le_induction with
        | base => exact ⟨[], by simpa using hEq, fun _ h => by cases h⟩
        | succ m' hm' ihM =>
          obtain ⟨suf, hEq', hOrig'⟩ := ihM (by omega)
          cases hEvM : r.events.get? m' with
          | none =>
            refine ⟨suf, by simpa [Path.stateAt, hEvM] using hEq', fun p hp => ?_⟩
            obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp
            exact ⟨sIdx, h1, by omega, u, hE⟩
          | some evM =>
            rcases evM with ⟨actM, uM⟩
            have hPM : r.stateAt (m' + 1) = uM := by simp [Path.stateAt, hEvM]
            have hStepM := run.2 m' actM uM hEvM
            cases actM with
            | send e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                have hA := fifo_appended' hStepM
                refine ⟨suf ++ [p'], by rw [hPM, hA, hEq']; simp [List.append_assoc], fun p hp => ?_⟩
                rcases List.mem_append.mp hp with hO | hN
                · obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hO; exact ⟨sIdx, h1, by omega, u, hE⟩
                · simp only [List.mem_singleton] at hN; subst hN
                  exact ⟨m', hm', Nat.lt_succ_self m', uM, hEvM⟩
              · have hO := fifo_other_action' hStepM (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
                refine ⟨suf, by rw [hPM, hO]; exact hEq', fun p hp => ?_⟩
                obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
            | receive e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                exfalso; exact hNoClose m' hm' (by omega)
                  ⟨.receive e p', uM, hEvM, Or.inl (by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port])⟩
              · have hO := fifo_other_action' hStepM (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
                refine ⟨suf, by rw [hPM, hO]; exact hEq', fun p hp => ?_⟩
                obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
            | internal _ _ | respond _ _ | stop _ =>
              have hO := fifo_other_action' (e := e) hStepM (fun _ => ⟨by simp, by simp⟩)
              refine ⟨suf, by rw [hPM, hO]; exact hEq', fun p hp => ?_⟩
              obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
            | invoke _ x => exact x.elim
      obtain ⟨sufJ, hEqJ, hOrigJ⟩ := hBefore j hkj le_rfl
    · cases actJ with
      | receive e' p' =>
        have hEqE : e' = e := by
          simpa [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] using hMemJ
        subst e'
        have hHd := fifo_received_head' (run.2 j (.receive e p') tJ hEvJ)
        rw [hEqJ] at hHd
        obtain ⟨_, hTlEq⟩ := List.cons.inj hHd
        have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
        refine ⟨j, hkj, sufJ, hPJ ▸ hTlEq.symm, fun p hp => ?_, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
        obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrigJ p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
      | _ => simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] at hMemJ
    · rw [← Path.poststate hEvJ] at hDisJ
      have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
      have hStepJ := run.2 j actJ tJ hEvJ
      cases actJ with
      | send e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hA := fifo_appended' hStepJ
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ ++ [p']) (by rw [hPJ, hA, hEqJ]; simp [List.append_assoc]))
        · have hO := fifo_other_action' hStepJ (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | receive e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hHd := fifo_received_head' hStepJ
          rw [hEqJ] at hHd
          obtain ⟨_, hTlEq⟩ := List.cons.inj hHd
          refine ⟨j, hkj, sufJ, hPJ ▸ hTlEq.symm, fun p hp => ?_, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
          obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrigJ p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
        · have hO := fifo_other_action' hStepJ (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | internal _ _ | respond _ _ | stop _ =>
        have hO := fifo_other_action' (e := e) hStepJ (fun _ => ⟨by simp, by simp⟩)
        exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | invoke _ x => exact x.elim
  have hFlush : ∀ (len : Nat) (k : Nat) (pre suf : List Packet),
      pre.length ≤ len →
      transit (r.stateAt k) e = pre ++ suf →
      (∀ p ∈ suf, ∃ sIdx, k0 ≤ sIdx ∧ sIdx < k ∧ ∃ u, r.events.get? sIdx = some (.send e p, u)) →
      k0 ≤ k →
      ∃ m ≥ k, time m ≤ time k + (len : ℝ≥0) * d_wire ∧
        ∀ p ∈ transit (r.stateAt m) e, ∃ j, k0 ≤ j ∧ j < m ∧ ∃ u, r.events.get? j = some (.send e p, u) := by
    intro len
    induction len with
    | zero =>
      intro k pre suf hLen hEq hSuf _
      have hNil : pre = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
      subst hNil; simp only [List.nil_append] at hEq
      exact ⟨k, le_rfl, by simp, fun p hp => hSuf p (hEq ▸ hp)⟩
    | succ len' ih =>
      intro k pre suf hLen hEq hSuf hk0k
      cases pre with
      | nil =>
        simp only [List.nil_append] at hEq
        exact ⟨k, le_rfl, le_add_of_nonneg_right (by positivity), fun p hp => hSuf p (hEq ▸ hp)⟩
      | cons hd pre' =>
        simp only [List.cons_append] at hEq
        obtain ⟨j1, hkj1, suf1, hNext1, hOrig1, hTime1⟩ := hHeadPop k hd (pre' ++ suf) hEq
        have hNextEq : transit (r.stateAt (j1 + 1)) e = pre' ++ (suf ++ suf1) := by
          rw [hNext1, List.append_assoc]
        have hSufNew : ∀ p ∈ suf ++ suf1, ∃ sIdx, k0 ≤ sIdx ∧ sIdx < j1 + 1 ∧ ∃ u, r.events.get? sIdx = some (.send e p, u) := by
          intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨sIdx, a1, a2, u, hE⟩ := hSuf p h1; exact ⟨sIdx, a1, by omega, u, hE⟩
          · obtain ⟨sIdx, a1, a2, u, hE⟩ := hOrig1 p h2; exact ⟨sIdx, by omega, by omega, u, hE⟩
        obtain ⟨m, hj1m, hTimeM, hOrigM⟩ := ih (j1 + 1) pre' (suf ++ suf1) (by simp at hLen; omega) hNextEq hSufNew (by omega)
        refine ⟨m, by omega, ?_, hOrigM⟩
        calc time m ≤ time (j1 + 1) + (len' : ℝ≥0) * d_wire := hTimeM
          _ ≤ (time k + d_wire) + (len' : ℝ≥0) * d_wire := add_le_add hTime1 le_rfl
          _ = time k + ((len' + 1 : Nat) : ℝ≥0) * d_wire := by push_cast; ring
  obtain ⟨m, hm, hTm, hOrig⟩ := hFlush Q k0 (transit (r.stateAt k0) e) [] (hTransitLe e k0)
    (by simp) (fun _ h => by cases h) le_rfl
  exact ⟨m, hm, hTm, hOrig⟩
```

#### global_transit_length_le

Proves that every directed FIFO channel holds at most 4w + 2 packets at every step of a weakly fair, stop-free, positive-width execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSEpochParallelTime.lean#L4214)

```lean
/-- Global per-port transit occupancy bound `≤ 4 * width + 2` for ALL `m : Nat`
(combining pre-finish epoch windows `≤ 4 * width + 2` and post-finish terminal broadcast `≤ 1`). -/
theorem global_transit_length_le
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (posWidth : 0 < width) :
    ∀ e m, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
  classical
  have run := fair.1
  -- Chain epochs using `fair_actual_epoch_closes` + `epoch_port_traffic_bounds` (no clock needed!)
  -- until `finishedAt r G root finishIdx` (at most `Fintype.card Node` epochs by `budget_until_finish`!):
  have hPre : ∃ finishIdx, finishedAt r G root finishIdx ∧
      ∀ m ≤ finishIdx + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
    let unreached := fun (old : Node → Option Nat) =>
      (Finset.univ.filter (fun i : Node => old i = none)).card
    have hChain : ∀ rem (first epoch : Nat) (old : Node → Option Nat) (parents : Node → Option Edge),
        unreached old ≤ rem →
        PhaseSeed G root width r first epoch old parents →
        (∀ m ≤ first, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2) →
        ∃ finishIdx ≥ first, finishedAt r G root finishIdx ∧
          ∀ m ≤ finishIdx + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
      intro rem
      induction rem with
      | zero =>
        intro first epoch old parents hRem0 seed hPreTr
        have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
          fun i d h => ((seed.exactDepths i d).mp h).1
        obtain ⟨nClose, hge, tClose, hEvClose⟩ :=
          fair_actual_epoch_closes fair noStops seed.valid seed.init oldWithin
        have hExK : ∃ k, ∃ t, r.events.get? (first + k) = some (.internal root .close, t) :=
          ⟨nClose - first, tClose, by rw [show first + (nClose - first) = nClose by omega]; exact hEvClose⟩
        let k := Nat.find hExK
        obtain ⟨tK, hEvK⟩ := Nat.find_spec hExK
        have hWin := window_to_first_close run seed hEvK (fun j hj s h => Nat.find_min hExK hj ⟨s, h⟩)
        have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
        have hCut : ClosedCut G root (r.stateAt (first + (k + 1))) :=
          hPostClose.symm ▸ actual_close_barrier run noStops seed.valid hWin seed.init seed.exactDepths seed.correctParents hEvK
        have hRunR := (actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).running root
        have hDecOr : ∃ uDec, r.events.get? (first + (k + 1)) = some (.internal root .advance, uDec) ∨
            r.events.get? (first + (k + 1)) = some (.internal root .finish, uDec) := by
          rcases fair_barrier_decides fair noStops (first + (k + 1)) hCut hRunR with ⟨u, h⟩ | ⟨u, h⟩
          · exact ⟨u, Or.inl h⟩
          · exact ⟨u, Or.inr h⟩
        obtain ⟨uDec, hDec⟩ := hDecOr
        have hTrEp : ∀ m, first ≤ m → m ≤ first + (k + 1) + 1 → ∀ e,
            (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
          intro m hm1 hm2 e
          by_cases hEnd : m = first + (k + 1) + 1
          · subst hEnd
            have hPostD : r.stateAt (first + (k + 1) + 1) = uDec := by
              rcases hDec with hA | hF
              · simp [Path.stateAt, hA]
              · simp [Path.stateAt, hF]
            have hEqTr : transit uDec e = transit (r.stateAt (first + (k + 1))) e := by
              rcases hDec with hA | hF
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hA) (fun _ => ⟨by simp, by simp⟩)
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hF) (fun _ => ⟨by simp, by simp⟩)
            rw [hPostD, hEqTr, hCut.empty e]; simp
          · have hBnd := (epoch_port_traffic_bounds run noStops seed.valid hWin seed.init oldWithin posWidth e).2.2.2
              (m - first) (by omega)
            rw [show first + (m - first) = m by omega] at hBnd; exact hBnd
        rcases hDec with hAdv | hFin
        · exfalso
          have hFlag := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
            seed.exactDepths seed.correctParents hEvK
          have hFoundT : (node tK root).found = true := by
            rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hAdv)).2.2.2.2.2.1
          obtain ⟨i, d, hGt, _, hFr⟩ := hFlag.mp hFoundT
          have hNone : old i = none := by
            cases hO : old i with
            | none => rfl
            | some d0 =>
              have hEx := (seed.exactDepths i d0).mp hO
              exact absurd hEx.2.1 (hFr.2 d0 (by omega))
          have hPos : 0 < unreached old := Finset.card_pos.mpr ⟨i, by simp [hNone]⟩
          omega
        · have hSnap := actual_close_snapshot run noStops seed.valid hWin seed.init
            seed.exactDepths seed.correctParents hEvK
          have hCov := actual_close_then_finish_covers run noStops seed.valid hWin seed.init
            seed.initialBits seed.exactDepths seed.correctParents posWidth hEvK hFin
          have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
          have hStab := actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl
          have hCloseMove := run.2 _ _ _ hEvK
          have hRootUpd := (close_local_update hCloseMove).2
          have hLocEq : ∀ i,
              (node (r.stateAt (first + (k + 1))) i).core.search.work.distance =
                (node (r.stateAt (first + k)) i).core.search.work.distance ∧
              (node (r.stateAt (first + (k + 1))) i).core.search.work.parent =
                (node (r.stateAt (first + k)) i).core.search.work.parent ∧
              (node (r.stateAt (first + (k + 1))) i).core.children =
                (node (r.stateAt (first + k)) i).core.children ∧
              (node (r.stateAt (first + (k + 1))) i).epoch =
                (node (r.stateAt (first + k)) i).epoch := by
            intro i; rw [hPostClose]
            by_cases hi : root = i
            · subst hi; rw [hRootUpd]; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [other_endpoint hCloseMove (show actor G (.internal root .close : Act Node Edge) ≠ i from hi)]
              exact ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨first + (k + 1), by omega, ⟨⟨uDec, hFin⟩, ⟨?_, ?_, ?_⟩, hCut, hStab.running, ?_⟩, ?_⟩
          · intro i d; rw [(hLocEq i).1]
            constructor
            · intro h; exact ((hSnap.1 i d).mp h).2
            · intro hFr
              obtain ⟨d', hd'Le, hW'⟩ := hCov i d hFr.1
              have hEqD : d ≤ d' := by by_contra hGt; push Not at hGt; exact hFr.2 d' hGt hW'
              exact (hSnap.1 i d).mpr ⟨hEqD.trans (hd'Le.trans (Nat.le_add_right _ _)), hFr⟩
          · intro i d hD; change (node (r.stateAt (first + (k + 1))) i).core.search.work.distance = some (d + 1) at hD
            rw [(hLocEq i).1] at hD
            obtain ⟨e, hPar, hTgt, hSrcD⟩ := hSnap.2.1 i d hD
            exact ⟨e, by simpa only [(hLocEq i).2.1] using hPar, hTgt, by simpa only [(hLocEq (G.source e)).1] using hSrcD⟩
          · intro e; rw [(hLocEq (G.source e)).2.2.1, (hLocEq (G.target e)).2.1]; exact hSnap.2.2.1 e
          · intro i d hD
            have hBefore := actual_phase_interval run noStops seed.valid hWin k (Nat.le_succ _)
            rw [hStab.rootEpoch, (hLocEq i).2.2.2]
            have hPrevD : (node (r.stateAt (first + k)) i).core.search.work.distance = some d := by
              rw [← (hLocEq i).1]; exact hD
            obtain ⟨hIn, hLayer⟩ := (hSnap.1 i d).mp hPrevD
            have hBit : (node tK root).found = false := by
              rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hFin)).2.2.2.2.2.1
            have hGrowth := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
              seed.exactDepths seed.correctParents hEvK
            have hOldB : d ≤ (blockAt width epoch).base := by
              by_contra! hBey
              have hY := hGrowth.mpr ⟨i, d, hBey, hIn, hLayer⟩
              rw [hBit] at hY; cases hY
            have hKnownOld := (seed.exactDepths i d).mpr ⟨hOldB, hLayer⟩
            have hReach := Integrated.recorded_old_vertex_in_tree
              (fun j d0 h0 => ((seed.exactDepths j d0).mp h0).2) seed.correctParents hKnownOld
            obtain ⟨path0, legal0, nonstop0, matching0, report0⟩ :=
              actual_close_projects_to_report run noStops seed.valid hWin seed.init hEvK
            have hSt := Integrated.report_old_tree_started legal0 nonstop0 report0 hReach
            rw [matching0] at hSt
            change (phaseView epoch (node (r.stateAt (first + k)) i)).core.search.started = true at hSt
            by_contra hDiff
            have hOlder : (node (r.stateAt (first + k)) i).epoch < epoch := lt_of_le_of_ne (hBefore.epochBound i) hDiff
            simp [phaseView, hOlder, reset] at hSt
          · intro m hm e
            by_cases hLeF : m ≤ first
            · exact hPreTr m hLeF e
            · exact hTrEp m (by omega) hm e
      | succ rem' ih =>
        intro first epoch old parents hRem seed hPreTr
        have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
          fun i d h => ((seed.exactDepths i d).mp h).1
        obtain ⟨nClose, hge, tClose, hEvClose⟩ :=
          fair_actual_epoch_closes fair noStops seed.valid seed.init oldWithin
        have hExK : ∃ k, ∃ t, r.events.get? (first + k) = some (.internal root .close, t) :=
          ⟨nClose - first, tClose, by rw [show first + (nClose - first) = nClose by omega]; exact hEvClose⟩
        let k := Nat.find hExK
        obtain ⟨tK, hEvK⟩ := Nat.find_spec hExK
        have hWin := window_to_first_close run seed hEvK (fun j hj s h => Nat.find_min hExK hj ⟨s, h⟩)
        have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
        have hCut : ClosedCut G root (r.stateAt (first + (k + 1))) :=
          hPostClose.symm ▸ actual_close_barrier run noStops seed.valid hWin seed.init seed.exactDepths seed.correctParents hEvK
        have hRunR := (actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).running root
        have hDecOr : ∃ uDec, r.events.get? (first + (k + 1)) = some (.internal root .advance, uDec) ∨
            r.events.get? (first + (k + 1)) = some (.internal root .finish, uDec) := by
          rcases fair_barrier_decides fair noStops (first + (k + 1)) hCut hRunR with ⟨u, h⟩ | ⟨u, h⟩
          · exact ⟨u, Or.inl h⟩
          · exact ⟨u, Or.inr h⟩
        obtain ⟨uDec, hDec⟩ := hDecOr
        have hTrEp : ∀ m, first ≤ m → m ≤ first + (k + 1) + 1 → ∀ e,
            (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
          intro m hm1 hm2 e
          by_cases hEnd : m = first + (k + 1) + 1
          · subst hEnd
            have hPostD : r.stateAt (first + (k + 1) + 1) = uDec := by
              rcases hDec with hA | hF
              · simp [Path.stateAt, hA]
              · simp [Path.stateAt, hF]
            have hEqTr : transit uDec e = transit (r.stateAt (first + (k + 1))) e := by
              rcases hDec with hA | hF
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hA) (fun _ => ⟨by simp, by simp⟩)
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hF) (fun _ => ⟨by simp, by simp⟩)
            rw [hPostD, hEqTr, hCut.empty e]; simp
          · have hBnd := (epoch_port_traffic_bounds run noStops seed.valid hWin seed.init oldWithin posWidth e).2.2.2
              (m - first) (by omega)
            rw [show first + (m - first) = m by omega] at hBnd; exact hBnd
        rcases hDec with hAdv | hFin
        · have hNext := actual_close_then_advance run noStops seed.valid hWin seed.init
            seed.exactDepths seed.correctParents hEvK hAdv
          have hPostAdv : r.stateAt (first + (k + 1) + 1) = uDec := by simp [Path.stateAt, hAdv]
          have hDisc := actual_advance_discovery_empty run hAdv hCut.empty
          rw [(actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).rootEpoch] at hDisc
          have hFlag := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
            seed.exactDepths seed.correctParents hEvK
          have hFoundT : (node tK root).found = true := by
            rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hAdv)).2.2.2.2.2.1
          obtain ⟨iNew, dNew, hGtNew, hLimNew, hFrNew⟩ := hFlag.mp hFoundT
          have hDecUnr : unreached (fun i => (node (r.stateAt (first + k)) i).core.search.work.distance) < unreached old := by
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun hEq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              cases hO : old j with
              | none => rfl
              | some d0 =>
                have hEx := (seed.exactDepths j d0).mp hO
                have hSome := (hNext.2.2.1 j d0).mpr ⟨hEx.1.trans (by simp [blockAt, Nat.add_mul]), hEx.2⟩
                dsimp only at hSome; rw [hj] at hSome; cases hSome
            · have hInOld : iNew ∈ Finset.univ.filter (fun j : Node => old j = none) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                cases hO : old iNew with
                | none => rfl
                | some d0 => exact absurd ((seed.exactDepths iNew d0).mp hO).2.1 (hFrNew.2 d0 (by have := ((seed.exactDepths iNew d0).mp hO).1; omega))
              rw [← hEq] at hInOld
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hInOld
              have hSome := (hNext.2.2.1 iNew dNew).mpr ⟨by simp only [blockAt, Block.limit, Nat.add_mul, Nat.one_mul] at hLimNew ⊢; omega, hFrNew⟩
              dsimp only at hSome; rw [hInOld] at hSome; cases hSome
          have hPreNext : ∀ m ≤ first + (k + 1) + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
            intro m hm e
            by_cases hLeF : m ≤ first
            · exact hPreTr m hLeF e
            · exact hTrEp m (by omega) hm e
          obtain ⟨finishIdx, hgeF, hFin, hTrAll⟩ :=
            ih (first + (k + 1) + 1) (epoch + 1)
              (fun i => (node (r.stateAt (first + k)) i).core.search.work.distance)
              (fun i => (node (r.stateAt (first + k)) i).core.search.work.parent)
              (by omega)
              ⟨hPostAdv.symm ▸ hNext.1, hPostAdv.symm ▸ hNext.2.1, hPostAdv.symm ▸ hDisc,
                hNext.2.2.1, hNext.2.2.2⟩
              hPreNext
          exact ⟨finishIdx, by omega, hFin, hTrAll⟩
        · have hSnap := actual_close_snapshot run noStops seed.valid hWin seed.init
            seed.exactDepths seed.correctParents hEvK
          have hCov := actual_close_then_finish_covers run noStops seed.valid hWin seed.init
            seed.initialBits seed.exactDepths seed.correctParents posWidth hEvK hFin
          have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
          have hStab := actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl
          have hCloseMove := run.2 _ _ _ hEvK
          have hRootUpd := (close_local_update hCloseMove).2
          have hLocEq : ∀ i,
              (node (r.stateAt (first + (k + 1))) i).core.search.work.distance =
                (node (r.stateAt (first + k)) i).core.search.work.distance ∧
              (node (r.stateAt (first + (k + 1))) i).core.search.work.parent =
                (node (r.stateAt (first + k)) i).core.search.work.parent ∧
              (node (r.stateAt (first + (k + 1))) i).core.children =
                (node (r.stateAt (first + k)) i).core.children ∧
              (node (r.stateAt (first + (k + 1))) i).epoch =
                (node (r.stateAt (first + k)) i).epoch := by
            intro i; rw [hPostClose]
            by_cases hi : root = i
            · subst hi; rw [hRootUpd]; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [other_endpoint hCloseMove (show actor G (.internal root .close : Act Node Edge) ≠ i from hi)]
              exact ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨first + (k + 1), by omega, ⟨⟨uDec, hFin⟩, ⟨?_, ?_, ?_⟩, hCut, hStab.running, ?_⟩, ?_⟩
          · intro i d; rw [(hLocEq i).1]
            constructor
            · intro h; exact ((hSnap.1 i d).mp h).2
            · intro hFr
              obtain ⟨d', hd'Le, hW'⟩ := hCov i d hFr.1
              have hEqD : d ≤ d' := by by_contra hGt; push Not at hGt; exact hFr.2 d' hGt hW'
              exact (hSnap.1 i d).mpr ⟨hEqD.trans (hd'Le.trans (Nat.le_add_right _ _)), hFr⟩
          · intro i d hD; change (node (r.stateAt (first + (k + 1))) i).core.search.work.distance = some (d + 1) at hD
            rw [(hLocEq i).1] at hD
            obtain ⟨e, hPar, hTgt, hSrcD⟩ := hSnap.2.1 i d hD
            exact ⟨e, by simpa only [(hLocEq i).2.1] using hPar, hTgt, by simpa only [(hLocEq (G.source e)).1] using hSrcD⟩
          · intro e; rw [(hLocEq (G.source e)).2.2.1, (hLocEq (G.target e)).2.1]; exact hSnap.2.2.1 e
          · intro i d hD
            have hBefore := actual_phase_interval run noStops seed.valid hWin k (Nat.le_succ _)
            rw [hStab.rootEpoch, (hLocEq i).2.2.2]
            have hPrevD : (node (r.stateAt (first + k)) i).core.search.work.distance = some d := by
              rw [← (hLocEq i).1]; exact hD
            obtain ⟨hIn, hLayer⟩ := (hSnap.1 i d).mp hPrevD
            have hBit : (node tK root).found = false := by
              rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hFin)).2.2.2.2.2.1
            have hGrowth := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
              seed.exactDepths seed.correctParents hEvK
            have hOldB : d ≤ (blockAt width epoch).base := by
              by_contra! hBey
              have hY := hGrowth.mpr ⟨i, d, hBey, hIn, hLayer⟩
              rw [hBit] at hY; cases hY
            have hKnownOld := (seed.exactDepths i d).mpr ⟨hOldB, hLayer⟩
            have hReach := Integrated.recorded_old_vertex_in_tree
              (fun j d0 h0 => ((seed.exactDepths j d0).mp h0).2) seed.correctParents hKnownOld
            obtain ⟨path0, legal0, nonstop0, matching0, report0⟩ :=
              actual_close_projects_to_report run noStops seed.valid hWin seed.init hEvK
            have hSt := Integrated.report_old_tree_started legal0 nonstop0 report0 hReach
            rw [matching0] at hSt
            change (phaseView epoch (node (r.stateAt (first + k)) i)).core.search.started = true at hSt
            by_contra hDiff
            have hOlder : (node (r.stateAt (first + k)) i).epoch < epoch := lt_of_le_of_ne (hBefore.epochBound i) hDiff
            simp [phaseView, hOlder, reset] at hSt
          · intro m hm e
            by_cases hLeF : m ≤ first
            · exact hPreTr m hLeF e
            · exact hTrEp m (by omega) hm e
    have hInitTr : ∀ m ≤ 0, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
      intro m hm e; have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm; subst hm0
      rw [show transit (r.stateAt 0) e = [] from run.1 (.inr e)]; simp
    obtain ⟨finishIdx, _, hFin, hTrPre⟩ :=
      hChain (Fintype.card Node) 0 0 (initialDepths root) (fun _ => none)
        (Finset.card_filter_le _ _) (initial_phase_seed run) hInitTr
    exact ⟨finishIdx, hFin, hTrPre⟩
  obtain ⟨finishIdx, hFin, hTrPre⟩ := hPre
  obtain ⟨⟨tFin, hEvFin⟩, _, hCut, _, _⟩ := hFin
  intro e m
  by_cases hLe : m ≤ finishIdx + 1
  · exact hTrPre m hLe e
  · -- Post-finish: `transit (r.stateAt (finishIdx + 1)) e = []`, and at most 1 send on `e` in `[finishIdx + 1, m)`!
    have hEmp1 : transit (r.stateAt (finishIdx + 1)) e = [] := by
      have hPostF : r.stateAt (finishIdx + 1) = tFin := by simp [Path.stateAt, hEvFin]
      rw [hPostF, fifo_other_action' (e := e) (run.2 _ _ _ hEvFin) (fun _ => ⟨by simp, by simp⟩), hCut.empty e]
    -- Count sends on `e` in `[finishIdx + 1, k)` vs `(transit (r.stateAt k) e).length`:
    have hPostLe : ∀ k, finishIdx + 1 ≤ k → (transit (r.stateAt k) e).length ≤ 1 := by
      intro k hk
      -- By `terminal_send_at_most_once`, at most 1 send on `e` occurs at `j > finishIdx`!
      -- Track: either no send on `e` in `[finishIdx + 1, k)` (so `transit = []`), or `length ≤ 1`!
      have hInv : ∀ t, finishIdx + 1 ≤ t →
          ((∀ j, finishIdx < j → j < t → ∀ p u, r.events.get? j ≠ some (.send e p, u)) ∧
            transit (r.stateAt t) e = []) ∨
          ((∃ j, finishIdx < j ∧ j < t ∧ ∃ p u, r.events.get? j = some (.send e p, u)) ∧
            (transit (r.stateAt t) e).length ≤ 1) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact Or.inl ⟨fun j h1 h2 => by omega, hEmp1⟩
        | succ t' ht' ih =>
          cases hEv : r.events.get? t' with
          | none =>
            have hSt : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEv]
            rw [hSt]
            rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, u, hJ⟩, hL⟩
            · exact Or.inl ⟨fun j h1 h2 p u hJ => by
                by_cases hEq : j = t'
                · subst hEq; rw [hEv] at hJ; cases hJ
                · exact hNo j h1 (by omega) p u hJ, hE⟩
            · exact Or.inr ⟨⟨j, h1, by omega, p, u, hJ⟩, hL⟩
          | some ev =>
            rcases ev with ⟨a, u⟩
            have hPost : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
            have hStep := run.2 t' a u hEv
            rw [hPost]
            cases a with
            | invoke _ x => exact x.elim
            | internal _ _ | respond _ _ | stop _ =>
              rw [fifo_other_action' (e := e) hStep (fun _ => ⟨by simp, by simp⟩)]
              rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
              · exact Or.inl ⟨fun j h1 h2 p v hJ => by
                  by_cases hEq : j = t'
                  · subst hEq; rw [hEv] at hJ; cases hJ
                  · exact hNo j h1 (by omega) p v hJ, hE⟩
              · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, hL⟩
            | receive e' p' =>
              by_cases hEE : e' = e
              · subst hEE
                have hPop := fifo_received_head' hStep
                rcases ih with ⟨_, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
                · rw [hE] at hPop; cases hPop
                · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, by
                    have hLen := congrArg List.length hPop; simp at hLen; omega⟩
              · rw [fifo_other_action' hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]
                rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
                · exact Or.inl ⟨fun j h1 h2 p v hJ => by
                    by_cases hEq : j = t'
                    · subst hEq; rw [hEv] at hJ; cases hJ
                    · exact hNo j h1 (by omega) p v hJ, hE⟩
                · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, hL⟩
            | send e' p' =>
              by_cases hEE : e' = e
              · subst hEE
                have hApp := fifo_appended' hStep
                rcases ih with ⟨_, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, _⟩
                · exact Or.inr ⟨⟨t', by omega, Nat.lt_succ_self t', p', u, hEv⟩, by rw [hApp, hE]; simp⟩
                · exfalso
                  have hTermJ := terminal_from_root_finish run noStops hEvFin hCut j (by omega : finishIdx < j)
                  have hKindJ := terminal_step_kind hTermJ (run.2 _ _ _ hJ) (fun x hS => noStops _ x _ (hS ▸ hJ))
                  have hTermT := terminal_from_root_finish run noStops hEvFin hCut t' (by omega : finishIdx < t')
                  have hKindT := terminal_step_kind hTermT hStep (fun x hS => noStops _ x _ (hS ▸ hEv))
                  cases hKindJ with
                  | send _ tagJ _ =>
                    cases hKindT with
                    | send _ tagT _ =>
                      exact terminal_send_at_most_once run noStops hEvFin hCut h1 (by omega) hJ hEv
              · rw [fifo_other_action' hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]
                rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
                · exact Or.inl ⟨fun j h1 h2 p v hJ => by
                    by_cases hEq : j = t'
                    · subst hEq; rw [hEv] at hJ; cases hJ
                      exact hEE rfl
                    · exact hNo j h1 (by omega) p v hJ, hE⟩
                · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, hL⟩
      rcases hInv k hk with ⟨_, hE⟩ | ⟨_, hL⟩
      · rw [hE]; simp
      · exact hL
    have h1 := hPostLe m (by omega); omega
```

#### fair_hybrid_bfs_parallel_elapsed_bound_of_fifo_cap

Composes the four-phase per-epoch critical-path bound across ⌈H/w⌉ + 1 epochs with parallel terminal dissemination, deriving wireD = (4w + 2) · d_wire directly from concrete local task and FIFO head-delivery caps with zero dependence on |E|.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSEpochParallelTime.lean#L4598)

```lean
/-- Concrete FIFO-cap corollary: given concrete local task caps `≤ ell` and concrete
FIFO head-delivery task caps `≤ d_wire` (NO abstract `WireDeliveryCap` or `WireFlushCap`
premise!), every reachable node `i ∈ frontier G root d` outputs `d` within:
`R * epochParallelBound H width N ell ((4 * width + 2) * d_wire) + H * (ell + (4 * width + 2) * d_wire) + ell`,
completely independent of `|E|`! -/
theorem fair_hybrid_bfs_parallel_elapsed_bound_of_fifo_cap {H : Nat} {ell d_wire : ℝ≥0}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (caps : LocalTaskCaps G root width bound ell)
    (fifoCap : ∀ e : Edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (posWidth : 0 < width)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) :
    let wireD : ℝ≥0 := ((4 * width + 2 : Nat) : ℝ≥0) * d_wire
    ∀ i d, i ∈ frontier G root d →
      ∃ j, ∃ t, r.events.get? j = some (.respond i d, t) ∧
        time (j + 1) ≤ time 0 +
          (((H + width - 1) / width + 1 : Nat) : ℝ≥0) *
            epochParallelBound H width (Fintype.card Node) ell wireD +
          (H : ℝ≥0) * (ell + wireD) + ell := by
  have hGlobTr := global_transit_length_le fair noStops posWidth
  have hWire := wire_delivery_cap_of_fifo_cap fair.1 clock hGlobTr fifoCap
  have hFlush := wire_flush_cap_of_fifo_cap fair.1 clock hGlobTr fifoCap
  exact fair_hybrid_bfs_parallel_elapsed_bound fair noStops clock caps hWire hFlush posWidth reachableWithin
```

<a id="async-ghs-mst-and-bounds"></a>

## §15.5 · Gallager–Humblet–Spira minimum spanning tree · How does asynchronous GHS build the MST and announce a leader?

A global seven-component wave-boundary invariant keeps every branch edge inside the unique MST. Under the fair-run hypotheses, the completed join graph reaches that MST. The extension derives an observable announcement by the larger-UID endpoint of the final core and agreement at all processes. It adds at most one send per directed port. The base packet theorem counts physical sends on non-halted prefixes. The elapsed-time theorem combines concrete I/O automaton task caps with a deadline for actual external wake inputs.

#### branch_graph_le_mst_global

Closes the seven-component wave-boundary invariant globally to prove that the physical GHS branch graph stays a subgraph of the unique minimum spanning tree at every step.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSWaveBoundaryGlobal.lean#L710)

```lean
/-- **Global Asynchronous GHS MST Safety (`BranchGraph ≤ T`)**: at every step `n : Nat`
of every initialized asynchronous GHS execution on a finite graph with distinct edge
weights and at most one port per ordered pair of nodes, the branch graph is a subgraph
of the unique minimum spanning tree `T`. -/
theorem branch_graph_le_mst_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ n, BranchGraph W (r.stateAt n) ≤ T := by
  intro n
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  exact branch_graph_le_minimum_tree_of_certified_staging run minimum distinct
    (fun b _ e tag act st ev absent queued fresh =>
      ((hCert b).ext.boundary.staging e tag ⟨act, st, ev, absent, queued, fresh⟩).1)
```

#### fair_execution_reaches_mst_and_core_leader_global

A live, woken, weakly fair GHS execution on a finite connected graph with distinct edge weights reaches the minimum spanning tree. At positive rank, the unique logical core identifies its larger-UID endpoint.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSNoQuietFrontierGlobal.lean#L4750)

```lean
/-- Fair GHS executions reach the MST. At positive completed rank the unique
logical core identifies its larger-UID endpoint. This conclusion is about the
completed join graph and does not assert an output event. -/
theorem fair_execution_reaches_mst_and_core_leader_global
    [Fintype Node] [Finite Port] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (uid : Node → Nat) (uidInj : Function.Injective uid) :
    ∃ k, CompletedJoinGraph W r k = T ∧
      ∀ x0, 0 < completedLevels W r k x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r k x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r k x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  rcases fair_alignment_or_connected_global fair networkConnected minimum distinct onePort live woken with
    hAligned | ⟨k, hSpan⟩
  · exact fair_execution_reaches_mst_and_core_leader fair networkConnected distinct onePort live
      (fun k => (wave_boundary_certificate_global fair.1 minimum distinct onePort k).ext.boundary)
      woken hAligned
      (haltImpliesConnected_global fair.1 networkConnected minimum distinct onePort)
      (oneChangeRootPerLevel_global fair.1 minimum distinct onePort)
      (noQuietFrontier_global fair minimum distinct onePort live woken)
      minimum uid uidInj
  · have hIncl : BranchGraph W (r.stateAt k) ≤ T :=
      branch_graph_le_mst_global fair.1 minimum distinct onePort k
    have hEqT : CompletedJoinGraph W r k = T :=
      completed_join_graph_eq_mst_of_spanning fair.1 minimum hIncl hSpan
    refine ⟨k, hEqT, fun x0 hPos => ?_⟩
    exact (spanning_mst_elects_unique_core_leader fair.1 uidInj minimum hIncl hSpan hPos).2
```

#### elects_final_core

Derives a real halt from weakly fair GHS execution. The halted endpoint's FIFO Report header identifies the larger UID on the final core edge. All processes learn that UID, and its owner announces exactly once.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSObservableElection.lean#L669)

```lean
/-- Under the original GHS graph, process and fairness assumptions, the
observable extension elects the larger endpoint of the final logical core.
The same run has actually completed the MST. -/
theorem elects_final_core [Fintype Node] [Nontrivial Node] [Finite Port]
    [Countable Node] [Countable Port] (q : Run W uid r)
    (fair : r.IsFairExecution (tasks W.toLinks))
    (connected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (injective : Function.Injective uid) :
    ∃ k core birth, CompletedJoinGraph W r k = T ∧
      (∀ x, LogicalParticipationCore W r k x core birth) ∧
      Elects q (coreLeader W uid core) := by
  obtain ⟨k, mst, finalCore⟩ :=
    fair_execution_reaches_mst_and_core_leader_global fair connected distinct onePort
      live woken minimum uid injective
  have spans : (CompletedJoinGraph W r k).Preconnected :=
    mst.symm ▸ minimum.1.2.connected.preconnected
  obtain ⟨leader, core, birth, _, _, _, allCore, _⟩ :=
    finalCore (Classical.choice (inferInstance : Nonempty Node))
      (completedLevels_pos_of_preconnected spans _)
  have valid n i v :=
    nomination_matches_spanning_core (uid := uid) fair.1 connected minimum distinct onePort spans (allCore i)
      (n := n) (v := v)
  obtain ⟨k, node, halted⟩ :=
    fair_execution_eventually_halts_global fair connected distinct onePort live woken minimum uid injective
  obtain ⟨n, active, halts⟩ := first_halt_transition fair.1 ⟨k, halted⟩
  obtain ⟨trace⟩ := physical_halt_has_report_parent_epochs fair.1
    (incident_nonempty connected node) active halts
  have peer := report_peer_after_receive (W := W) (uid := uid) trace.received trace.beforeHalt
  rw [W.target_reverse, W.reverse_reverse, trace.owner, W.source_reverse] at peer
  have hit : localNomination W uid r n node =
      some (max (uid node) (uid (W.target trace.parent))) := by
    simp [localNomination, nomination, active, halts, trace.parentAtHalt, peer]
  let value := max (uid node) (uid (W.target trace.parent))
  change localNomination W uid r n node = some value at hit
  rw [valid n node value hit] at hit
  exact ⟨_, core, birth, mst, allCore, q.elects_of_nomination injective connected valid hit⟩
```

#### elects_singleton

A woken singleton reaches the local halt, learns its own UID and announces exactly once.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSObservableElection.lean#L711)

```lean
/-- The initialized singleton wakes and announces its own UID. No core edge
or election traffic is needed. -/
theorem elects_singleton [Subsingleton Node] (q : Run W uid r)
    (run : r.IsExecution (network W.toLinks))
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    (i : Node) : Elects q i := by
  have valid n x v (hit : localNomination W uid r n x = some v) : v = uid i := by
    have same : x = i := Subsingleton.elim ..
    subst x
    rw [singleton_nomination] at hit
    split at hit
    · exact (Option.some.inj hit).symm
    · contradiction
  obtain ⟨k, awake⟩ := woken i
  have halted := (singleton_asleep_or_halted run i k).resolve_left awake
  obtain ⟨n, active, halts⟩ := first_halt_transition run ⟨k, halted⟩
  have hit : localNomination W uid r n i = some (uid i) := by
    simp [singleton_nomination, active, halts]
  let _ : Nonempty Node := ⟨i⟩
  have connected : W.graph.Connected := ⟨fun x y => by
    rw [Subsingleton.elim y x]⟩
  exact q.elects_of_nomination (fun {_ _} _ => Subsingleton.elim ..) connected valid hit
```

#### extra_sends_le

The announcement extension sends at most one additional UID packet per directed port. Existing Report packets each carry a sender UID header.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSObservableElection.lean#L734)

```lean
/-- The physical election traffic through any prefix has at most one send
per directed port, in addition to the original GHS traffic. -/
theorem Run.extra_sends_le [Fintype Port] (q : Run W uid r) (n : Nat) :
    (Finset.univ.filter (fun k : Fin n => ∃ p, q.event k = .send p)).card ≤
      Fintype.card Port := by
  classical
  let sent := Finset.univ.filter (fun k : Fin n => ∃ p, q.event k = .send p)
  let port (k : sent) : Port := ((Finset.mem_filter.mp k.property).2).choose
  have maps (k : sent) : q.event (k : Fin n) = .send (port k) :=
    ((Finset.mem_filter.mp k.property).2).choose_spec
  have injective : Function.Injective port := by
    intro a b same
    apply Subtype.ext
    apply Fin.ext
    exact q.sends_at_most_once_per_port (maps a) (same ▸ maps b)
  have bound := Fintype.card_le_of_injective port injective
  rwa [Fintype.card_coe] at bound
```

#### physical_packets_le_five_n_log_n_of_no_halt_global

Bounds all seven physical GHS packet classes on every finite prefix of a live non-halted fair execution by 5N⌊log₂ N⌋ + N + 2(N - 1) + 2|Port|.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSFullMessageBoundGlobal.lean#L263)

```lean
/-- **Unconditional §15.5.6 `5N log N + 2|E|` physical packet bound** for every
finite prefix `n` of any live non-halted fair asynchronous GHS execution on a
finite graph with distinct edge weights and unique oriented ports.
Discharges `settled` via `initiate_send_indices_bounded_of_branch_forest` +
fair FIFO delivery + `fair_received_initiate_installs` + prefix monotonicity. -/
theorem physical_packets_le_five_n_log_n_of_no_halt_global
    [Fintype Port] [Fintype Node] [Nonempty Node] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (noHalt : ∀ j i, (r.stateAt j (.inl i)).phase ≠ .halted)
    (n : Nat) :
    Nat.card (PhysicalPacketSends r n) ≤
      5 * (Fintype.card Node * Nat.log 2 (Fintype.card Node)) +
      Fintype.card Node + 2 * (Fintype.card Node - 1) + 2 * Fintype.card Port := by
  classical
  have hCert := wave_boundary_certificate_global fair.1 minimum distinct onePort
  have hForest : ∀ m, (BranchGraph W (r.stateAt m)).IsAcyclic :=
    fun m => minimum.1.2.2.anti (branch_graph_le_mst_global fair.1 minimum distinct onePort m)
  obtain ⟨bound, hBound⟩ := initiate_send_indices_bounded_of_branch_forest W fair live onePort hForest
  have hEachSettled : ∀ a, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode), t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧
        r.events.get? d = some (.receive p (.initiate l f mode), u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (), v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p, .initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d, W.reverse p, .initiate l f mode) :: labels := by
    intro a p l f mode t hSend
    obtain ⟨d, haLtD, u, hRecv, hOrd⟩ :=
      PointToPoint.network_send_eventually_received (endpoints W.toLinks) (processTasks W.toLinks) r p fair hSend
    have hAdjA := (hCert a).ext.boundary.completedInitiate p l f mode t hSend
    have hAwA : (r.stateAt a (.inl (W.target p))).phase ≠ .asleep :=
      awake_of_completed_join_adj fair.1 hAdjA
    have hAwAfter : ∀ h, d < h → (r.stateAt h (.inl (W.target p))).phase ≠ .asleep :=
      fun h hd => awake_persists_of_execution fair.1 (by omega) hAwA
    obtain ⟨k, hdLtK, v, tail, hEvK, hHdK, hTurn, _, _, _⟩ :=
      fair_received_initiate_installs fair hRecv
        (fun h _ => live h (W.target p)) hAwAfter (fun h _ => noHalt h (W.target p))
    have hLenD := congrArg List.length (inbox_occurrences_erase W.toLinks fair.1 (W.target p) d)
    simp only [List.length_map] at hLenD
    have hAtPos : (inboxOccurrences W.toLinks r (W.target p) (d + 1))[(r.stateAt d (.inl (W.target p))).inbox.length]? =
        some (d, W.reverse p, .initiate l f mode) := by
      simp only [inboxOccurrences, hRecv, ite_true, ← hLenD]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    obtain ⟨labels, hOccK⟩ := handler_turn_inbox_occurrences_head hTurn hAtPos
    exact ⟨d, k, u, v, tail, labels, haLtD, hdLtK, hRecv, wire_match_of_link_ordinals fair.1 hOrd, hEvK, hHdK, hOccK⟩
  have hBoundEach : ∀ a : Nat, ∃ K : Nat, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode), t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧ k < K ∧
        r.events.get? d = some (.receive p (.initiate l f mode), u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (), v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p, .initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d, W.reverse p, .initiate l f mode) :: labels := by
    intro a
    by_cases hEx : ∃ p l f mode t, r.events.get? a = some (.send p (.initiate l f mode), t)
    · obtain ⟨p0, l0, f0, m0, t0, hS0⟩ := hEx
      obtain ⟨d0, k0, u0, v0, tail0, labels0, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hEachSettled a p0 l0 f0 m0 t0 hS0
      refine ⟨k0 + 1, fun p l f mode t hSend => ?_⟩
      have hEq : p0 = p ∧ l0 = l ∧ f0 = f ∧ m0 = mode := by
        rw [hSend] at hS0
        have hAct := (Prod.mk.inj (Option.some.inj hS0)).1
        have hP := (PointToPoint.Action.send.inj hAct).1.symm
        have hPkt := Packet.initiate.inj (PointToPoint.Action.send.inj hAct).2
        exact ⟨hP, hPkt.1.symm, hPkt.2.1.symm, hPkt.2.2.symm⟩
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨d0, k0, u0, v0, tail0, labels0, h1, h2, Nat.lt_succ_self k0, h3, h4, h5, h6, h7⟩
    · exact ⟨0, fun p l f mode t hSend => (hEx ⟨p, l, f, mode, t, hSend⟩).elim⟩
  let kOf (a : Nat) : Nat := (hBoundEach a).choose
  let N : Nat := max n (max bound ((Finset.range bound).sup kOf))
  have hSettledN : ∀ a < N, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode), t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧ k < N ∧
        r.events.get? d = some (.receive p (.initiate l f mode), u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (), v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p, .initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d, W.reverse p, .initiate l f mode) :: labels := by
    intro a _ p l f mode t hSend
    have haLtB : a < bound := hBound a ⟨p, l, f, mode, t, hSend⟩
    obtain ⟨d, k, u, v, tail, labels, h1, h2, hkLt, h3, h4, h5, h6, h7⟩ :=
      (hBoundEach a).choose_spec p l f mode t hSend
    have hkLeSup : kOf a ≤ (Finset.range bound).sup kOf :=
      Finset.le_sup (f := kOf) (Finset.mem_range.mpr haLtB)
    exact ⟨d, k, u, v, tail, labels, h1, h2, by dsimp only [N, kOf] at hkLeSup ⊢; omega, h3, h4, h5, h6, h7⟩
  exact (physical_packet_sends_mono (le_max_left n _)).trans
    (physical_packets_le_five_n_log_n_of_settled_global fair.1 minimum distinct onePort hSettledN)
```

#### ghs_operational_level_step_global

Discharges level advancement operationally from concrete local send, handler, and FIFO delivery task caps without abstract level-step assumptions.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSTimedLevelStepGlobal.lean#L233)

```lean
/-- **Operational Level-Step Theorem (discharging `levelStep` unconditionally)**:
From any awake cut `m` where every node has `l ≤ completedLevels W r m x`, either
`CompletedJoinGraph W r m` is already `Preconnected`, or within `OperationalLevelStepCap N P ell ellH d`
of `time m`, the execution reaches a cut `m' ≥ m` that is either `Preconnected` or satisfies
`∀ x, l + 1 ≤ completedLevels W r m' x`. Zero `levelStep`, zero `noHalt`, zero `settled`. -/
theorem ghs_operational_level_step_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {l m : Nat}
    (awake : ∀ z, (r.stateAt m (.inl z)).phase ≠ .asleep)
    (hComp : ∀ x, l ≤ completedLevels W r m x) :
    (CompletedJoinGraph W r m).Preconnected ∨
      ∃ m' ≥ m,
        time m' ≤ time m + OperationalLevelStepCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
        ((CompletedJoinGraph W r m').Preconnected ∨ ∀ x, l + 1 ≤ completedLevels W r m' x) := by
  classical
  let N := Fintype.card Node
  let P := Fintype.card Port
  let Δ := StaticHopCap N P ell ellH d
  have hHop0 : (0 : ℝ≥0) ≤ Δ := zero_le
  by_cases hPre0 : (CompletedJoinGraph W r m).Preconnected
  · exact Or.inl hPre0
  right
  cases l with
  | zero =>
    obtain ⟨m', hmm', hTime', hRes'⟩ := ghs_timed_level_zero_step_global run clock networkConnected
      minimum distinct onePort sendCaps handleCaps wireCaps live awake
    refine ⟨m', hmm', ?_, hRes'⟩
    exact hTime'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega)))
  | succ l0 =>
    let l := l0 + 1
    have hlPos : 0 < l := Nat.succ_pos l0
    have hCert : ∀ n, WaveBoundaryCertificate W r n :=
      fun n => wave_boundary_certificate_global run minimum distinct onePort n
    -- Step A: Global level alignment (`2 * N • Δ`).
    obtain ⟨m1, hmm1, hTime1, hRes1⟩ := ghs_timed_level_alignment_global run clock networkConnected
      minimum distinct onePort sendCaps handleCaps wireCaps live awake hComp
    rcases hRes1 with hPre1 | hAllLe1
    · refine ⟨m1, hmm1, hTime1.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPre1⟩
    have hCompM1 : ∀ y, l ≤ completedLevels W r m1 y :=
      fun y => (hComp y).trans (completedLevels_mono (r := r) W hmm1 y)
    have hAwakeM1 : ∀ z, (r.stateAt m1 (.inl z)).phase ≠ .asleep :=
      fun z => awake_persists_global run hmm1 (awake z)
    -- Step B: Parallel component connect across all nodes at `completedLevels m1 = l` (`(4*P + 5*N + 10) • Δ`).
    have hEach : ∀ i : Node,
        ∃ m4 ≥ m1, time m4 ≤ time m1 + (4 * P + 5 * N + 10) • Δ ∧
          (completedLevels W r m1 i = l →
            (CompletedJoinGraph W r m4).Preconnected ∨
            l + 1 ≤ completedLevels W r m4 i ∨
            ∃ z q_f, (CompletedJoinGraph W r m1).Reachable i z ∧
              W.source q_f = z ∧
              ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f) ∧
              Packet.connect l ∈ pendingOn W.toLinks (r.stateAt m4) q_f) := by
      intro i
      by_cases hCi : completedLevels W r m1 i = l
      · obtain ⟨m4, hm14, hT4, hR4⟩ := ghs_timed_component_connect_global run clock networkConnected
          minimum distinct onePort ell ellH d sendCaps handleCaps wireCaps live hlPos i hAllLe1 hCi
        exact ⟨m4, hm14, hT4, fun _ => hR4⟩
      · exact ⟨m1, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), fun h => (hCi h).elim⟩
    choose m4Of hm1m4 hTime4 hRes4 using hEach
    let m2 := Finset.univ.sup m4Of
    have hm4Le2 : ∀ i : Node, m4Of i ≤ m2 := fun i => Finset.le_sup (Finset.mem_univ i)
    have hm1m2 : m1 ≤ m2 := by
      obtain ⟨x0⟩ := ‹Nonempty Node›
      exact (hm1m4 x0).trans (hm4Le2 x0)
    have hTime2 : time m2 ≤ time m1 + (4 * P + 5 * N + 10) • Δ := by
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty m4Of
      change time (Finset.univ.sup m4Of) ≤ _
      rw [hi0]; exact hTime4 i0
    by_cases hPre2 : (CompletedJoinGraph W r m2).Preconnected
    · refine ⟨m2, hmm1.trans hm1m2, ?_, Or.inl hPre2⟩
      calc time m2 ≤ time m1 + (4 * P + 5 * N + 10) • Δ := hTime2
        _ ≤ (time m + (2 * N) • Δ) + (4 * P + 5 * N + 10) • Δ := add_le_add hTime1 le_rfl
        _ ≤ time m + OperationalLevelStepCap N P ell ellH d := by
          rw [add_assoc, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
    -- Helper: at any cut `t ≥ m2`, if `completedLevels W r t i = l` and `¬ Preconnected t`,
    -- then `i` STILL has its crossing `Packet.connect l` pending at `t`, with `MinimumFragmentExit` at `t`!
    have hPendingAt : ∀ t ≥ m2, ∀ i : Node,
        completedLevels W r t i = l →
        ∃ z q_f, (CompletedJoinGraph W r m1).Reachable i z ∧
          W.source q_f = z ∧
          ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f) ∧
          Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t) q_f ∧
          HasBranch (r.stateAt t) z q_f ∧
          MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r t) z (W.target q_f) := by
      intro t hm2t i hCompTI
      have hComp1I : completedLevels W r m1 i = l := by
        have h1 := hCompM1 i
        have h2 := completedLevels_mono (r := r) W (hm1m2.trans hm2t) i; omega
      have hR := hRes4 i hComp1I
      have hNotPre4 : ¬ (CompletedJoinGraph W r (m4Of i)).Preconnected := fun hP =>
        hPre2 (hP.mono (completed_join_graph_mono W (hm4Le2 i)))
      have hNotUp4 : ¬ l + 1 ≤ completedLevels W r (m4Of i) i := fun hU => by
        have hM := completedLevels_mono (r := r) W ((hm4Le2 i).trans hm2t) i; omega
      rcases hR with hP | hU | ⟨z, q_f, hReach1, hSrcQf, hNotReach1, hPend4⟩
      · exact (hNotPre4 hP).elim
      · exact (hNotUp4 hU).elim
      have hNotAdj1 : ¬ (CompletedJoinGraph W r m1).Adj z (W.target q_f) :=
        fun hA => hNotReach1 (hReach1.trans hA.reachable)
      -- `q_f` is NOT in `CompletedJoinGraph W r t` (otherwise `completedLevels t i ≥ l + 1`).
      have hNotAdjT : ¬ (CompletedJoinGraph W r t).Adj z (W.target q_f) := by
        intro hAdjT
        have hReachT : (CompletedJoinGraph W r t).Reachable i z :=
          hReach1.mono (completed_join_graph_mono W (hm1m2.trans hm2t))
        have hEqIT := completedLevels_eq_of_reachable W hReachT
        -- Find the first step `k ∈ [m1, t)` where `(CompletedJoinGraph W r (k+1)).Adj z (W.target q_f)`:
        have hFirst : ∃ k, m1 ≤ k ∧ k < t ∧
            ¬ (CompletedJoinGraph W r k).Adj z (W.target q_f) ∧
            (CompletedJoinGraph W r (k + 1)).Adj z (W.target q_f) := by
          have hInd : ∀ d, m1 + d ≤ t →
              (CompletedJoinGraph W r (m1 + d)).Adj z (W.target q_f) →
              ∃ k, m1 ≤ k ∧ k < m1 + d ∧
                ¬ (CompletedJoinGraph W r k).Adj z (W.target q_f) ∧
                (CompletedJoinGraph W r (k + 1)).Adj z (W.target q_f) := by
            intro d
            induction d with
            | zero => intro _ hA; exact (hNotAdj1 hA).elim
            | succ d' ih =>
              intro hd hA
              by_cases hPrev : (CompletedJoinGraph W r (m1 + d')).Adj z (W.target q_f)
              · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) hPrev
                exact ⟨k, h1, h2.trans (Nat.lt_succ_self _), h3, h4⟩
              · exact ⟨m1 + d', Nat.le_add_right _ _, Nat.lt_succ_self _, hPrev, hA⟩
          obtain ⟨k, h1, h2, h3, h4⟩ := hInd (t - m1) (by omega) (by convert hAdjT using 2; omega)
          exact ⟨k, h1, by omega, h3, h4⟩
        obtain ⟨k, hm1k, hkt, hNotK, hYesK1⟩ := hFirst
        rcases completed_join_graph_step W (r := r) (n := k) with hSame | ⟨e', hDone', hFresh', hStep'⟩
        · rw [hSame] at hYesK1; exact hNotK hYesK1
        · have hEqK1 := completedLevels_at_fresh_join W hDone' hFresh'
          have hSym : (z = W.source e' ∧ W.target q_f = W.target e') ∨
              (z = W.target e' ∧ W.target q_f = W.source e') := by
            rw [hStep'] at hYesK1; rcases hYesK1 with hOld | hNew
            · exact (hNotK hOld).elim
            · exact Sym2.eq_iff.mp hNew.1
          have hGe1 := (hCompM1 (W.source e')).trans (completedLevels_mono (r := r) W hm1k _)
          have hGe2 := (hCompM1 (W.target e')).trans (completedLevels_mono (r := r) W hm1k _)
          have hJGe : l + 1 ≤ joinedLevel (completedLevels W r k (W.source e'))
              (completedLevels W r k (W.target e')) := by unfold joinedLevel; split_ifs <;> omega
          have hZGe : l + 1 ≤ completedLevels W r (k + 1) z := by
            rw [hEqK1]; unfold joinedLevels
            rcases hSym with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rw [ite_eq_left (Or.inl (SimpleGraph.Reachable.refl _))]; exact hJGe
            · rw [ite_eq_left (Or.inr (SimpleGraph.Reachable.refl _))]; exact hJGe
          have hZT := hZGe.trans (completedLevels_mono (r := r) W hkt z)
          omega
      -- Since `q_f` is not completed by `t`, `(q_f, .connect l)` is STILL pending at `t`!
      obtain ⟨hBr4, q_s, hqsLt4, act_s, u_s, hEvQs, hAbsQs, hQueQs⟩ :=
        pending_connect_has_branch_and_staging run hPend4
      have hPostQs : r.stateAt (q_s + 1) = u_s := by simp only [Path.stateAt, hEvQs]
      have hPendT : Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t) q_f := by
        rcases outbox_packet_nondeferred_serviced_or_pending run (hPostQs ▸ hQueQs)
            (hqsLt4.trans_le ((hm4Le2 i).trans hm2t)) with
          ⟨_, _, j_c, _, _, u_c, tl_c, _, _, _, _, hjcLtT, _, _, _, hEvJc, _, hHdJc, hNDJc⟩ | hPend
        · exfalso
          have hJoinC : JoinCompletedAt W.toLinks r q_f j_c := by
            refine ⟨l, u_c, tl_c, hEvJc, hHdJc, ?_⟩
            have hWkEq : wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c} =
                {wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f))) with inbox := tl_c} := by
              unfold wake; by_cases hAs : (r.stateAt j_c (.inl (W.target q_f))).phase = .asleep
              · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident (W.target q_f)) <;> simp [emit, select]
              · simp [hAs]
            by_cases hLt : l < (wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c}).level
            · exact Or.inl hLt
            · refine Or.inr (fun hBas => hNDJc ?_)
              simp only [DeferredAt, CompletedConnect, not_or]
              have hL0 : ¬ l < (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).level := by
                have h := congrArg State.level hWkEq; rw [h] at hLt; exact hLt
              have hB0 : (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).status (W.reverse q_f) = .basic := by
                rw [hWkEq] at hBas; exact hBas
              exact ⟨hL0, not_not.mpr hB0⟩
          have hAdjC : (CompletedJoinGraph W r t).Adj (W.source q_f) (W.target q_f) :=
            completed_join_graph_mono W hjcLtT (Or.inl ⟨q_f, rfl, rfl, j_c, Nat.lt_succ_self j_c, hJoinC⟩)
          rw [hSrcQf] at hAdjC; exact hNotAdjT hAdjC
        · exact hPend
      have hBrT : HasBranch (r.stateAt t) z q_f :=
        hSrcQf ▸ branch_persists run.2 ((hm4Le2 i).trans hm2t) (hSrcQf.symm ▸ hBr4)
      have hFrQs : ¬ (CompletedJoinGraph W r q_s).Adj (W.source q_f) (W.target q_f) := fun hA =>
        hNotAdjT (hSrcQf ▸ completed_join_graph_mono W (hqsLt4.trans_le ((hm4Le2 i).trans hm2t)).le hA)
      have hMinQs : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r q_s) (W.source q_f) (W.target q_f) :=
        ((hCert q_s).ext.boundary.staging q_f l ⟨act_s, u_s, hEvQs, hAbsQs, hQueQs, hFrQs⟩).1
      have hMinT := (pending_minimum_and_level_survive_certified_interval W distinct
        (hqsLt4.trans_le ((hm4Le2 i).trans hm2t)).le hMinQs (hSrcQf.symm ▸ hNotAdjT)
        (fun k _ _ e hD hF => completed_join_certificate_global run minimum distinct onePort hD hF)).1
      exact ⟨z, q_f, hReach1, hSrcQf, hNotReach1, hPendT, hBrT, hSrcQf ▸ hMinT⟩
    -- Step C: Shrink the remaining level-`l` set `R(t) = {x | completedLevels W r t x = l}` by weight-minimal join!
    have hShrink : ∀ rem (t : Nat), m2 ≤ t →
        (Finset.univ.filter (fun x : Node => completedLevels W r t x = l)).card ≤ rem →
        ∃ m' ≥ t, time m' ≤ time t + (rem * (2 * N + 1)) • Δ ∧
          ((CompletedJoinGraph W r m').Preconnected ∨ ∀ x, l + 1 ≤ completedLevels W r m' x) := by
      intro rem
      induction rem with
      | zero =>
        intro t hm2t hCard0
        refine ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (fun x => ?_)⟩
        have hGe := (hCompM1 x).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) x)
        have hNe : completedLevels W r t x ≠ l := fun hEq => by
          have hPos : 0 < (Finset.univ.filter (fun y : Node => completedLevels W r t y = l)).card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hEq⟩⟩
          omega
        omega
      | succ rem' ih =>
        intro t hm2t hCard
        by_cases hPreT : (CompletedJoinGraph W r t).Preconnected
        · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inl hPreT⟩
        let R := Finset.univ.filter (fun x : Node => completedLevels W r t x = l)
        by_cases hREmpty : R = ∅
        · refine ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (fun x => ?_)⟩
          have hGe := (hCompM1 x).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) x)
          have hNe : completedLevels W r t x ≠ l := fun hEq => by
            have hIn : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hEq⟩
            rw [hREmpty] at hIn; exact Finset.notMem_empty x hIn
          omega
        have hRNonempty : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hREmpty
        -- Choose a pending `Connect l` port `qOf i` for each `i ∈ R`, and pick `iStar ∈ R` minimizing `W.weight (qOf i)`.
        have hChoice : ∀ i : Node,
            ∃ (q : Port), completedLevels W r t i = l →
              (CompletedJoinGraph W r m1).Reachable i (W.source q) ∧
              ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q) ∧
              Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t) q ∧
              HasBranch (r.stateAt t) (W.source q) q ∧
              MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r t) (W.source q) (W.target q) := by
          intro i
          by_cases hCi : completedLevels W r t i = l
          · obtain ⟨z, q_f, h1, h2, h3, h4, h5, h6⟩ := hPendingAt t hm2t i hCi
            exact ⟨q_f, fun _ => ⟨h2 ▸ h1, h3, h4, h2 ▸ h5, h2 ▸ h6⟩⟩
          · obtain ⟨i0, hi0⟩ := hRNonempty
            obtain ⟨_, q0, _⟩ := hPendingAt t hm2t i0 (Finset.mem_filter.mp hi0).2
            exact ⟨q0, fun h => (hCi h).elim⟩
        choose qOf hqOf using hChoice
        obtain ⟨iStar, hiStarR, hMinStar⟩ := Finset.exists_min_image R (fun i => W.weight (qOf i)) hRNonempty
        have hCompStar : completedLevels W r t iStar = l := (Finset.mem_filter.mp hiStarR).2
        obtain ⟨hReachStar, hNotReachStar, hPendStar, _, hMinExitStar⟩ := hqOf iStar hCompStar
        let qStar := qOf iStar
        let yStar := W.target qStar
        have hNotAdj1Star : ¬ (CompletedJoinGraph W r m1).Adj (W.source qStar) yStar :=
          fun hA => hNotReachStar (hReachStar.trans hA.reachable)
        have hPendDisj : ∀ k ≥ t, Packet.connect l ∈ pendingOn W.toLinks (r.stateAt k) qStar →
            (qStar, Packet.connect l) ∈ (r.stateAt k (.inl (W.source qStar))).outbox ∨
            Packet.connect l ∈ wirePackets (r.stateAt k) qStar ∨
            (W.reverse qStar, Packet.connect l) ∈ (r.stateAt k (.inl yStar)).inbox := by
          intro k _ hPk
          unfold pendingOn at hPk
          rcases List.mem_append.mp hPk with hWI | hO
          · rcases List.mem_append.mp hWI with hI | hW
            · exact Or.inr (Or.inr (mem_portPayloads.mp hI))
            · exact Or.inr (Or.inl hW)
          · exact Or.inl (mem_portPayloads.mp hO)
        -- Advance `iStar` out of `R` (or hit `Preconnected`) within `(2 * N + 1) • Δ` of `t`!
        have hOneStep : ∃ t' ≥ t, time t' ≤ time t + (2 * N + 1) • Δ ∧
            ((CompletedJoinGraph W r t').Preconnected ∨ l + 1 ≤ completedLevels W r t' iStar) := by
          by_cases hYUp : l + 1 ≤ completedLevels W r t yStar
          · -- Case 1: `yStar` is already at `completedLevels ≥ l + 1`: align `yStar` (`2*N • Δ`), then complete `qStar` (`1 • Δ`)!
            obtain ⟨t1, htt1, hTimeT1, hResT1⟩ := ghs_timed_node_level_alignment_global run clock networkConnected
              minimum distinct onePort sendCaps handleCaps wireCaps live yStar
              (fun z => awake_persists_global run (hm1m2.trans hm2t) (hAwakeM1 z)) hYUp
            rcases hResT1 with hPreT1 | hLevY1
            · exact ⟨t1, htt1, hTimeT1.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPreT1⟩
            by_cases hUpT1 : l + 1 ≤ completedLevels W r t1 iStar
            · exact ⟨t1, htt1, hTimeT1.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inr hUpT1⟩
            have hCompT1Star : completedLevels W r t1 iStar = l := by
              have h1 := completedLevels_mono (r := r) W htt1 iStar; omega
            have hPendT1 : Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t1) qStar := by
              obtain ⟨_, q_s, hqsLtT, act_s, u_s, hEvQs, _, hQueQs⟩ :=
                pending_connect_has_branch_and_staging run hPendStar
              have hPostQs : r.stateAt (q_s + 1) = u_s := by simp only [Path.stateAt, hEvQs]
              rcases outbox_packet_nondeferred_serviced_or_pending run (hPostQs ▸ hQueQs) (hqsLtT.trans_le htt1) with
                ⟨_, _, j_c, _, _, u_c, tl_c, _, _, _, _, hjcLt, _, _, _, hEvJc, _, hHdJc, hNDJc⟩ | hP
              · exfalso
                have hJoinC : JoinCompletedAt W.toLinks r qStar j_c := by
                  refine ⟨l, u_c, tl_c, hEvJc, hHdJc, ?_⟩
                  have hWkEq : wake (W.incident yStar) W.weight {r.stateAt j_c (.inl yStar) with inbox := tl_c} =
                      {wake (W.incident yStar) W.weight (r.stateAt j_c (.inl yStar)) with inbox := tl_c} := by
                    unfold wake; by_cases hAs : (r.stateAt j_c (.inl yStar)).phase = .asleep
                    · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident yStar) <;> simp [emit, select]
                    · simp [hAs]
                  by_cases hLt : l < (wake (W.incident yStar) W.weight {r.stateAt j_c (.inl yStar) with inbox := tl_c}).level
                  · exact Or.inl hLt
                  · refine Or.inr (fun hBas => hNDJc ?_)
                    simp only [DeferredAt, CompletedConnect, not_or]
                    have hL0 : ¬ l < (wake (W.incident yStar) W.weight (r.stateAt j_c (.inl yStar))).level := by
                      have h := congrArg State.level hWkEq; rw [h] at hLt; exact hLt
                    have hB0 : (wake (W.incident yStar) W.weight (r.stateAt j_c (.inl yStar))).status (W.reverse qStar) = .basic := by
                      rw [hWkEq] at hBas; exact hBas
                    exact ⟨hL0, not_not.mpr hB0⟩
                have hm1jc : m1 ≤ j_c := by
                  by_contra hLt
                  exact hNotAdj1Star (completed_join_graph_mono W (by omega : j_c + 1 ≤ m1)
                    (Or.inl ⟨qStar, rfl, rfl, j_c, Nat.lt_succ_self j_c, hJoinC⟩))
                have hUpSrc := join_completed_raises_level_from_cut hm1jc hCompM1 hNotAdj1Star hJoinC
                have hUpT1Src := hUpSrc.trans (completedLevels_mono (r := r) W (Nat.succ_le_of_lt hjcLt) _)
                have hEq := completedLevels_eq_of_reachable W (hReachStar.mono (completed_join_graph_mono W ((hm1m2.trans hm2t).trans htt1)))
                dsimp only [qStar] at hUpT1Src; omega
              · exact hP
            rcases ghs_timed_pending_ready_join_completes run clock minimum distinct onePort
                sendCaps handleCaps wireCaps live (hPendDisj t1 htt1 hPendT1)
                (Or.inr (by omega : l < (r.stateAt t1 (.inl yStar)).level))
                (fun k hk => awake_persists_global run (((hm1m2.trans hm2t).trans htt1).trans hk) (hAwakeM1 yStar)) with
              ⟨h, ht1h, hTimeH, hHalt⟩ | ⟨j, ht1j, hTimeJ, hJoinJ⟩
            · refine ⟨h, htt1.trans ht1h, ?_, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h yStar hHalt)⟩
              calc time h ≤ time t1 + Δ := hTimeH
                _ ≤ (time t + (2 * N) • Δ) + Δ := add_le_add hTimeT1 le_rfl
                _ = time t + (2 * N + 1) • Δ := by rw [add_assoc, ← succ_nsmul]
            · refine ⟨j + 1, htt1.trans (ht1j.trans (Nat.le_succ j)), ?_, Or.inr ?_⟩
              · calc time (j + 1) ≤ time t1 + Δ := hTimeJ
                  _ ≤ (time t + (2 * N) • Δ) + Δ := add_le_add hTimeT1 le_rfl
                  _ = time t + (2 * N + 1) • Δ := by rw [add_assoc, ← succ_nsmul]
              · have hUpSrc := join_completed_raises_level_from_cut (((hm1m2.trans hm2t).trans htt1).trans ht1j) hCompM1 hNotAdj1Star hJoinJ
                have hEq := completedLevels_eq_of_reachable W
                  (hReachStar.mono (completed_join_graph_mono W (((hm1m2.trans hm2t).trans htt1).trans (ht1j.trans (Nat.le_succ j)))))
                dsimp only [qStar] at hUpSrc; rw [Nat.succ_eq_add_one] at hEq; omega
          · -- Case 2: `completedLevels W r t yStar = l`, so `yStar ∈ R` and by `MinimumFragmentExit` + `distinct` + `onePort`,
            -- `qOf yStar = W.reverse qStar`, hence `yStar` ALREADY marked `W.reverse qStar = .branch` at `t` (`1 • Δ`)!
            have hCompYStar : completedLevels W r t yStar = l := by
              have h1 := (hCompM1 yStar).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) yStar); omega
            have hyStarR : yStar ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ yStar, hCompYStar⟩
            obtain ⟨hReachY, _, _, hBrY, hMinExitY⟩ := hqOf yStar hCompYStar
            have hLe1 : W.weight qStar ≤ W.weight (qOf yStar) := hMinStar yStar hyStarR
            have hReachYT : (CompletedJoinGraph W r t).Reachable (W.source (qOf yStar)) yStar :=
              (hReachY.mono (completed_join_graph_mono W (hm1m2.trans hm2t))).symm
            have hNotReachZ : ¬ (CompletedJoinGraph W r t).Reachable (W.source (qOf yStar)) (W.source qStar) := fun hR =>
              hMinExitStar.2.1 (hR.symm.trans hReachYT)
            have hAdjRev : W.graph.Adj yStar (W.source qStar) := hMinExitStar.1.symm
            have hLe2 : W.weight (qOf yStar) ≤ W.weight qStar := by
              have h := hMinExitY.2.2 yStar (W.source qStar) hReachYT hNotReachZ hAdjRev
              rw [← W.correct_weight (qOf yStar), Sym2.eq_swap, ← W.correct_weight qStar] at h
              exact h
            have hWEq : W.weight (qOf yStar) = W.weight qStar := le_antisymm hLe2 hLe1
            have hEdgeY : s(W.source (qOf yStar), W.target (qOf yStar)) ∈ W.graph.edgeSet :=
              (W.adjacent_iff _ _).mpr ⟨qOf yStar, rfl, rfl⟩
            have hEdgeS : s(W.source qStar, W.target qStar) ∈ W.graph.edgeSet :=
              (W.adjacent_iff _ _).mpr ⟨qStar, rfl, rfl⟩
            have hEqEdge : s(W.source (qOf yStar), W.target (qOf yStar)) = s(W.source qStar, W.target qStar) :=
              distinct hEdgeY hEdgeS (by rw [← W.correct_weight, ← W.correct_weight, hWEq])
            have hQEq : qOf yStar = W.reverse qStar := by
              rcases Sym2.eq_iff.mp hEqEdge with ⟨hSS, _⟩ | ⟨hST, hTS⟩
              · exfalso; exact hNotReachZ (hSS ▸ SimpleGraph.Reachable.refl _)
              · exact onePort (hST.trans (W.source_reverse qStar).symm) (hTS.trans (W.target_reverse qStar).symm)
            have hBrRev : (r.stateAt t (.inl yStar)).status (W.reverse qStar) ≠ .basic := by
              have hS : W.source (qOf yStar) = yStar := by rw [hQEq, W.source_reverse]
              have hBrY' : (r.stateAt t (.inl yStar)).status (W.reverse qStar) = .branch := by
                rw [← hQEq]; unfold HasBranch at hBrY; rw [hS] at hBrY; exact hBrY
              rw [hBrY']; decide
            rcases ghs_timed_pending_ready_join_completes run clock minimum distinct onePort
                sendCaps handleCaps wireCaps live (hPendDisj t le_rfl hPendStar)
                (Or.inl hBrRev) (fun k hk => awake_persists_global run ((hm1m2.trans hm2t).trans hk) (hAwakeM1 yStar)) with
              ⟨h, hth, hTimeH, hHalt⟩ | ⟨j, htj, hTimeJ, hJoinJ⟩
            · exact ⟨h, hth, hTimeH.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ 2 * N + 1 by omega))),
                Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h yStar hHalt)⟩
            · refine ⟨j + 1, htj.trans (Nat.le_succ j),
                hTimeJ.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ 2 * N + 1 by omega))),
                Or.inr ?_⟩
              have hUpSrc := join_completed_raises_level_from_cut ((hm1m2.trans hm2t).trans htj) hCompM1 hNotAdj1Star hJoinJ
              have hEq := completedLevels_eq_of_reachable W
                (hReachStar.mono (completed_join_graph_mono W ((hm1m2.trans hm2t).trans (htj.trans (Nat.le_succ j)))))
              dsimp only [qStar] at hUpSrc; rw [Nat.succ_eq_add_one] at hEq; omega
        obtain ⟨t', htt', hTimeT', hResT'⟩ := hOneStep
        rcases hResT' with hPreT' | hUpStar
        · refine ⟨t', htt', hTimeT'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 ?_)), Or.inl hPreT'⟩
          calc 2 * N + 1 = 1 * (2 * N + 1) := (one_mul _).symm
            _ ≤ (rem' + 1) * (2 * N + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        · have hSub : Finset.univ.filter (fun x : Node => completedLevels W r t' x = l) ⊂ R := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨iStar, hiStarR, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hx ⊢
              have h1 := (hCompM1 x).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) x)
              have h2 := completedLevels_mono (r := r) W htt' x; omega
          have hCard' : (Finset.univ.filter (fun x : Node => completedLevels W r t' x = l)).card ≤ rem' := by
            have hLt := Finset.card_lt_card hSub; dsimp only [R] at hLt; omega
          obtain ⟨m', ht'm', hTimeM', hResM'⟩ := ih t' (hm2t.trans htt') hCard'
          refine ⟨m', htt'.trans ht'm', ?_, hResM'⟩
          calc time m' ≤ time t' + (rem' * (2 * N + 1)) • Δ := hTimeM'
            _ ≤ (time t + (2 * N + 1) • Δ) + (rem' * (2 * N + 1)) • Δ := add_le_add hTimeT' le_rfl
            _ = time t + ((rem' + 1) * (2 * N + 1)) • Δ := by
              rw [add_assoc, ← add_nsmul]; congr 2; ring
    obtain ⟨m', hm2m', hTimeM', hResM'⟩ := hShrink N m2 le_rfl (Finset.card_filter_le _ _)
    refine ⟨m', hmm1.trans (hm1m2.trans hm2m'), ?_, hResM'⟩
    calc time m' ≤ time m2 + (N * (2 * N + 1)) • Δ := hTimeM'
      _ ≤ (time m1 + (4 * P + 5 * N + 10) • Δ) + (N * (2 * N + 1)) • Δ := add_le_add hTime2 le_rfl
      _ ≤ ((time m + (2 * N) • Δ) + (4 * P + 5 * N + 10) • Δ) + (N * (2 * N + 1)) • Δ :=
        add_le_add (add_le_add hTime1 le_rfl) le_rfl
      _ ≤ time m + OperationalLevelStepCap N P ell ellH d := by
        rw [add_assoc, add_assoc, ← add_nsmul, ← add_nsmul]
        exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by
          have hMul : N * (2 * N + 1) = 2 * N * N + N := by ring
          omega))
```

#### ghs_mst_and_core_leader_elapsed_time_from_startup_global

Uses actual wake inputs by B and their latest event boundary to prove exact MST agreement and conditional logical core uniqueness by B + (⌊log₂ N⌋ + 1)(4P + 2N² + 8N + 10)Δ. The hop cap Δ depends on N, P and the three task caps.

[Lean source](../DistributedAlgorithms/IOA/AsyncGHSTimedLevelStepGlobal.lean#L796)

```lean
/-- GHS elapsed-time bound from actual external wake inputs.
For every live initialized execution of `network W.toLinks` on a finite connected graph with
distinct edge weights and unique oriented ports, where the schedule is `Admissible` under concrete
task caps `(ell, ellH, d)` and each node receives an actual `.invoke i ()` wake input by a common
nonnegative external startup budget `B` (relative to `time 0 = 0`), the execution reaches exact
MST equality `CompletedJoinGraph W r m = T` within
`B + (Nat.log 2 N + 1) • OperationalLevelStepCap N P ell ellH d`. At positive completed rank it also identifies the unique logical core and its
larger-UID endpoint. -/
theorem ghs_mst_and_core_leader_elapsed_time_from_startup_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (uid : Node → Nat) (uidInj : Function.Injective uid)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {B : ℝ≥0}
    (wakes : ∀ i : Node, ∃ j u, r.events.get? j = some (.invoke i (), u) ∧ time (j + 1) ≤ B) :
    ∃ m, CompletedJoinGraph W r m = T ∧
      time m ≤ B +
        (Nat.log 2 (Fintype.card Node) + 1) •
          OperationalLevelStepCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ∀ x0, 0 < completedLevels W r m x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r m x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r m x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  obtain ⟨m0, hTimeM0, hAwakeM0⟩ := startup_awake_cut_global run live wakes
  obtain ⟨m, _, hEqT, hTimeM, hLeader⟩ :=
    ghs_mst_and_core_leader_elapsed_time_from_awake_cut_global run clock networkConnected minimum
      distinct onePort uid uidInj sendCaps handleCaps wireCaps live hAwakeM0
  refine ⟨m, hEqT, ?_, hLeader⟩
  exact hTimeM.trans (add_le_add hTimeM0 le_rfl)
```

## Supporting definitions and lemmas

#### budget_step

The global potential decreases by at least the send charge on each actual network transition.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordStability.lean#L182)

```lean
private theorem budget_step (costs : Finset ℝ≥0) {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t)
    (covered : ∀ i m, (node t i).distance = some m → m ∈ costs) :
    work G costs t + (∑ e : Edge, sentOn e a) ≤ work G costs s := by
  unfold work
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun e _ => port_credit_step costs move covered e)
```

#### distance_has_walk

The vertex-simple witness for a stored estimate is also a directed walk with exactly that cost.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordSimple.lean#L214)

```lean
theorem distance_has_walk (run : r.IsExecution (network G root w)) (k : Nat) (i : Node)
    {m : ℝ≥0} (estimate : (node (r.stateAt k) i).distance = some m) :
    WalkCost G w root i m := by
  obtain ⟨_,_,path,_⟩ := (states_have_simple_costs run k i).1 m estimate
  exact path.toWalk
```

#### distance_persists

Once a node has a known estimate, all later values at that node are finite and no larger.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordHistory.lean#L34)

```lean
/-- A finite estimate is available forever afterward and can only improve. -/
theorem distance_persists (run : r.IsExecution (network G root w))
    {i : Node} {a b : Nat} (later : a ≤ b) {old : ℝ≥0} (known : (node (r.stateAt a) i).distance = some old) :
    ∃ new ≤ old, (node (r.stateAt b) i).distance = some new := by
  induction later with
  | refl => exact ⟨old,le_rfl,known⟩
  | @step cut _ earlier =>
    obtain ⟨v,le,held⟩ := earlier
    cases hit : r.events.get? cut with
    | none => exact ⟨v,le,by simpa [Path.stateAt,hit] using held⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G a = i
      · subst i
        obtain ⟨new,smaller,holds⟩ := local_distance_nonincreasing G w (owner_step move) held
        exact ⟨new,smaller.trans le,holds⟩
      · rw [other_node move here]
        exact ⟨v,le,held⟩
```

#### root_distance_zero

Every initialized execution starts the root at zero. Updates only decrease finite distances, and every weight is nonnegative.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordHistory.lean#L55)

```lean
theorem root_distance_zero (run : r.IsExecution (network G root w)) (k : Nat) :
    (node (r.stateAt k) root).distance = some 0 := by
  have start : node (r.stateAt 0) root = initial G root root := run.1 (.inl root)
  have initialZero : (node (r.stateAt 0) root).distance = some 0 := by rw [start]; simp only [initial,ite_true]
  obtain ⟨distance,atMost,stored⟩ := distance_persists run (Nat.zero_le k) initialZero
  rw [le_antisymm atMost zero_le] at stored
  exact stored
```

#### shortest_distances_by

For any finite graph, a vertex-simple witness has at most one edge fewer than the node count.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordTimedWalk.lean#L104)

```lean
/-- The universal vertex count bounds the number of edges in every simple
witness without any knowledge of the graph at the endpoints. -/
theorem shortest_distances_by (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    (mono : Monotone time) (origin : time 0 = 0)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay) :
    ∃ cut, time cut ≤ (↑(Fintype.card Node - 1) : ℝ≥0)*delay ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i := by
  apply shortest_distances_by_hop_budget fair live mono origin (Fintype.card Node - 1) _ service
  intro i m edges visits path _
  obtain ⟨len,distinct,_⟩ := path.length_and_cost
  have limited := distinct.length_le_card
  rw [List.length_map,len] at limited
  omega
```

#### stable_edge

Carry the target value to a boundary that lies both on the stable suffix and after its delivery or prior observation.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L127)

```lean
private theorem stable_edge (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {cut : Nat} (stable : ∀ j ≥ cut, ∀ i,
      (node (r.stateAt j) i).distance = (node (r.stateAt cut) i).distance)
    (e : Edge) {m : ℝ≥0} (source : (node (r.stateAt cut) (G.source e)).distance = some m) :
    ∃ d ≤ m+w.cost e, (node (r.stateAt cut) (G.target e)).distance = some d := by
  obtain ⟨j,d,below,found⟩ := edge_relaxation fair live e cut source
  obtain ⟨later,smaller,present⟩ := distance_persists fair.1 (le_max_right cut j) found
  exact ⟨later,smaller.trans below,(stable _ (le_max_left cut j) _).symm.trans present⟩
```

#### stable_le_walk

Begin at the root estimate zero and use a stable edge inequality for each edge of the walk.

[Lean source](../DistributedAlgorithms/IOA/AsyncBellmanFordOptimality.lean#L137)

```lean
private theorem stable_le_walk (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {cut : Nat} (stable : ∀ j ≥ cut, ∀ i,
      (node (r.stateAt j) i).distance = (node (r.stateAt cut) i).distance)
    {i : Node} {c : ℝ≥0} (walk : WalkCost G w root i c) :
    ∃ d ≤ c, (node (r.stateAt cut) i).distance = some d := by
  induction walk with
  | zero => exact ⟨0,le_rfl,root_distance_zero fair.1 cut⟩
  | @extend e m _ ih =>
    obtain ⟨source,smaller,present⟩ := ih
    obtain ⟨target,below,found⟩ := stable_edge fair live stable e present
    exact ⟨target,below.trans (add_le_add_left smaller _),found⟩
```

#### local_blocked_by_open_saturation

A hypothetical local sequence leading to a send could also run in the original open line with all delivery delayed.

[Lean source](../DistributedAlgorithms/IOA/BurnsSilentOutput.lean#L211)

```lean
/-- An endpoint whose host open line admits no more sends cannot send
after a finite sequence of its own autonomous actions. The test replays
the local sequence and the hypothetical send on that same host. -/
theorem local_blocked_by_open_saturation {s : Config Node State Message} {i : Node}
    {inside : Edge Node → Prop}
    (noMore : ∀ {t trace}, Execution (network P target uid) s trace t →
      (∀ a ∈ trace, boundaryQuiet inside a) → sends trace = 0) :
    ¬ CanSendLocally P (node s i) := by
  rintro ⟨next,d,msg,last,path,move⟩
  obtain ⟨a,exec,locality⟩ := realize_quiet_local (target := target) (uid := uid) path
  have atNode : node (setNode s i next) i = next := by simp [node,setNode]
  obtain ⟨t,step⟩ := send_step (target := target) (uid := uid) (atNode.symm ▸ move)
  have run : Execution (network P target uid) s (a ++ [.send (i,d) msg]) t :=
    append_local_fragment exec (.cons step (.nil t))
  have noSend := noMore run (by
    intro act member
    rcases List.mem_append.1 member with prior | final
    · rcases locality act prior with ⟨_,rfl⟩ | rfl <;> trivial
    · obtain rfl := List.mem_singleton.mp final
      trivial)
  rw [sends_append] at noSend
  change sends a + 1 = 0 at noSend
  omega
```

#### Advertised

Its frame is pending, in transit, or has already established the target inequality.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkComplete.lean#L16)

```lean
def Advertised (G : Wiring Node Edge) (b : Block) (s : Config Node Edge) : Prop :=
  ∀ e d, (node s (G.source e)).search.distance = some d → b.base ≤ d → d < b.limit →
    (⟨b.base,d⟩ : Frame) ∈ (node s (G.source e)).search.pending e ∨
      (⟨b.base,d⟩ : Frame) ∈ transit s e ∨ TargetBound G s e d
```

#### limit

Extend an old radius by the block width.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L15)

```lean
def Block.limit (b : Block) : Nat := b.base + b.width
```

#### ack_receive_credit

The received acknowledgment witnesses positive outstanding work.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCreditSteps.lean#L102)

```lean
/-- Receiving an acknowledgment removes the same credit from the
physical reverse FIFO and from the originating port's outstanding count. -/
theorem ack_receive_credit {s t : Config Node Edge} {d : Edge}
    (move : (network G root b old parents).step s (.receive d .acknowledgment) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,post⟩ := actor_step move
  simp only [actor] at post
  have parentSame (i : Node) : (node t i).engagedVia = (node s i).engagedVia := by
    by_cases here : G.target d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have acksSame (i : Node) : (node t i).acks = (node s i).acks := by
    by_cases here : G.target d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have transitWork (e : Edge) : (transit t e).countP isWork = (transit s e).countP isWork := by
    by_cases here : d = e
    · subst e
      simp [remove_frame move,isWork]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold credit at *
  rw [parentSame,acksSame,transitWork]
  by_cases here : G.reverse d = e
  · subst e
    rw [G.source_reverse,post,G.reverse_reverse]
    have priorCredit := exactBefore (G.reverse d)
    rw [G.source_reverse,G.reverse_reverse,remove_frame move,List.countP_cons] at priorCredit
    simp only [isAck,ite_true] at priorCredit
    change Function.update (node s (G.target d)).outstanding (G.reverse d)
        ((node s (G.target d)).outstanding (G.reverse d)-1) (G.reverse d) = _
    rw [Function.update_self]
    omega
  · have other : d ≠ G.reverse e := fun same => here (by rw [same,G.reverse_reverse])
    have localSame : (node t (G.source e)).outstanding e = (node s (G.source e)).outstanding e := by
      by_cases sourceSame : G.target d = G.source e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm here) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,other])]
    exact exactBefore e
```

#### ack_send_credit

A send changes its representation without changing the work debt it accounts for.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCreditSteps.lean#L147)

```lean
/-- Sending an acknowledgment moves the represented credit from the
receiver's pending acknowledgment count into the physical reverse FIFO. -/
theorem ack_send_credit {s t : Config Node Edge} {d : Edge}
    (move : (network G root b old parents).step s (.send d .acknowledgment) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,_,positive,post⟩ := actor_step move
  simp only [actor] at positive post
  have parentSame (i : Node) : (node t i).engagedVia = (node s i).engagedVia := by
    by_cases here : G.source d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have debtSame (i : Node) : (node t i).outstanding = (node s i).outstanding := by
    by_cases here : G.source d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have transitWork (e : Edge) : (transit t e).countP isWork = (transit s e).countP isWork := by
    by_cases here : d = e
    · subst e
      simp [append_frame move,List.countP_append,isWork]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold credit at *
  rw [parentSame,debtSame,transitWork]
  by_cases here : G.reverse d = e
  · subst e
    rw [G.target_reverse,G.reverse_reverse,append_frame move,List.countP_append]
    have priorCredit := exactBefore (G.reverse d)
    rw [G.target_reverse,G.reverse_reverse] at priorCredit
    have updated : (node t (G.source d)).acks d =
        (node s (G.source d)).acks d-1 := by simp [post]
    rw [updated]
    have counted : ([.acknowledgment] : List Frame).countP isAck = 1 := by simp [isAck]
    rw [counted]
    omega
  · have other : d ≠ G.reverse e := fun same => here (by rw [same,G.reverse_reverse])
    have localSame : (node t (G.target e)).acks (G.reverse e) =
        (node s (G.target e)).acks (G.reverse e) := by
      by_cases sourceSame : G.source d = G.target e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm other) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,other])]
    exact exactBefore e
```

#### activate_credit_fields

Starting the old tree queues wakes and searches without creating outstanding debt until a send occurs.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlSteps.lean#L44)

```lean
theorem activate_credit_fields (i : Node) (s : LocalState Edge) :
    let t := activate G b old parents i s
    t.engagedVia = s.engagedVia ∧ t.outstanding = s.outstanding ∧ t.acks = s.acks ∧ t.stopped = s.stopped := by
  unfold activate
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩
```

#### actor_step

A physical event determines its acting node and the local transition at that coordinate.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlSteps.lean#L17)

```lean
theorem actor_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) :
    localStep G root b old parents (actor G a) (node s (actor G a)) a (node t (actor G a)) := by
  have part : Participates (process G root b old parents (actor G a)) (node s (actor G a)) a (node t (actor G a)) :=
    move.2 (.inl (actor G a))
  cases a <;>
    simpa [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
```

#### actual_credits

The complete invariant holds at every boundary of a stop-free execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTree.lean#L99)

```lean
theorem actual_credits {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    CreditInvariant G root (r.stateAt n) := by
  refine ⟨actual_exact_credit run live n,actual_parent_target run n,
    actual_engagement_wellFounded run live n,?_,?_⟩
  · intro e active
    by_contra inactive
    obtain ⟨noWake,noSearch,_⟩ := actual_inactivity run n _ inactive e rfl
    simp [noWake,noSearch] at active
  · intro e positive
    by_contra inactive
    have noDebt := (actual_inactivity run n _ inactive e rfl).2.2
    omega
```

#### actual_frontier_invariant

The eager search projection accounts for all unstarted frontier seeds throughout a legal execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlFrontier.lean#L118)

```lean
/-- The installed old frontier is immutable. Until start arrives it has
no physical search seed; the eager search projection may hold it virtually. -/
theorem actual_frontier_invariant {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (k : Nat) (i : Node) :
    FrontierInvariant b old i (node (r.stateAt k) i) := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = makeInitial old parents i := run.1 (.inl i)
    rw [start]
    exact frontier_init i
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact component_preserves_frontier (run.2 _ _ _ hit) i ih
```

#### actual_inactivity

An inactive nonroot holds no pending wakes, searches or positive outgoing debt.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlOwnership.lean#L208)

```lean
theorem actual_inactivity {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) (i : Node) :
    Inactivity G root i (node (r.stateAt n) i) := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = makeInitial old parents i := run.1 (.inl i)
    rw [init]
    intro _ e _
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        exact local_inactivity (actor_step step) ih
      · rw [other_endpoint step here]
        exact ih
```

#### actual_parent_target

A newly recorded engagement uses the port on which the work actually arrived.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlOwnership.lean#L230)

```lean
theorem actual_parent_target {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) (i : Node) (e : Edge)
    (held : (node (r.stateAt n) i).engagedVia = some e) : G.target e = i := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = makeInitial old parents i := run.1 (.inl i)
    rw [init] at held
    contradiction
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => exact ih (by simpa [Path.stateAt,hit] using held)
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit] at held
      by_cases here : actor G a = i
      · subst i
        rcases local_parent_retained_or_received (actor_step step) held with prior | ⟨_,_,target,_⟩
        · exact ih prior
        · exact target
      · rw [other_endpoint step here] at held
        exact ih held
```

#### actual_prefix_projects_with_send_count

Retained search sends correspond one-to-one with sends in the legal projected prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlSearchCost.lean#L24)

```lean
theorem actual_prefix_projects_with_send_count
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    ∃ labels, Execution (HybridBFS.network G b old parents)
      (projectConfig G b old r.start) labels (projectConfig G b old (r.stateAt n)) ∧
        labels.countP isWorkSend = searchSendCount r n ∧ ∀ i, .stop i ∉ labels := by
  induction n with
  | zero => exact ⟨[],.nil _,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨labels,prefixRun,counts,clean⟩ := ih
    cases hit : r.events.get? n with
    | none =>
      refine ⟨labels,?_,?_,clean⟩
      · simpa [Path.stateAt,hit] using prefixRun
      · simpa [searchSendCount,Word.rank,hit] using counts
    | some event =>
      obtain ⟨a,t⟩ := event
      have projected := step_projects (run.2 _ _ _ hit) (actual_frontier_invariant run n)
      rw [Path.poststate hit]
      cases kept : searchAction a with
      | none =>
        simp only [kept] at projected
        refine ⟨labels,projected.symm ▸ prefixRun,?_,clean⟩
        simpa [searchSendCount,Word.rank,hit,isSearchSend,kept] using counts
      | some search =>
        simp only [kept] at projected
        refine ⟨labels++[search],prefixRun.snoc projected,?_,?_⟩
        · simpa [List.countP_append,searchSendCount,Word.rank,hit,isSearchSend,kept] using counts
        · intro i member
          rw [List.mem_append,List.mem_singleton] at member
          rcases member with earlier | stop
          · exact clean i earlier
          · subst search
            have physical : a = .stop i := by
              cases a with
              | stop j => cases Option.some.inj kept; rfl
              | send e frame | receive e frame =>
                cases frame with
                | acknowledgment => contradiction
                | work job => cases job <;> simp [searchAction] at kept
              | respond | internal => contradiction
              | invoke _ impossible => exact impossible.elim
            exact live n i t (physical ▸ hit)
```

#### actual_report_no_work_if_credit

The root must have started and satisfy the readiness condition at the report’s pre-state.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCredits.lean#L116)

```lean
/-- A real block report uses the root's local readiness guard. The
pending work conclusion is conditional on the invariant at that boundary. -/
theorem actual_report_no_work_if_credit {s t : Config Node Edge}
    (move : (network G root b old parents).step s (.respond root ()) t)
    (valid : CreditInvariant G root s) :
    ∀ e, (node s (G.source e)).wakePending e = false ∧
      (node s (G.source e)).search.work.pending e = [] ∧ (transit s e).countP isWork = 0 := by
  have participates : Participates (process G root b old parents root)
      (node s root) (.respond root ()) (node t root) := move.2 (.inl root)
  have step : localStep G root b old parents root (node s root)
      (.respond root ()) (node t root) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using participates
  exact ready_root_no_work valid step.2.2.2.2.1
```

#### actual_running

Wake, search and acknowledgment processing do not stop an endpoint.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlOwnership.lean#L129)

```lean
theorem actual_running {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) (i : Node) :
    (node (r.stateAt n) i).stopped = false := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = makeInitial old parents i := run.1 (.inl i)
    rw [init]
    rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        refine (stopped_unchanged (actor_step step) ?_).trans ih
        intro j eq
        exact live n j t (eq ▸ hit)
      · rw [other_endpoint step here]
        exact ih
```

#### actual_wake_starts

A valid wake consumes the actual FIFO head and sets the child’s start latch.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlWake.lean#L113)

```lean
theorem actual_wake_starts {s t : Config Node Edge} {e : Edge}
    (step : (network G root b old parents).step s (.receive e (.work (.wake b.base))) t)
    (active : (node s (G.target e)).stopped = false)
    (authorized : parents (G.target e) = some e) :
    (node t (G.target e)).search.started = true := by
  have action : localStep G root b old parents (G.target e) (node s (G.target e))
      (.receive e (.work (.wake b.base))) (node t (G.target e)) := actor_step step
  obtain ⟨_,post⟩ := action
  rw [post]
  simp only [receiveWork,active,Bool.false_eq_true,ite_false,perform,authorized,true_and,ite_true]
  unfold engageOrAck
  have activation : (activate G b old parents (G.target e) (node s (G.target e))).search.started = true := by
    unfold activate
    split
    · assumption
    · rfl
  split <;> exact activation
```

#### channel_projection

The first retained physical search payload is the first payload visible to the search projection.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlErasure.lean#L122)

```lean
theorem channel_projection (e : Edge) {s t : Config Node Edge} {a : Act Node Edge}
    (part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) a (transit t e)) :
    match searchAction a with
    | none => (transit t e).filterMap searchFrame = (transit s e).filterMap searchFrame
    | some b => Participates (PointToPoint.fifo e : Automaton (List HybridBFS.Frame) (HybridBFS.Act Node Edge))
        ((transit s e).filterMap searchFrame) b ((transit t e).filterMap searchFrame) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop | respond | internal =>
    have same : transit t e = transit s e := by simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,same]
  | send d frame =>
    by_cases port : d = e
    · subst d
      have update : transit t e = transit s e ++ [frame] := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame with
      | acknowledgment =>
        simp [searchAction,update,searchFrame,List.filterMap_cons]
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel,
          update,List.filterMap_append,List.filterMap_cons,searchFrame]
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame with
      | acknowledgment => exact congrArg (List.filterMap searchFrame) same
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]
  | receive d frame =>
    by_cases port : d = e
    · subst d
      have update : transit s e = frame :: transit t e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame with
      | acknowledgment =>
        simp [searchAction,update,searchFrame,List.filterMap_cons]
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel,
          update,List.filterMap_cons,searchFrame]
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame with
      | acknowledgment => exact congrArg (List.filterMap searchFrame) same
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]
```

#### channel_traffic_balance

Sends equal received plus in-flight occurrences on each independent physical FIFO.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTraffic.lean#L27)

```lean
/-- FIFO accounting preserves the exact number of work or acknowledgment
occurrences, including repeated equal payloads on the same port. -/
theorem channel_traffic_balance (run : r.IsExecution (network G root b old parents))
    (e : Edge) (keep : Frame → Bool) (n : Nat) :
    recvOn e keep r n + (transit (r.stateAt n) e).countP keep = sentOn e keep r n := by
  induction n with
  | zero =>
    have empty : transit (r.stateAt 0) e = [] := run.1 (.inr e)
    simp [sentOn,recvOn,Word.rank,empty]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn,recvOn,Word.rank,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | invoke _ x => exact x.elim
      | respond | stop | internal =>
        rw [other_channel move (by simp [channelPort])]
        simpa [sentOn,recvOn,Word.rank,hit] using ih
      | send d m =>
        by_cases here : d = e
        · subst d
          have inc : sentOn e keep r (n+1) = sentOn e keep r n + (if keep m then 1 else 0) := by
            simp [sentOn,Word.rank,hit]
          have same : recvOn e keep r (n+1) = recvOn e keep r n := by simp [recvOn,Word.rank,hit]
          rw [inc,same,append_frame move,List.countP_append]
          simp only [List.countP_cons,List.countP_nil,Nat.zero_add]
          omega
        · rw [other_channel move (by simp [channelPort,here])]
          simpa [sentOn,recvOn,Word.rank,hit,here] using ih
      | receive d m =>
        by_cases here : d = e
        · subst d
          have inc : recvOn e keep r (n+1) = recvOn e keep r n + (if keep m then 1 else 0) := by
            simp [recvOn,Word.rank,hit]
          have same : sentOn e keep r (n+1) = sentOn e keep r n := by simp [sentOn,Word.rank,hit]
          rw [inc,same]
          rw [remove_frame move,List.countP_cons] at ih
          omega
        · rw [other_channel move (by simp [channelPort,here])]
          simpa [sentOn,recvOn,Word.rank,hit,here] using ih
```

#### communication_on_bound

Both transmitted and received work and acknowledgment counts are bounded in each prefix.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlExhaustion.lean#L79)

```lean
theorem communication_on_bound (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (e : Edge) (n : Nat) :
    communicationOn r e n ≤ 4*(Fintype.card Edge*b.width+1) := by
  have forward := port_work_limit run live oldWithin e n
  have reverse := port_work_limit run live oldWithin (G.reverse e) n
  obtain ⟨_,workReceive,_⟩ := actual_ack_cost run live e n
  obtain ⟨ackSend,workReceiveReverse,ackReceive⟩ := actual_ack_cost run live (G.reverse e) n
  rw [G.reverse_reverse] at ackSend ackReceive
  rw [communication_on_partition]
  omega
```

#### control_ack_choice_erases

Recording a temporary parent or scheduling an acknowledgment leaves search unchanged.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControl.lean#L221)

```lean
theorem control_ack_choice_erases (i : Node) (e : Edge) (s : LocalState Edge) :
    project G b old i (engageOrAck G root i e s) = project G b old i s := by
  simp only [engageOrAck]
  split <;> rfl
```

#### control_activation_erases

Physical frontier seeds replace the virtual seeds, and wake frames belong to control.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControl.lean#L214)

```lean
theorem control_activation_erases (i : Node) (s : LocalState Edge) :
    project G b old i (activate G b old parents i s) = project G b old i s := by
  simp only [activate]
  split
  · rfl
  · exact DelayedSeed.activation_erases G i b _ s.search
```

#### control_wake_erases

A matching wake materializes the virtual search seed.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControl.lean#L226)

```lean
theorem control_wake_erases (i : Node) (e : Edge) (tag : Nat) (s : LocalState Edge) :
    project G b old i (receiveWork G root b old parents i e (.wake tag) s) = project G b old i s := by
  simp only [receiveWork]
  split
  · rfl
  · rw [control_ack_choice_erases]
    simp only [perform]
    split
    · exact control_activation_erases G b old parents i s
    · rfl
```

#### disengage_credit

Clearing the temporary parent moves its credit to the reverse-port acknowledgment queue.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCreditSteps.lean#L284)

```lean
/-- Disengaging converts the withheld acknowledgment into a local
acknowledgment waiting on the reverse port. -/
theorem disengage_credit {s t : Config Node Edge} {i : Node}
    (move : (network G root b old parents).step s (.internal i .release) t)
    (parentAt : ∀ v e, (node s v).engagedVia = some e → G.target e = v)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,_,_,_,parent,held,post⟩ := actor_step move
  simp only [actor] at held post
  have targets := parentAt i parent held
  have debtSame (j : Node) : (node t j).outstanding = (node s j).outstanding := by
    by_cases active : i = j
    · subst j
      simp only [post]
    · rw [other_endpoint move active]
  have channelSame (e : Edge) : transit t e = transit s e :=
    other_channel move (by simp [channelPort])
  intro e
  have priorCredit := exactBefore e
  unfold credit at priorCredit ⊢
  rw [debtSame,channelSame,channelSame]
  by_cases target : G.target e = i
  · rw [target,post]
    rw [target,held] at priorCredit
    by_cases same : e = parent
    · subst e
      simp only [ite_true] at priorCredit
      simp only [reduceCtorEq,ite_false,Nat.add_zero,Function.update_self]
      omega
    · have different : G.reverse e ≠ G.reverse parent := by
        intro equal
        apply same
        rw [← G.reverse_reverse e,← G.reverse_reverse parent,equal]
      simp only [Option.some.injEq,Ne.symm same,ite_false,Nat.add_zero] at priorCredit
      simp only [reduceCtorEq,ite_false,Nat.add_zero,Function.update_of_ne different]
      exact priorCredit
  · rw [other_endpoint move (Ne.symm target)]
    exact priorCredit
```

#### endpoint_projection

The endpoint either participates in a preserved search action or preserves the projected state.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlErasure.lean#L92)

```lean
theorem endpoint_projection (i : Node) {s t : Config Node Edge} {a : Act Node Edge}
    (part : Participates (process G root block old parents i) (node s i) a (node t i))
    (valid : FrontierInvariant block old i (node s i)) :
    match searchAction a with
    | none => (projectWork G block old i (node t i)) = (projectWork G block old i (node s i))
    | some b => Participates (HybridBFS.process G block old parents i) (projectWork G block old i (node s i)) b (projectWork G block old i (node t i)) := by
  by_cases idle : (process G root block old parents i).role a = .absent
  · have other : node t i = node s i := by simpa [Participates,idle] using part
    cases kept : searchAction a with
    | none => rw [other]
    | some b =>
      have role := work_role (G := G) (.inl i) kept
      change (process G root block old parents i).role a = (HybridBFS.process G block old parents i).role b at role
      simp [Participates,← role,idle,other]
  · have participates : localStep G root block old parents i (node s i) a (node t i) := by
      rw [Participates,ite_eq_right idle] at part
      exact part
    have localWork := local_projects participates valid
    cases kept : searchAction a with
    | none => simpa only [kept] using localWork
    | some b =>
      have role := work_role (G := G) (.inl i) kept
      change (process G root block old parents i).role a = (HybridBFS.process G block old parents i).role b at role
      change Participates (HybridBFS.process G block old parents i) (projectWork G block old i (node s i)) b (projectWork G block old i (node t i))
      unfold Participates
      rw [← role,ite_eq_right idle]
      change HybridBFS.localStep G block i (projectWork G block old i (node s i)) b (projectWork G block old i (node t i))
      simpa only [kept] using localWork
```

#### fair_controller_reports

Bound all activity and apply weak fairness to the resulting quiet suffix.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlLiveness.lean#L108)

```lean
/-- Every fair stop-free block reaches a real root report. The proof
derives finite activity from actual message and command budgets, then
uses weak fairness to rule out an unfinished quiet suffix. -/
theorem fair_controller_reports (fair : r.IsFairExecution (tasks G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ n t, r.events.get? n = some (.respond root (),t) := by
  obtain ⟨_,quiet⟩ := actual_controller_exhausts fair.1 live oldWithin
  obtain ⟨n,_,t,report⟩ := fair_quiet_has_report fair live quiet
  exact ⟨n,t,report⟩
```

#### handled_wake_fields

Waking the endpoint or relaxing a label preserves its engagement port and accounting counters before acknowledgment handling.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlSteps.lean#L32)

```lean
theorem handled_wake_fields (i : Node) (e : Edge) (job : Job) (s : LocalState Edge) :
    let t := perform G b old parents i e job s
    t.engagedVia = s.engagedVia ∧ t.outstanding = s.outstanding ∧ t.acks = s.acks ∧ t.stopped = s.stopped := by
  cases job with
  | search m => exact ⟨rfl,rfl,rfl,rfl⟩
  | wake tag =>
    simp only [perform]
    split
    · unfold activate
      split <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
```

#### initial_credit

All four locations of work credit are empty at the initial boundary.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCredits.lean#L44)

```lean
theorem initial_credit (s : Config Node Edge) (init : (network G root b old parents).initial s) :
    CreditInvariant G root s := by
  have localInit (i : Node) : node s i = makeInitial old parents i := init (.inl i)
  have empty (e : Edge) : transit s e = [] := init (.inr e)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    simp [credit,localInit,makeInitial,empty]
  · intro i e h
    simp [localInit,makeInitial] at h
  · refine ⟨fun i => .intro i ?_⟩
    rintro j ⟨e,_,edge⟩
    simp [localInit,makeInitial] at edge
  · intro e waiting
    simp [localInit,makeInitial] at waiting
  · intro e positive
    simp [localInit,makeInitial] at positive
```

#### initial_projects

The projection inserts eager seeds and removes control traffic.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlProjection.lean#L31)

```lean
/-- The delayed model starts with physical queues empty. The projection
inserts the old frontier's virtual seed and erases control traffic. -/
theorem initial_projects {s : Config Node Edge} (initial : (network G root b old parents).initial s) :
    (HybridBFS.network G b old parents).initial (projectConfig G b old s) := by
  intro component
  cases component with
  | inl i =>
    have localInit : node s i = makeInitial old parents i := initial (.inl i)
    change projectWork G b old i (node s i) = HybridBFS.initial G b old parents i
    rw [localInit]
    simp only [projectWork,project,makeInitial,HybridBFS.initial]
    rw [DelayedSeed.unstarted_initial_projects]
  | inr e =>
    have empty : transit s e = [] := initial (.inr e)
    change (transit s e).filterMap searchFrame = []
    rw [empty]
    rfl
```

#### local_projects

A retained search step agrees with the eager endpoint automaton; start and acknowledgment events preserve its projected state.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlErasure.lean#L19)

```lean
theorem local_projects {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (step : localStep G root block old parents i s a t) (valid : FrontierInvariant block old i s) :
    match searchAction a with
    | none => projectWork G block old i t = projectWork G block old i s
    | some search => HybridBFS.localStep G block i (projectWork G block old i s) search (projectWork G block old i t) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨here,rfl⟩ := step
    exact ⟨here,rfl⟩
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := step
    rfl
  | internal j c =>
    cases c with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := step
      simp only [searchAction,projectWork,control_activation_erases]
      congr 1
      exact (activate_credit_fields (G := G) (b := block) (old := old) (parents := parents) i s).2.2.2
    | release =>
      obtain ⟨_,_,_,_,e,_,rfl⟩ := step
      rfl
  | send e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := step
      rfl
    | work job =>
      cases job with
      | wake tag =>
        obtain ⟨_,_,_,_,_,rfl⟩ := step
        rfl
      | search m => exact local_search_send_projects step valid.2
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := step
      rfl
    | work job =>
      cases job with
      | search m => exact local_search_receive_projects step valid.1
      | wake tag =>
        obtain ⟨_,rfl⟩ := step
        simp only [searchAction,projectWork,control_wake_erases]
        congr 1
        unfold receiveWork
        split
        · rfl
        · unfold engageOrAck
          have field := (handled_wake_fields (G := G) (b := block) (old := old)
            (parents := parents) i e (.wake tag) s).2.2.2
          split <;> exact field
```

#### local_search_receive_projects

The bounded relaxation agrees with the eager work model on the projected state.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlProjection.lean#L49)

```lean
theorem local_search_receive_projects {i : Node} {s t : LocalState Edge} {e : Edge}
    {m : HybridBFS.Frame}
    (move : localStep G root b old parents i s (.receive e (.work (.search m))) t)
    (exactFrontier : InitialFrontierStillExact b old i s) :
    HybridBFS.localStep G b i (projectWork G b old i s) (.receive e m) (projectWork G b old i t) := by
  obtain ⟨here,post⟩ := move
  refine ⟨here,?_⟩
  rw [post]
  have stoppedField (q : LocalState Edge) : (engageOrAck G root i e q).stopped = q.stopped := by
    unfold engageOrAck
    split <;> rfl
  by_cases stopped : s.stopped = true
  · simp [receiveWork,projectWork,stopped]
  · change projectWork G b old i (receiveWork G root b old parents i e (.search m) s) =
      if s.stopped = true then projectWork G b old i s else
        {projectWork G b old i s with search := receive G i b e m (project G b old i s)}
    rw [ite_eq_right stopped]
    simp only [receiveWork,ite_eq_right stopped,projectWork,control_ack_choice_erases,stoppedField,perform]
    congr 1
    exact DelayedSeed.search_receive_projects G i b _ s.search e m
      (fun tagged => exactFrontier (by simpa using tagged))
```

#### local_search_send_projects

An unstarted frontier has no physical search packet to send, so a retained send removes the same head in both models.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlProjection.lean#L71)

```lean
theorem local_search_send_projects {i : Node} {s t : LocalState Edge} {e : Edge}
    {m : HybridBFS.Frame}
    (move : localStep G root b old parents i s (.send e (.work (.search m))) t)
    (unseeded : DormantFrontierHasNoSearch b old i s) :
    HybridBFS.localStep G b i (projectWork G b old i s) (.send e m) (projectWork G b old i t) := by
  obtain ⟨here,active,_,tail,head,post⟩ := move
  have noVirtual : ¬ (old i = some b.base ∧ s.search.started = false) := by
    intro wait
    have empty := unseeded wait.1 wait.2 e
    rw [empty] at head
    cases head
  refine ⟨here,active,tail,?_,?_⟩
  · simpa [projectWork,project,DelayedSeed.project,noVirtual] using head
  · rw [post]
    simp [projectWork,project,DelayedSeed.project,noVirtual]
```

#### outstanding_traffic_balance

The outstanding counter plus received acknowledgments equals the actual work sends on that port.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlTraffic.lean#L158)

```lean
theorem outstanding_traffic_balance (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (e : Edge) (n : Nat) :
    (node (r.stateAt n) (G.source e)).outstanding e + recvOn (G.reverse e) isAck r n =
      sentOn e isWork r n := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = makeInitial old parents (G.source e) := run.1 (.inl _)
    simp [init,makeInitial,sentOn,recvOn,Word.rank]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn,recvOn,Word.rank,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit,outstanding_step move]
      cases a with
      | invoke _ x => exact x.elim
      | stop | respond | internal =>
        simpa [sentOn,recvOn,Word.rank,hit] using ih
      | send d frame =>
        cases frame with
        | acknowledgment =>
          simpa [sentOn,recvOn,Word.rank,hit,isWork] using ih
        | work job =>
          by_cases atPort : d = e <;> simp [sentOn,recvOn,Word.rank,hit,isWork,atPort] at ih ⊢ <;> omega
      | receive d frame =>
        cases frame with
        | work job =>
          simpa [sentOn,recvOn,Word.rank,hit,isAck] using ih
        | acknowledgment =>
          by_cases same : d = G.reverse e
          · subst d
            have debt := actual_exact_credit run live n e
            unfold credit at debt
            rw [remove_frame move,List.countP_cons] at debt
            simp only [isAck,ite_true] at debt
            have positive : 0 < (node (r.stateAt n) (G.source e)).outstanding e := by omega
            simp [sentOn,recvOn,Word.rank,hit,isAck,G.reverse_reverse] at ih ⊢
            omega
          · have other : G.reverse d ≠ e := fun eq => same (by rw [← eq,G.reverse_reverse])
            simpa [sentOn,recvOn,Word.rank,hit,isAck,same,other] using ih
```

#### port_work_limit

A port contributes at most one wake and its search sends are bounded by the global projected search budget.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlExhaustion.lean#L47)

```lean
theorem port_work_limit (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (e : Edge) (n : Nat) :
    sentOn e isWork r n ≤ Fintype.card Edge*b.width + 1 := by
  have search := controller_search_message_bound run live oldWithin n
  have wake := actual_wake_cost run e n
  have sum := work_sends_charge_to_search_and_wake (r := r) e n
  omega
```

#### ready_root_no_work

A nonroot with a withheld acknowledgment has a parent with positive debt, which is incompatible with the well-founded root guard argument.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCredits.lean#L85)

```lean
/-- With the credit invariant, the local root guard implies that both wake
and search traffic are exhausted. Projected frontier seeds still require
a separate proof that every recorded old node received its wake. -/
theorem ready_root_no_work {s : Config Node Edge}
    (valid : CreditInvariant G root s) (rootReady : ready G root (node s root)) :
    ∀ e, (node s (G.source e)).wakePending e = false ∧
      (node s (G.source e)).search.work.pending e = [] ∧ (transit s e).countP isWork = 0 := by
  intro e
  have finished := ready_has_no_nonroot_engagement valid rootReady
  have sourceReady : (node s (G.source e)).wakePending e = false ∧
      (node s (G.source e)).search.work.pending e = [] ∧ (node s (G.source e)).outstanding e = 0 := by
    by_cases here : G.source e = root
    · exact here.symm ▸ rootReady e here
    · have idle : ¬ owns root (G.source e) (node s (G.source e)) := by
        simp [owns,here,finished _ here]
      have noWork : ¬ ((node s (G.source e)).wakePending e = true ∨
          (node s (G.source e)).search.work.pending e ≠ []) := fun h => idle (valid.pendingOwned e h)
      have wake : (node s (G.source e)).wakePending e = false := by
        cases value : (node s (G.source e)).wakePending e
        · rfl
        · exact (noWork (Or.inl value)).elim
      have noPending := Classical.byContradiction (fun waiting => noWork (Or.inr waiting))
      have zero : (node s (G.source e)).outstanding e = 0 := by
        by_contra! positive
        exact idle (valid.debtOwned e (by omega))
      exact ⟨wake,noPending,zero⟩
  have eq := valid.balanced e
  rw [sourceReady.2.2] at eq
  unfold credit at eq
  exact ⟨sourceReady.1,sourceReady.2.1,by omega⟩
```

#### report_builds_next_parents

Combine old shortest-path parents with the verified incoming ports of newly discovered nodes.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSSuccessorSnapshot.lean#L20)

```lean
/-- The completed block has the parent edges required by the next
block: old edges remain valid and each added node has a parent at the
previous exact depth. -/
theorem Control.report_builds_next_parents {r : Path (Control.Config Node Edge) (Control.Act Node Edge)}
    (run : r.IsExecution (Control.network G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Control.Config Node Edge}
    (report : r.events.get? n = some (.respond i (),t)) :
    Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) := by
  obtain ⟨_,exact,unchanged,added⟩ := Control.actual_report_exact_with_parents run live oldExact oldParents report
  intro j d label
  by_cases within : d+1 ≤ b.base
  · have depth := (exact j (d+1)).mp label
    have before := (oldExact j (d+1)).mpr ⟨within,depth.2⟩
    obtain ⟨e,chosen,target,sourceLabel⟩ := oldParents j d before
    have sourceDepth := (oldExact (G.source e) d).mp sourceLabel
    exact ⟨e,(unchanged j _ before).trans chosen,target,
      (exact (G.source e) d).mpr ⟨sourceDepth.1.trans (Nat.le_add_right _ _),sourceDepth.2⟩⟩
  · obtain ⟨e,p,chosen,target,length,atSource⟩ := added j (d+1) (Nat.lt_of_not_ge within) label
    have same : p = d := Nat.add_right_cancel length
    subst p
    exact ⟨e,chosen,target,atSource⟩
```

#### report_latched_at_disabled

An engaged leaf must be able to release in a disabled state, so all engagement debts have settled and the root must have reported.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlQuiet.lean#L137)

```lean
theorem report_latched_at_disabled {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat)
    (disabled : ∀ c, ¬ (tasks G root b old parents).Enabled c (r.stateAt n)) :
    (node (r.stateAt n) root).reported = true := by
  let s := r.stateAt n
  have active (i : Node) := actual_running run live n i
  have valid := actual_credits run live n
  have rootClear := root_never_engages run n
  have none (i : Node) : (node s i).engagedVia = none := by
    by_cases atRoot : i = root
    · subst i
      exact rootClear
    · exact no_engagement_when_disabled disabled active valid rootClear i atRoot
  have ready : ready G root (node s root) := by
    intro e source
    have pending := disabled_local_work disabled active valid e
    have zero := valid.balanced e
    unfold credit at zero
    rw [disabled_channels disabled e,none,disabled_channels disabled (G.reverse e)] at zero
    have noAck := disabled_acks disabled active (G.reverse e)
    rw [G.source_reverse] at noAck
    rw [noAck] at zero
    exact source ▸ ⟨pending.1,pending.2,by simpa using zero⟩
  have started : (node s root).search.started = true := by
    cases begun : (node s root).search.started
    · have owner : LocallyControlled (process G root b old parents root) (.internal root .begin) := by
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
      exact (no_local_command disabled owner ⟨rfl,rfl,active root,begun,rfl⟩).elim
    · rfl
  cases reported : (node s root).reported
  · have owner : LocallyControlled (process G root b old parents root) (.respond root ()) := by
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
    exact (no_local_command disabled owner ⟨rfl,rfl,active root,started,ready,reported,rfl⟩).elim
  · rfl
```

#### step_preserves_frontier

An old frontier stores its existing depth; only a wake or root start can materialize its seed.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlFrontier.lean#L61)

```lean
theorem step_preserves_frontier {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (valid : FrontierInvariant b old i s) :
    FrontierInvariant b old i t := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact valid
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    exact valid
  | internal j command =>
    cases command with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact activate_preserves valid
    | release =>
      obtain ⟨_,_,_,_,e,_,rfl⟩ := move
      exact valid
  | receive port frame =>
    cases frame with
    | work job =>
      obtain ⟨_,rfl⟩ := move
      exact work_receive_preserves job valid
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      exact valid
  | send port frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      exact valid
    | work job =>
      cases job with
      | wake tag =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        exact valid
      | search m =>
        obtain ⟨_,_,_,tail,head,rfl⟩ := move
        refine ⟨valid.1,?_⟩
        intro frontier unstarted e
        have empty := valid.2 frontier unstarted port
        rw [empty] at head
        cases head
```

#### wake_obligation

A wake is waiting, in transit, or already reflected in the child’s start latch.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlWake.lean#L131)

```lean
/-- Along an old parent port, a started source has a wake waiting or in
transit, or its destination has already started. -/
theorem wake_obligation {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat)
    (e : Edge) (registered : parents (G.target e) = some e)
    (started : (node (r.stateAt n) (G.source e)).search.started = true) :
    (node (r.stateAt n) (G.source e)).wakePending e = true ∨
      Frame.work (.wake b.base) ∈ transit (r.stateAt n) e ∨
      (node (r.stateAt n) (G.target e)).search.started = true := by
  induction n with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = makeInitial old parents (G.source e) := run.1 (.inl _)
    rw [initial] at started
    contradiction
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih (by simpa [Path.stateAt,hit] using started)
    | some event =>
      obtain ⟨a,t⟩ := event
      let s := r.stateAt n
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit] at started ⊢
      rcases step_wake_effect step (G.source e) with ⟨priorStart,changes⟩ | ⟨_,newWakes⟩
      · rcases ih (priorStart.symm.trans started) with pending | queued | delivered
        · by_cases remains : (node t (G.source e)).wakePending e = true
          · exact Or.inl remains
          · have sent := changes e (fun same => remains (same.trans pending))
            subst a
            exact Or.inr (Or.inl (by rw [append_frame step]; simp))
        · right
          cases a with
          | invoke _ impossible => exact impossible.elim
          | stop _ | respond _ _ | internal _ _ =>
            exact Or.inl (by rwa [other_channel step (by simp [channelPort])])
          | send d frame =>
            by_cases here : d = e
            · subst d
              exact Or.inl (by rw [append_frame step]; exact List.mem_append_left _ queued)
            · exact Or.inl (by rwa [other_channel step (by simp [channelPort,here])])
          | receive d frame =>
            by_cases here : d = e
            · subst d
              rw [remove_frame step,List.mem_cons] at queued
              rcases queued with atHead | remains
              · subst frame
                exact Or.inr (actual_wake_starts step (actual_running run live n _) registered)
              · exact Or.inl remains
            · exact Or.inl (by rwa [other_channel step (by simp [channelPort,here])])
        · exact Or.inr (Or.inr (stays_started step delivered))
      · exact Or.inl (newWakes e rfl registered)
```

#### work_receive_credit

A running idle nonroot holds its first acknowledgment; other receivers queue it immediately.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCreditSteps.lean#L194)

```lean
/-- A running work receiver consumes one transit item and transfers that
credit to its new parent latch or to a pending acknowledgment. -/
theorem work_receive_credit {s t : Config Node Edge} {d : Edge} {m : Job}
    (move : (network G root b old parents).step s (.receive d (.work m)) t)
    (running : (node s (G.target d)).stopped = false)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  have action : localStep G root b old parents (G.target d) (node s (G.target d))
      (.receive d (.work m)) (node t (G.target d)) := actor_step move
  obtain ⟨_,post⟩ := action
  have notStopped : (node s (G.target d)).stopped ≠ true := by simp [running]
  let p := perform G b old parents (G.target d) d m (node s (G.target d))
  obtain ⟨engagement,oldDebt,acks,_⟩ := handled_wake_fields (G := G) (b := b)
    (old := old) (parents := parents) (G.target d) d m (node s (G.target d))
  change p.engagedVia = _ at engagement
  change p.outstanding = _ at oldDebt
  change p.acks = _ at acks
  have receiverPost : node t (G.target d) =
      if G.target d = root ∨ (node s (G.target d)).engagedVia.isSome then
        {p with acks := Function.update (node s (G.target d)).acks (G.reverse d) ((node s (G.target d)).acks (G.reverse d)+1)}
      else {p with engagedVia := some d} := by
    rw [post,receiveWork,ite_eq_right notStopped,engageOrAck]
    change (if G.target d = root ∨ p.engagedVia.isSome then
      {p with acks := Function.update p.acks (G.reverse d) (p.acks (G.reverse d)+1)}
      else {p with engagedVia := some d}) = _
    simp only [engagement,acks]
  have debtSame (i : Node) : (node t i).outstanding = (node s i).outstanding := by
    by_cases here : G.target d = i
    · subst i
      rw [receiverPost]
      split
      · exact oldDebt
      · exact oldDebt
    · rw [other_endpoint move here]
  have transitAcks (e : Edge) : (transit t e).countP isAck = (transit s e).countP isAck := by
    by_cases here : d = e
    · subst e
      simp [remove_frame move,isAck]
    · rw [other_channel move (by simp [channelPort,here])]
  have readyOrNone : ¬(G.target d = root ∨ (node s (G.target d)).engagedVia.isSome) →
      (node s (G.target d)).engagedVia = none := by
    intro inactive
    cases status : (node s (G.target d)).engagedVia with
    | none => rfl
    | some link => exact (inactive (Or.inr (by simp [status]))).elim
  intro e
  have priorCredit := exactBefore e
  unfold credit at priorCredit ⊢
  rw [debtSame,transitAcks]
  by_cases here : d = e
  · subst e
    rw [remove_frame move,List.countP_cons] at priorCredit
    simp only [isWork,ite_true] at priorCredit
    rw [receiverPost]
    by_cases active : G.target d = root ∨ (node s (G.target d)).engagedVia.isSome
    · rw [ite_eq_left active]
      simp only [engagement]
      change _ = _ + (if (node s (G.target d)).engagedVia = some d then 1 else 0) +
        Function.update (node s (G.target d)).acks (G.reverse d)
          ((node s (G.target d)).acks (G.reverse d)+1) (G.reverse d) + _
      rw [Function.update_self]
      omega
    · rw [ite_eq_right active]
      have fresh := readyOrNone active
      simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at priorCredit
      simp only [ite_true,acks]
      omega
  · rw [other_channel move (by simp [channelPort,here])]
    by_cases receiver : G.target d = G.target e
    · rw [← receiver,receiverPost]
      rw [← receiver] at priorCredit
      by_cases active : G.target d = root ∨ (node s (G.target d)).engagedVia.isSome
      · rw [ite_eq_left active]
        simp only [engagement]
        have different : G.reverse e ≠ G.reverse d := by
          intro equal
          apply here
          rw [← G.reverse_reverse d,← G.reverse_reverse e,equal]
        change _ = _ + (if (node s (G.target d)).engagedVia = some e then 1 else 0) +
          Function.update (node s (G.target d)).acks (G.reverse d)
            ((node s (G.target d)).acks (G.reverse d)+1) (G.reverse e) + _
        rw [Function.update_of_ne different]
        exact priorCredit
      · rw [ite_eq_right active]
        have fresh := readyOrNone active
        simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at priorCredit
        simp [Option.some.injEq,here,acks,priorCredit]
    · rw [other_endpoint move receiver]
      exact priorCredit
```

#### work_send_credit

The same event increments the sender’s outstanding counter and the work count on its FIFO.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlCreditSteps.lean#L38)

```lean
/-- Sending work moves one credit from the local pending activity into
the physical FIFO and increases that port's outstanding count by one. -/
theorem work_send_credit {s t : Config Node Edge} {d : Edge} {m : Job}
    (move : (network G root b old parents).step s (.send d (.work m)) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  have effect : ∃ current : LocalState Edge,
      (node t (G.source d)) = {current with outstanding := Function.update (node s (G.source d)).outstanding d ((node s (G.source d)).outstanding d+1)} ∧
      current.engagedVia = (node s (G.source d)).engagedVia ∧
      current.acks = (node s (G.source d)).acks := by
    have action := actor_step move
    cases m with
    | wake tag =>
      obtain ⟨_,_,_,_,_,post⟩ := action
      simp only [actor] at post
      refine ⟨node t (G.source d), ?_⟩
      rw [post]
      exact ⟨rfl,rfl,rfl⟩
    | search frame =>
      obtain ⟨_,_,_,_,_,post⟩ := action
      simp only [actor] at post
      refine ⟨node t (G.source d), ?_⟩
      rw [post]
      exact ⟨rfl,rfl,rfl⟩
  obtain ⟨current,post,engagement,acknowledgments⟩ := effect
  have parentSame (i : Node) : (node t i).engagedVia = (node s i).engagedVia := by
    by_cases here : G.source d = i
    · subst i
      rw [post]
      exact engagement
    · rw [other_endpoint move here]
  have acksSame (i : Node) : (node t i).acks = (node s i).acks := by
    by_cases here : G.source d = i
    · subst i
      rw [post]
      exact acknowledgments
    · rw [other_endpoint move here]
  have transitAcks (e : Edge) : (transit t e).countP isAck = (transit s e).countP isAck := by
    by_cases here : d = e
    · subst e
      rw [append_frame move,List.countP_append]
      simp [isAck]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold credit at *
  rw [parentSame,acksSame,transitAcks]
  by_cases here : d = e
  · subst e
    rw [post,append_frame move,List.countP_append]
    have one : ([.work m] : List Frame).countP isWork = 1 := by simp [isWork]
    rw [one]
    change Function.update (node s (G.source d)).outstanding d
        ((node s (G.source d)).outstanding d+1) d = _
    rw [Function.update_self]
    have priorCredit := exactBefore d
    omega
  · have localSame : (node t (G.source e)).outstanding e = (node s (G.source e)).outstanding e := by
      by_cases sourceSame : G.source d = G.source e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm here) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,here])]
    exact exactBefore e
```

#### work_sends_charge_to_search_and_wake

Each work send is a bounded search or one of the port’s wakes.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSControlExhaustion.lean#L16)

```lean
theorem work_sends_charge_to_search_and_wake (e : Edge) (n : Nat) :
    sentOn e isWork r n ≤ searchSendCount r n + wakeSendsOn r e n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn,searchSendCount,wakeSendsOn,Word.rank,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | invoke _ x => exact x.elim
      | internal | respond | stop =>
        simpa [sentOn,searchSendCount,wakeSendsOn,Word.rank,hit,countsWake,isSearchSend,searchAction,
          isWorkSend] using ih
      | receive d frame =>
        cases frame with
        | acknowledgment =>
          simpa [sentOn,searchSendCount,wakeSendsOn,Word.rank,hit,countsWake,isSearchSend,searchAction] using ih
        | work job =>
          cases job <;> simpa [sentOn,searchSendCount,wakeSendsOn,Word.rank,hit,countsWake,
            isSearchSend,searchAction,isWorkSend] using ih
      | send d frame =>
        cases frame with
        | acknowledgment =>
          simpa [sentOn,searchSendCount,wakeSendsOn,Word.rank,hit,isWork,countsWake,
            isSearchSend,searchAction] using ih
        | work job =>
          cases job <;> by_cases atPort : d = e <;>
            simp [sentOn,searchSendCount,wakeSendsOn,Word.rank,hit,isWork,countsWake,
              isSearchSend,searchAction,isWorkSend,atPort] at ih ⊢ <;> omega
```

#### activation_erases

Starting an old frontier adds its actual seeds, leaving the projected local queue unchanged.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSDelayedSeed.lean#L37)

```lean
/-- A start message materializes the frontier seed already present in
the projection, so the work-only execution has no extra event. -/
theorem activation_erases (G : Wiring Node Edge) (i : Node) (b : Block) (frontier : Bool)
    (s : LocalState Edge) :
    project G i b frontier (activate G i b frontier s) = project G i b frontier s := by
  simp [project,activate]
```

#### search_receive_projects

A search cannot improve the exact depth of an unstarted frontier node.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSDelayedSeed.lean#L44)

```lean
/-- An unstarted frontier is already exact and cannot be improved by a
search frame. Elsewhere the delayed-seed projection is the identity. -/
theorem search_receive_projects (G : Wiring Node Edge) (i : Node) (b : Block)
    (frontier : Bool) (s : LocalState Edge) (e : Edge) (m : Frame)
    (initialDepth : frontier = true → s.work.distance = some b.base) :
    project G i b frontier (acceptSearch G i b e m s) =
      receive G i b e m (project G i b frontier s) := by
  by_cases wait : frontier = true ∧ s.started = false
  · have exactDepth : s.work.distance = some b.base := initialDepth wait.1
    have received := seeded_receive_no_change (G := G) i b e m s.work exactDepth
    have projected : (project G i b frontier s).distance = some b.base := by
      simp [project,wait,exactDepth]
    rw [seeded_receive_no_change (G := G) i b e m _ projected]
    simp [acceptSearch,received]
  · simp [project,acceptSearch,wait]
```

#### unstarted_initial_projects

The initialized projection includes the seeds that a future wake will enqueue.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSDelayedSeed.lean#L60)

```lean
/-- The eager and delayed initialization differ only in whether the
frontier seed is still virtual. -/
theorem unstarted_initial_projects (G : Wiring Node Edge) (i : Node) (b : Block)
    (distance : Option Nat) (parent : Option Edge) :
    project G i b (decide (distance = some b.base))
      ⟨⟨distance,parent,fun _ => []⟩,false⟩ =
        seed G i b ⟨distance,parent,fun _ => []⟩ := by
  by_cases known : distance = some b.base <;> simp [project,seed,known]
```

#### actual_choice_step

A local input changes the acting endpoint and leaves every other endpoint and link unchanged.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSParentUpdates.lean#L100)

```lean
theorem actual_choice_step {oldParent : Node → Option Edge} {registered : Edge → Bool}
    (s : Config Node Edge) (i : Node) (next : Option Edge) :
    (network G oldParent registered).step s (.invoke i next) (chooseState G s i next) := by
  constructor
  · intro absent
    have chosen := ((familyRole_absent_iff _ _).mp absent) (.inl i)
    simp [PointToPoint.family,endpoints,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] at chosen
  · intro component
    cases component with
    | inr e => simp [Participates,LabeledFIFO.channel,PointToPoint.port,chooseState,PointToPoint.family]
    | inl j =>
      change Participates (process G oldParent registered j) (node s j) (.invoke i next)
        (node (chooseState G s i next) j)
      by_cases here : j = i
      · subst j
        simp [process,Participates,PointToPoint.role,PointToPoint.control,PointToPoint.listener,localStep,
          chooseState,node]
      · simp [process,Participates,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here,Ne.symm here,
          chooseState,node]
        rfl
```

#### changeParent

Changing to a different incoming port queues one withdrawal and one attachment when the corresponding parents exist.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistration.lean#L23)

```lean
/-- A parent update withdraws the old registration and issues a new one
on the reverse of the chosen incoming port. Each reverse FIFO preserves
the order of the notices to the corresponding parent. -/
def changeParent (i : Node) (next : Option Edge) (s : Local Edge) : Local Edge :=
  if (∀ e, next = some e → G.target e = i) ∧ next ≠ s.parent then
    {s with
      parent := next
      pending := fun d =>
        s.pending d ++
          if s.parent = some (G.reverse d) then [false]
          else if next = some (G.reverse d) then [true] else []}
  else s
```

#### drained_registrations_are_reciprocal

When both notice queues are empty, the predicted flag is exactly the stored receiver flag.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationSafety.lean#L156)

```lean
/-- Draining registration traffic makes the physical child flags
reciprocal with the actual local parents, including erased old choices. -/
theorem drained_registrations_are_reciprocal (run : r.IsExecution (network G oldParent registered))
    (initially : ∀ e, registered e = decide (oldParent (G.target e) = some e)) {k : Nat}
    (empty : ∀ e, (node (r.stateAt k) (G.source e)).pending e = [] ∧ transit (r.stateAt k) e = []) :
    ∀ e, (node (r.stateAt k) (G.source e)).children e = true ↔
      (node (r.stateAt k) (G.target e)).parent = some e := by
  intro e
  have reverseEmpty := empty (G.reverse e)
  rw [G.source_reverse] at reverseEmpty
  have prediction := registration_at run initially k e
  simp only [predictedChild,reverseEmpty.1,reverseEmpty.2,List.nil_append,List.foldl_nil] at prediction
  rw [prediction]
  simp
```

#### receiveFlag

Apply the Boolean payload to the locally owned child bit on the reverse of the receiving port.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistration.lean#L36)

```lean
def receiveFlag (e : Edge) (m : Bool) (s : Local Edge) : Local Edge :=
  {s with children := Function.update s.children (G.reverse e) m}
```

#### registration_at

Every finite boundary preserves the connection between a predicted flag and the child’s selected parent.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationSafety.lean#L139)

```lean
theorem registration_at (run : r.IsExecution (network G oldParent registered))
    (initially : ∀ e, registered e = decide (oldParent (G.target e) = some e)) (k : Nat) :
    ∀ e, predictedChild G (r.stateAt k) e = decide ((node (r.stateAt k) (G.target e)).parent = some e) := by
  induction k with
  | zero =>
    intro e
    have start (i : Node) : node (r.stateAt 0) i = initial G oldParent registered i := run.1 (.inl i)
    have empty : transit (r.stateAt 0) (G.reverse e) = [] := run.1 (.inr (G.reverse e))
    simp [predictedChild,start,empty,initial,initially]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact registration_step (run.2 _ _ _ hit) ih
```

#### registration_traffic_bound_after_choices

Each later send or receive is charged to the remaining port budget at the last choice.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationDrain.lean#L94)

```lean
theorem registration_traffic_bound_after_choices
    (run : r.IsExecution (network G oldParent registered)) (cut : Nat)
    (noChoices : ∀ k ≥ cut, ∀ i p t, r.events.get? k ≠ some (.invoke i p,t)) (e : Edge) :
    ∀ k ≥ cut, trafficOn r e k + portWork G (r.stateAt k) e =
      trafficOn r e cut + portWork G (r.stateAt cut) e := by
  intro k later
  induction later with
  | refl => rfl
  | @step n after ih =>
    cases hit : r.events.get? n with
    | none => simpa [trafficOn,Word.rank,hit,Path.stateAt] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have spend := steady_port_work (run.2 _ _ _ hit)
        (fun i p eqa => noChoices n after i p t (eqa ▸ hit)) e
      have count : trafficOn r e (n+1) = trafficOn r e n +
          (if channelPort a = some e then 1 else 0) := by simp [trafficOn,Word.rank,hit]
      rw [Path.poststate hit,count]
      omega
```

#### selected_parent

The local update installs a valid desired parent even when the notifications have not yet been delivered.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSParentUpdates.lean#L121)

```lean
theorem selected_parent (i : Node) (next : Option Edge) (s : Local Edge)
    (valid : ∀ e, next = some e → G.target e = i) :
    (changeParent G i next s).parent = next := by
  unfold changeParent
  by_cases different : next ≠ s.parent
  · rw [ite_eq_left ⟨valid,different⟩]
  · rw [ite_eq_right (fun h => different h.2)]
    exact (Classical.byContradiction different).symm
```

#### steady_port_work

Without new choices, a notice waiting locally needs one send and one delivery, and a notice on the wire needs one delivery.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationDrain.lean#L40)

```lean
/-- With no new parent choice, each communication on a port spends one
of its remaining physical send or delivery obligations. -/
theorem steady_port_work {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G oldParent registered).step s a t)
    (noChoice : ∀ i p, a ≠ .invoke i p) (e : Edge) :
    portWork G t e + (if channelPort a = some e then 1 else 0) = portWork G s e := by
  have action := actor_step move
  cases a with
  | invoke i p => exact (noChoice i p rfl).elim
  | internal _ x | respond _ x => exact x.elim
  | stop i =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have same : node t (G.source e) = node s (G.source e) := by
      by_cases here : i = G.source e
      · rw [← here]
        exact post
      · exact other_node move here
    simp [portWork,channelPort,same,channel_unchanged move (by simp [channelPort])]
  | send d m =>
    obtain ⟨_,tail,head,post⟩ := action
    simp only [actor] at head post
    by_cases port : d = e
    · subst d
      simp [portWork,channelPort,post,head,sent_appends move,List.length_append]
      omega
    · unfold portWork
      rw [channel_unchanged move (by simp [channelPort,port])]
      by_cases sharedSource : G.source d = G.source e
      · rw [← sharedSource,post]
        simp [channelPort,port,Function.update_of_ne (Ne.symm port)]
      · simp [channelPort,port,other_node move sharedSource]
  | receive d m =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have pending : (node t (G.source e)).pending = (node s (G.source e)).pending := by
      by_cases i : G.target d = G.source e
      · rw [← i,post]; rfl
      · rw [other_node move i]
    unfold portWork
    rw [pending]
    by_cases port : d = e
    · subst d
      rw [received_removes move]
      simp [channelPort,Nat.add_assoc]
    · rw [channel_unchanged move (by simp [channelPort,port])]
      simp [channelPort,port]
```

#### WorkSound

Every packet witnesses its advertised label at the source of its port.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkSafety.lean#L20)

```lean
def WorkSound (G : Wiring Node Edge) (root : Node) (b : Block) (s : Config Node Edge) : Prop :=
  (∀ i d, (node s i).search.distance = some d → HopWalk G root i d ∧ d ≤ b.limit) ∧
  (∀ e m, m ∈ (node s (G.source e)).search.pending e → FrameSound G root b e m) ∧
  (∀ e m, m ∈ transit s e → FrameSound G root b e m)
```

#### accepted_search_spends_opportunity

Each accepted candidate reduces the number of possible later improvements.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L124)

```lean
/-- Every accepted search spends one opportunity even when the network
has queued many stale advertisements. -/
theorem accepted_search_spends_opportunity (b : Block) (frame : Frame)
    (distance : Option Nat) (lower : b.base < frame.distance+1)
    (upper : frame.distance+1 ≤ b.limit) (better : Better (frame.distance+1) distance) :
    remaining b (some (frame.distance+1)) + 1 ≤ remaining b distance := by
  cases distance with
  | none =>
    simp only [remaining, Block.limit] at upper ⊢
    omega
  | some d =>
    change frame.distance+1 < d at better
    simp only [remaining]
    omega
```

#### drained_block_exact

An initialized block with no pending work and no in-flight packets satisfies every required edge inequality.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkComplete.lean#L157)

```lean
theorem drained_block_exact {root : Node}
    (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (exactOld : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    {k : Nat} (drained : WorkDrained G (r.stateAt k)) :
    ∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
      d ≤ b.limit ∧ i ∈ frontier G root d := by
  have oldWithin (i d) (value : old i = some d) := ((exactOld i d).mp value).1
  have coverage := work_advertised_at run live oldWithin k
  refine exact_at_block_boundary b _ (work_sound_at run (fun i d => (exactOld i d).mp) k).1 ?_ ?_
  · intro i d layer radius
    exact (old_label_preserved run i ((exactOld i d).mpr ⟨radius,layer⟩) radius k).1
  · intro e d known lower upper
    have completed := coverage e d known lower upper
    change TargetBound G (r.stateAt k) e d
    simpa [(drained e).1,(drained e).2] using completed
```

#### eligible_receive_installs_no_more

Either it accepts the frame or it already holds a label at most the candidate.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L73)

```lean
theorem eligible_receive_installs_no_more (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) (tag : frame.base = b.base)
    (lower : b.base < frame.distance+1) (upper : frame.distance+1 ≤ b.limit) :
    ∃ d ≤ frame.distance+1, (receive G i b e frame s).distance = some d := by
  simp only [receive]
  split
  · exact ⟨_,le_rfl,rfl⟩
  · rename_i rejected
    have noImprovement : ¬ Better (frame.distance+1) s.distance :=
      fun better => rejected ⟨tag,lower,upper,better⟩
    cases old : s.distance with
    | none => exact (noImprovement (old ▸ trivial)).elim
    | some d =>
      rw [old] at noImprovement
      exact ⟨d,Nat.le_of_not_gt noImprovement,rfl⟩
```

#### exact_at_block_boundary

Walk witnesses give one inequality and induction on short rooted walks gives the other.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L160)

```lean
/-- If a completed block has delivered the required advertisements,
exactness through its new radius follows with no global ordering of
the receptions within the block. Earlier exact depths can stand in
for messages on edges already inside the old ball. -/
theorem exact_at_block_boundary (b : Block) (distance : Node → Option Nat)
    (sound : ∀ i d, distance i = some d → HopWalk G root i d ∧ d ≤ b.limit)
    (old : ∀ i d, i ∈ frontier G root d → d ≤ b.base → distance i = some d)
    (closed : ∀ e d, distance (G.source e) = some d → b.base ≤ d → d < b.limit →
      ∃ g ≤ d+1, distance (G.target e) = some g) :
    ∀ i d, distance i = some d ↔ d ≤ b.limit ∧ i ∈ frontier G root d := by
  classical
  have cover {i n} (walk : HopWalk G root i n) (budget : n ≤ b.limit) :
      ∃ g ≤ n, distance i = some g := by
    induction walk with
    | zero =>
      exact ⟨0,le_rfl,old root 0 ⟨.zero,fun h small => (Nat.not_lt_zero h small).elim⟩ (Nat.zero_le _)⟩
    | @extend e k walk ih =>
      obtain ⟨g,short,source⟩ := ih (by omega)
      by_cases inner : g < b.base
      · have target : HopWalk G root (G.target e) (g+1) := .extend (e := e) (sound _ _ source).1
        let witness : ∃ h, HopWalk G root (G.target e) h := ⟨g+1,target⟩
        have least := Nat.find_min' witness target
        exact ⟨Nat.find witness,by omega,
          old _ _ ⟨Nat.find_spec witness,fun h small => Nat.find_min witness small⟩ (by omega)⟩
      · have outer : b.base ≤ g := Nat.le_of_not_gt inner
        obtain ⟨d,shorter,found⟩ := closed e g source outer (by omega)
        exact ⟨d,by omega,found⟩
  intro i d
  constructor
  · intro stored
    obtain ⟨walk,bound⟩ := sound i d stored
    refine ⟨bound,walk,?_⟩
    intro h shorter path
    obtain ⟨alternative,le,other⟩ := cover path (by omega)
    have same := Option.some.inj (stored.symm.trans other)
    omega
  · rintro ⟨budget,witness,least⟩
    obtain ⟨g,le,found⟩ := cover witness budget
    have ge := Nat.le_of_not_gt (fun shorter => least g shorter (sound _ _ found).1)
    have same : g = d := Nat.le_antisymm le ge
    exact same ▸ found
```

#### fair_block_exact

All received advertisements have converged to the minimum hop count through the new radius.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkComplete.lean#L175)

```lean
/-- In a fair stop-free initialized block, every process ends with its
exact minimum-hop depth if and only if it lies within the new radius. -/
theorem fair_block_exact {root : Node}
    (fair : r.IsFairExecution (tasks G b old parents)) (live : NoStops r)
    (exactOld : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d) :
    ∃ k, WorkDrained G (r.stateAt k) ∧ (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d := by
  obtain ⟨k,drained,done⟩ := fair_work_drains fair live (fun i d h => ((exactOld i d).mp h).1)
  exact ⟨k,drained,done,drained_block_exact fair.1 live exactOld drained⟩
```

#### initial

Freeze the old labels and seed only the old frontier.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWork.lean#L21)

```lean
/-- Initialize the bounded search from an existing ball; the frontier is
the only source of initial advertisements. -/
def initial (i : Node) : WorkState Edge :=
  ⟨seed G i b ⟨old i, parents i, fun _ => []⟩, false⟩
```

#### initial_port_budget

Each old frontier port starts with at most one seed and each unknown node has at most the width in opportunities.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWork.lean#L106)

```lean
theorem initial_port_budget (i : Node) (e : Edge)
    (oldWithin : ∀ d, old i = some d → d ≤ b.base) :
    ((initial G b old parents i).search.pending e).length +
      remaining b (initial G b old parents i).search.distance ≤ b.width := by
  unfold initial seed
  split
  · rename_i frontier
    change old i = some b.base at frontier
    by_cases sends : G.source e = i ∧ b.base < b.limit
    · simp [advertise,sends,frontier,remaining]
      simp only [Block.limit] at sends
      omega
    · simp [advertise,sends,frontier,remaining]
  · cases distance : old i with
    | none => simp [remaining]
    | some d =>
      have within := oldWithin d distance
      simp [remaining]
      omega
```

#### network

Each send consumes a local queue head and each receive consumes a physical channel head.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWork.lean#L69)

```lean
noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G b old parents)
```

#### new_parent_is_shortest_at_exact_boundary

Any shorter route to the chosen parent would yield a shorter route to its child.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkParents.lean#L70)

```lean
/-- At an exact boundary the actual recorded port of a newly discovered
endpoint is a shortest-path parent, even if earlier messages chose
different parents during the block. -/
theorem new_parent_is_shortest_at_exact_boundary (run : r.IsExecution (network G b old parents))
    (live : NoStops r)
    (exactOld : ∀ i d, old i = some d → d ≤ b.base ∧ i ∈ frontier G root d)
    {k : Nat} (exactCut : ∀ i d, (node (r.stateAt k) i).search.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d)
    {i : Node} {d : Nat} (new : b.base < d)
    (stored : (node (r.stateAt k) i).search.distance = some d) :
    ∃ e p, (node (r.stateAt k) i).search.parent = some e ∧ G.target e = i ∧ p+1 = d ∧
      (node (r.stateAt k) (G.source e)).search.distance = some p := by
  obtain ⟨e,p,parent,target,length,witness⟩ := work_new_parent_witness run live exactOld k i d new stored
  obtain ⟨inside,_,least⟩ := (exactCut i d).mp stored
  have parentLayer : G.source e ∈ frontier G root p := by
    refine ⟨witness,?_⟩
    intro h shorter route
    have earlier : HopWalk G root i (h+1) := target ▸ HopWalk.extend (e := e) route
    exact least (h+1) (by omega) earlier
  exact ⟨e,p,parent,target,length,(exactCut _ _).mpr ⟨by omega,parentLayer⟩⟩
```

#### next_snapshot_after_report_and_registration

The report gives the next labels and the drained registration supplies flags for the same parent map.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSSuccessorSnapshot.lean#L44)

```lean
/-- Use an actual drained registration execution whose final parent
choices agree with the completed block. Both exactness and reciprocal
child flags are available to seed the next phase. -/
theorem next_snapshot_after_report_and_registration
    {r : Path (Control.Config Node Edge) (Control.Act Node Edge)}
    (run : r.IsExecution (Control.network G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Control.Config Node Edge}
    (report : r.events.get? n = some (.respond i (),t))
    {q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)} {registered : Edge → Bool}
    (registrations : q.IsExecution (Registration.network G parents registered))
    (initially : ∀ e, registered e = decide (parents (G.target e) = some e)) {k : Nat}
    (empty : ∀ e, (Registration.node (q.stateAt k) (G.source e)).pending e = [] ∧
    Registration.transit (q.stateAt k) e = [])
    (finalParents : ∀ i, (Registration.node (q.stateAt k) i).parent = reportParents (r.stateAt n) i) :
    (∀ j d, reportLabels (r.stateAt n) j = some d ↔ d ≤ b.limit ∧ j ∈ frontier G root d) ∧
    Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) ∧
    ∀ e, (Registration.node (q.stateAt k) (G.source e)).children e = true ↔
    reportParents (r.stateAt n) (G.target e) = some e := by
  have reportCorrect := Control.actual_report_exact_with_parents run live oldExact oldParents report
  have ready := Registration.drained_registrations_are_reciprocal registrations initially empty
  refine ⟨reportCorrect.2.1,Control.report_builds_next_parents run live oldExact oldParents report,?_⟩
  intro e
  rw [← finalParents]
  exact ready e
```

#### no_growth_covers_component

Extending a walk beyond the old radius would expose a new minimum-hop layer.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlockProgress.lean#L12)

```lean
/-- If a positive-width completed block adds no vertex, even its first
new layer is empty. Every root-reachable vertex is already in the old
ball. This conclusion does not require knowledge of the diameter. -/
theorem no_growth_covers_component (positive : 0 < b.width)
    (noNew : ∀ i d, b.base < d → d ≤ b.limit → i ∉ frontier G root d) :
    ∀ i n, HopWalk G root i n → i ∈ ball G root b.base := by
  classical
  intro i n walk
  induction walk with
  | zero => exact ⟨0,Nat.zero_le _,HopWalk.zero⟩
  | @extend e n prior ih =>
    obtain ⟨short,inside,route⟩ := ih
    have target : HopWalk G root (G.target e) (short+1) := .extend (e := e) route
    by_cases fit : short+1 ≤ b.base
    · exact ⟨short+1,fit,target⟩
    · have path : ∃ k, HopWalk G root (G.target e) k := ⟨short+1,target⟩
      have best := Nat.find_min' path target
      have minLayer : G.target e ∈ frontier G root (Nat.find path) := by
        exact ⟨Nat.find_spec path,fun _ earlier => Nat.find_min path earlier⟩
      have bounded : Nat.find path ≤ b.limit := by
        unfold Block.limit
        omega
      exact ⟨Nat.find path,Nat.le_of_not_gt (fun exceeds => noNew _ _ exceeds bounded minLayer),
        Nat.find_spec path⟩
```

#### nodes_running

Communication never changes the stopped flag.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkSteps.lean#L69)

```lean
theorem nodes_running (run : r.IsExecution (network G b old parents)) (live : NoStops r) (k : Nat) (i : Node) :
    (node (r.stateAt k) i).stopped = false := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial G b old parents i := run.1 (.inl i)
    rw [start]
    rfl
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨act,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G act = i
      · subst i
        have action := owner_step step
        cases act with
        | stop j => exact (live k j t hit).elim
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | send e m =>
          obtain ⟨_,_,_,_,post⟩ := action
          rw [post]; exact ih
        | receive e m =>
          obtain ⟨_,post⟩ := action
          rw [post,ih]
          rfl
      · rw [other_node step here]
        exact ih
```

#### old_label_preserved

Local frame operations preserve the exact old ball.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkSteps.lean#L99)

```lean
theorem old_label_preserved (run : r.IsExecution (network G b old parents))
    (i : Node) {d : Nat} (original : old i = some d) (within : d ≤ b.base) (k : Nat) :
    (node (r.stateAt k) i).search.distance = some d ∧
      (node (r.stateAt k) i).search.parent = parents i := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial G b old parents i := run.1 (.inl i)
    rw [start]
    simp [initial,seed]
    split <;> simp [original]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨act,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G act = i
      · subst i
        have action := owner_step step
        cases act with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop _ =>
          obtain ⟨_,post⟩ := action
          rw [post]; exact ih
        | send e m =>
          obtain ⟨_,_,_,_,post⟩ := action
          rw [post]; exact ih
        | receive e m =>
          obtain ⟨_,post⟩ := action
          rw [post]
          split
          · exact ih
          · rw [settled_distance_unchanged _ b e m _ ih.1 within]
            exact ih
      · rw [other_node step here]
        exact ih
```

#### receive_budget_step

The destination’s relaxation maintains its local send budget while every other endpoint remains unchanged.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkBudget.lean#L32)

```lean
theorem receive_budget_step {s t : Config Node Edge} {d : Edge} {m : Frame}
    (move : (network G b old parents).step s (.receive d m) t) (e : Edge) :
    localBudget G b t e ≤ localBudget G b s e := by
  obtain ⟨_,post⟩ := receive_step move
  by_cases here : G.target d = G.source e
  · unfold localBudget
    rw [← here,post]
    by_cases stopped : (node s (G.target d)).stopped = true
    · rw [ite_eq_left stopped]
    · rw [ite_eq_right stopped]
      exact receive_preserves_port_budget _ b d e m _
  · simp [localBudget,other_node move here]
```

#### receive_never_raises

A receive keeps the old value or installs a strictly shorter route.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L62)

```lean
theorem receive_never_raises (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) {d : Nat} (old : s.distance = some d) :
    ∃ d' ≤ d, (receive G i b e frame s).distance = some d' := by
  simp only [receive]
  split
  · rename_i accepted
    have better := accepted.2.2.2
    rw [old] at better
    exact ⟨_,Nat.le_of_lt better,rfl⟩
  · exact ⟨d,le_rfl,old⟩
```

#### receive_preserves_port_budget

A receive that appends one target frame spends one unit of remaining opportunity.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L139)

```lean
/-- Waiting frames and future improvement opportunities are charged
to the same budget on each local port. A receive can append one frame
only when it consumes an opportunity. -/
theorem receive_preserves_port_budget (i : Node) (b : Block) (incoming port : Edge)
    (frame : Frame) (s : Local Edge) :
    ((receive G i b incoming frame s).pending port).length +
      remaining b (receive G i b incoming frame s).distance ≤
      (s.pending port).length + remaining b s.distance := by
  simp only [receive]
  split
  · rename_i accepted
    have spent := accepted_search_spends_opportunity b frame s.distance
      accepted.2.1 accepted.2.2.1 accepted.2.2.2
    simp only [advertise]
    split
    · simp only [List.length_append, List.length_singleton]
      omega
    · omega
  · exact le_rfl
```

#### receive_preserves_walks

An accepted label has the sender’s witnessed length plus the actual incoming edge.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L89)

```lean
theorem receive_preserves_walks (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) (source : HopWalk G root (G.source e) frame.distance)
    (old : ∀ d, s.distance = some d → HopWalk G root (G.target e) d ∧ d ≤ b.limit) :
    ∀ d, (receive G (G.target e) b e frame s).distance = some d →
      HopWalk G root (G.target e) d ∧ d ≤ b.limit := by
  intro d stored
  simp only [receive] at stored
  split at stored
  · rename_i accepted
    have length : frame.distance+1 = d := Option.some.inj stored
    rw [← length]
    exact ⟨.extend (e := e) source,accepted.2.2.1⟩
  · exact old d stored
```

#### registration_inputs_from_actual_prefix

Each real correction is replayed at its acting endpoint as a local registration choice.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSRegistrationBridge.lean#L25)

```lean
/-- Replay the parent changes of a real search prefix as actual local
registration choices. At each change the acting process chooses its
new incoming port. The registration sender can defer its FIFO sends
until after this finite prefix. -/
theorem registration_inputs_from_actual_prefix
    (run : r.IsExecution (Control.network G root b old parents)) (registered : Edge → Bool) (n : Nat) :
    ∃ q labels, Execution (Registration.network G parents registered)
      (Registration.startConfig G parents registered) labels q ∧
      ∀ i, (Registration.node q i).parent = reportParents (r.stateAt n) i := by
  induction n with
  | zero =>
    refine ⟨Registration.startConfig G parents registered,[],.nil _,?_⟩
    intro i
    have init : Control.node (r.stateAt 0) i = Control.makeInitial old parents i := run.1 (.inl i)
    unfold reportParents
    rw [init]
    rfl
  | succ n ih =>
    obtain ⟨q,labels,placed,recorded⟩ := ih
    cases hit : r.events.get? n with
    | none =>
      exact ⟨q,labels,placed,fun i => by simpa [Path.stateAt,hit] using recorded i⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      let i := Control.actor G a
      by_cases correction : reportParents t i ≠ reportParents (r.stateAt n) i
      · obtain ⟨e,_,_,target,parent⟩ := Control.actual_parent_correction step correction
        let next := Registration.chooseState G q i (some e)
        have choice : (Registration.network G parents registered).step q (.invoke i (some e)) next :=
          Registration.actual_choice_step q i (some e)
        refine ⟨next,labels++[.invoke i (some e)],placed.snoc choice,?_⟩
        intro j
        by_cases here : j = i
        · subst j
          change (if i = i then Registration.changeParent G i (some e) (Registration.node q i)
            else Registration.node q i).parent = reportParents t i
          rw [ite_eq_left rfl,parent]
          exact Registration.selected_parent i (some e) (Registration.node q i)
            (fun different equality => (Option.some.inj equality) ▸ target)
        · have stable := Control.other_endpoint step (Ne.symm here)
          change (if j = i then Registration.changeParent G j (some e) (Registration.node q j)
            else Registration.node q j).parent = reportParents t j
          rw [ite_eq_right here]
          simpa [reportParents,stable] using recorded j
      · refine ⟨q,labels,placed,?_⟩
        intro j
        by_cases here : j = i
        · subst j
          exact (recorded i).trans (Classical.byContradiction correction).symm
        · have stable := Control.other_endpoint step (Ne.symm here)
          simpa [reportParents,stable] using recorded j
```

#### settled_distance_unchanged

Any accepted candidate lies beyond the old radius.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L103)

```lean
theorem settled_distance_unchanged (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) {d : Nat} (old : s.distance = some d) (settled : d ≤ b.base) :
    receive G i b e frame s = s := by
  apply ite_eq_right
  intro accepted
  have strictlyBetter := accepted.2.2.2
  rw [old] at strictlyBetter
  exact Nat.not_lt_of_ge (settled.trans accepted.2.1.le)
    strictlyBetter
```

#### stale_search_ignored

The receiver checks the tag before changing state.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSBlock.lean#L113)

```lean
theorem stale_search_ignored (i : Node) (b : Block) (e : Edge) (frame : Frame)
    (s : Local Edge) (stale : frame.base ≠ b.base) :
    receive G i b e frame s = s :=
  ite_eq_right (fun accepts => stale accepts.1)
```

#### work_eventually_stops_moving

Finite port count and a uniform per-port event bound exhaust every port.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkBudget.lean#L170)

```lean
/-- Finitely many actual sends and receives are possible even before
weak fairness is used to show that the endpoint and channel queues drain. -/
theorem work_eventually_stops_moving (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, ∀ k ≥ cut, r.events.get? k = none := by
  classical
  have stable (e : Edge) : ∃ cut, ∀ k ≥ cut, (r.events.get? k).map (fun event => trafficPort event.1) ≠
      some (some e) := by
    let seen := trafficOn r e
    let reached (n : Nat) := ∃ k, seen k = n
    have fits (k : Nat) : seen k ≤ 2*b.width := by
      have cap := (work_port_cost run live oldWithin e k).2
      dsimp [seen]
      omega
    obtain ⟨cut,top⟩ := Nat.findGreatest_spec (P := reached) (fits 0) ⟨0,rfl⟩
    refine ⟨cut,?_⟩
    intro k later active
    cases hit : r.events.get? k with
    | none => simp [hit] at active
    | some event =>
      have onPort : trafficPort event.1 = some e := by simpa [hit] using active
      have advances : seen (k+1) = seen k+1 := by simp [seen,trafficOn,Word.rank,hit,onPort]
      have mono : seen cut ≤ seen k := Word.rank_mono _ later
      have peak : seen (k+1) ≤ seen cut := by
        rw [top]
        exact Nat.le_findGreatest (P := reached) (fits (k+1)) ⟨_,rfl⟩
      omega
  choose cut exhausted using stable
  refine ⟨Finset.univ.sup cut,?_⟩
  intro k later
  cases hit : r.events.get? k with
  | none => rfl
  | some event =>
    obtain ⟨a,t⟩ := event
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop i => exact (live k i t hit).elim
    | send e m | receive e m =>
      have byCut : cut e ≤ k := (Finset.le_sup (f := cut) (Finset.mem_univ e)).trans later
      exact (exhausted e k byCut (by simp [hit,trafficPort])).elim
```

#### work_new_parent_witness

The sender’s advertised walk has one hop fewer than the stored value.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkParents.lean#L14)

```lean
/-- Each newly installed parent still identifies an incoming port whose
sender advertised a rooted walk one hop shorter than the stored label. -/
theorem work_new_parent_witness (run : r.IsExecution (network G b old parents))
    (live : NoStops r)
    (exactOld : ∀ i d, old i = some d → d ≤ b.base ∧ i ∈ frontier G root d)
    (k : Nat) (i : Node) (d : Nat) (new : b.base < d)
    (stored : (node (r.stateAt k) i).search.distance = some d) :
    ∃ e p, (node (r.stateAt k) i).search.parent = some e ∧
      G.target e = i ∧ p+1 = d ∧ HopWalk G root (G.source e) p := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial G b old parents i := run.1 (.inl i)
    rw [start] at stored
    simp only [initial,seed] at stored
    have prior : old i = some d := by split at stored <;> exact stored
    exact (Nat.not_lt_of_ge (exactOld i d prior).1 new).elim
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have before : (node (r.stateAt (k+1)) i) = node (r.stateAt k) i := by simp [Path.stateAt,hit]
      rw [before] at stored ⊢
      exact ih stored
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit] at stored ⊢
      by_cases here : owner G a = i
      · subst i
        cases a with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop j => exact (live k j t hit).elim
        | send e m =>
          obtain ⟨_,_,_,_,post⟩ := owner_step step
          rw [post] at stored ⊢
          exact ih stored
        | receive e m =>
          obtain ⟨_,post⟩ := receive_step step
          have active := nodes_running run live k (G.target e)
          simp only [active,Bool.false_eq_true,ite_false] at post
          change (node t (G.target e)).search.distance = some d at stored
          change ∃ edge p, (node t (G.target e)).search.parent = some edge ∧
            G.target edge = G.target e ∧ p+1 = d ∧ HopWalk G root (G.source edge) p
          rw [post] at stored ⊢
          simp only [receive] at stored ⊢
          by_cases fit : m.base = b.base ∧ b.base < m.distance+1 ∧ m.distance+1 ≤ b.limit ∧
              Better (m.distance+1) (node (r.stateAt k) (G.target e)).search.distance
          · simp only [ite_eq_left fit] at stored ⊢
            have oldFrame : m ∈ transit (r.stateAt k) e := by
              rw [received_removes step]; simp
            have valid := (work_sound_at run exactOld k).2.2 e m oldFrame
            exact ⟨e,m.distance,rfl,rfl,Option.some.inj stored,valid.2.2.2⟩
          · simp only [ite_eq_right fit] at stored ⊢
            exact ih stored
      · rw [other_node step here] at stored ⊢
        exact ih stored
```

#### work_total_sends_eq_ports

Every actual send belongs to exactly one port.

[Lean source](../DistributedAlgorithms/IOA/AsyncHybridBFSWorkBudget.lean#L127)

```lean
theorem work_total_sends_eq_ports (k : Nat) :
    PointToPoint.sendCount r k = ∑ e : Edge, sendsOn r e k := by
  induction k with
  | zero => simp [PointToPoint.sendCount,Word.count,sendsOn,Word.rank]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      simpa [PointToPoint.sendCount,Word.count_succ,sendsOn,Word.rank,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | send d m =>
        have one : (∑ e : Edge, if d = e then (1 : Nat) else 0) = 1 := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro e _ off
            simp [Ne.symm off]
          · simp
        calc
          PointToPoint.sendCount r (k+1) =
              (∑ e : Edge, sendsOn r e k) + (∑ e : Edge, if d = e then 1 else 0) := by
            rw [PointToPoint.sendCount_at_send hit,ih,one]
          _ = ∑ e : Edge, sendsOn r e (k+1) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro e _
            simp [sendsOn,Word.rank,hit]
      | receive | stop | invoke | internal | respond =>
        simpa [PointToPoint.sendCount,Word.count_succ,sendsOn,Word.rank,hit] using ih
```

#### PendingDeliveryCap

The service interval starts at a boundary with the frame still in the local queue.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontierClock.lean#L15)

```lean
/-- An explicit end-to-end service cap for frames already present in local
pending queues. This includes local sending and physical delivery. -/
def PendingDeliveryCap (G : Wiring Node Edge) (r : Path (Config Node Edge) (Act Node Edge))
    (time : Nat → ℝ≥0) (d : ℝ≥0) : Prop :=
  ∀ e a m, m ∈ (node (r.stateAt a) (G.source e)).pending e →
    ∃ j ≥ a, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time a+d
```

#### WireDeliveryCap

A sent frame has a matching FIFO delivery within the specified wire interval.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSLocalClock.lean#L89)

```lean
/-- The simplified per-frame delivery hypothesis bounds the time between
an actual send and the matching physical delivery. It models the lecture's
congestion-free transmission assumption explicitly. -/
def WireDeliveryCap (r : Path (Config Node Edge) (Act Node Edge))
    (time : Nat → ℝ≥0) (d : ℝ≥0) : Prop :=
  ∀ e i m s, r.events.get? i = some (.send e m,s) →
    ∃ j > i, ∃ t, r.events.get? j = some (.receive e m,t) ∧
      (PointToPoint.linkReceived r e j).length = (PointToPoint.linkSent r e i).length ∧
      time (j+1) ≤ time (i+1)+d
```

#### a_known_child_completed

An interior node cannot close before its already registered child.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTreeBarrier.lean#L33)

```lean
/-- From a phase boundary preceding every activation, completion of a parent
certifies an earlier completion at each previously registered child within
the phase's depth. -/
theorem a_known_child_completed (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} {p c : Node}
    (before : stamp (node (r.stateAt a) p) ≤ h)
    (closed : CompletedAt r p h b)
    (child : KnownChild (G := G) (r.stateAt a) h p c) :
    ∃ k < b, CompletedAt r c h k := by
  obtain ⟨e,depth,source,target,registered,childDepth,inRange⟩ := child
  obtain ⟨_,parentPort⟩ := registered_child_has_parent run live a p e registered
  obtain ⟨_,parentDepth,parentValue,childValue⟩ := actual_parent_depth run a parentPort
  have below : parentDepth < h := by
    rw [target,childDepth] at childValue
    have eq := Option.some.inj childValue
    omega
  obtain ⟨active,finish,closure⟩ := closed
  obtain ⟨j,early,_,_,_,entry,_⟩ := active_has_activation run active
  have after : a ≤ j := activation_after_boundary run before entry
  rw [source] at parentValue
  have now : (node (r.stateAt j) p).depth = some parentDepth :=
    depth_persists run after parentValue
  have interior : (node (r.stateAt j) p).depth ≠ some h := by
    rw [now]
    exact fun equal => below.ne (Option.some.inj equal)
  have childStill := child_registration_persists run after registered
  obtain ⟨k,returned,u,completion,phase,_⟩ := interior_children_completed run early
    entry interior closure active ⟨source,childStill⟩
  rw [target] at completion phase
  exact ⟨k,returned,phase,u,completion⟩
```

#### active_between

Monotone phase stamps make reentry into the same active phase impossible after it closes.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClock.lean#L175)

```lean
/-- Reaching the same active phase at two boundaries certifies it stayed
active throughout. A new activation would have advanced the phase stamp. -/
theorem active_between (run : r.IsExecution (network G root)) {a b : Nat} {i : Node} {h : Nat}
    (first : (node (r.stateAt a) i).mode = .active h)
    (last : (node (r.stateAt b) i).mode = .active h)
    {k : Nat} (lo : a ≤ k) (hi : k ≤ b) :
    (node (r.stateAt k) i).mode = .active h := by
  have fixed (j : Nat) (after : a ≤ j) (before : j ≤ b) :
      stamp (node (r.stateAt j) i) = h+1 := by
    have lower : stamp (node (r.stateAt a) i) ≤ stamp (node (r.stateAt j) i) :=
      actual_stamp_mono run i after
    have upper : stamp (node (r.stateAt j) i) ≤ stamp (node (r.stateAt b) i) :=
      actual_stamp_mono run i before
    rw [active_stamp run first] at lower
    rw [active_stamp run last] at upper
    exact Nat.le_antisymm upper lower
  have backward (j : Nat) (after : a ≤ j) (later : j+1 ≤ b)
      (next : (node (r.stateAt (j+1)) i).mode = .active h) :
      (node (r.stateAt j) i).mode = .active h := by
    have same : stamp (node (r.stateAt j) i) = stamp (node (r.stateAt (j+1)) i) :=
      (fixed j after (by omega)).trans (fixed (j+1) (by omega) later).symm
    exact (actual_clock_step run j i (actual_clock_ok run j i)).2.2.1 h next same
  have go (n : Nat) : ∀ j, a ≤ j → j+n = b → (node (r.stateAt j) i).mode = .active h := by
    induction n with
    | zero =>
      intro j _ eq
      have same : j = b := by omega
      exact same ▸ last
    | succ n ih =>
      intro j after eq
      exact backward j after (by omega) (ih (j+1) (by omega) (by omega))
  exact go (b-k) k lo (by omega)
```

#### active_completes_by

With an empty waiting set, the real local complete command occurs by its deadline.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSCommandClock.lean#L58)

```lean
/-- After all local waits clear, the actual completion occurs within its
local command-task deadline. The proof preserves the matching active tag. -/
theorem active_completes_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (i : Node)
    {a h : Nat} {ell : Duration} (cap : bound (clockCommandTask G root i .complete) = some ell)
    (active : (node (r.stateAt a) i).mode = .active h) (ready : localDone G i (node (r.stateAt a) i)) :
    ∃ j ≥ a, CompletedAt r i h j ∧ time (j+1) ≤ time a+ell.val := by
  obtain ⟨j,later,⟨label,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (complete_enabled run live active ready)
  have noClose {k : Nat} (lo : a ≤ k) (hi : k < j) : ¬ CompletedAt r i h k := by
    rintro ⟨_,u,event⟩
    exact first k lo hi ⟨_,u,event,Or.inl ((clock_command_member i .complete _).mpr rfl)⟩
  have still := active_stays_until_completion run later active (fun k lo hi => noClose lo hi)
  have actual : label = .internal i .complete := by
    rcases closed with occurred | disabled
    · exact (clock_command_member i .complete label).mp occurred
    · by_contra other
      have preserved := active_stays_until_completion run (later.trans (Nat.le_succ j)) active (by
        intro k lo hi completed
        by_cases eq : k = j
        · subst k
          obtain ⟨_,u,occurs⟩ := completed
          exact other (congrArg Prod.fst (Option.some.inj (hit.symm.trans occurs)))
        · exact noClose lo (by omega) completed)
      have readyPost : localDone G i (node (r.stateAt (j+1)) i) := fun e owns =>
        ⟨preserved.2 .search e (ready e owns).1,preserved.2 .child e (ready e owns).2⟩
      have enabled := complete_enabled run live preserved.1 readyPost
      rw [Path.poststate hit] at enabled
      exact disabled enabled
  exact ⟨j,later,⟨still.1,t,actual ▸ hit⟩,due⟩
```

#### active_completion_of_clear_waits

A ready process retains readiness and its completion task is weakly fair.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSWaitProgress.lean#L152)

```lean
/-- Under weak fairness, an active phase whose waits eventually clear will
have an actual completion. The liveness premise is a proof obligation on the
particular started phase, not an assumption of global quiescence. -/
theorem active_completion_of_clear_waits
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {i : Node} (active : (node (r.stateAt a) i).mode = .active h)
    (clear : (∀ k ≥ a, ¬ CompletedAt r i h k) →
      ∃ b ≥ a, localDone G i (node (r.stateAt b) i)) :
    ∃ k ≥ a, CompletedAt r i h k := by
  by_contra! absent
  obtain ⟨b,after,ready⟩ := clear absent
  have staysAtB := (active_stays_until_completion fair.1 after active
    (fun k lo _ => absent k lo)).1
  rcases fair.2 (completeTask G root i) with acts | off
  · obtain ⟨k,lo,label,t,hit,member⟩ := acts b
    change taskOf G i label = some (.inr (.inl .complete)) at member
    have eq : label = .internal i .complete := by
      cases label with
      | invoke _ x => exact x.elim
      | internal j cmd => by_cases here : j = i <;> simp_all [taskOf]
      | send e m => by_cases here : G.source e = i <;> simp_all [taskOf]
      | respond j x => by_cases here : j = i <;> simp_all [taskOf]
      | stop | receive => simp [taskOf] at member
    have stays := active_stays_until_completion fair.1 lo staysAtB (fun j pos _ => absent j (after.trans pos))
    exact absent k (after.trans lo) ⟨stays.1,t,eq ▸ hit⟩
  · obtain ⟨k,lo,disabled⟩ := off b
    have stays := active_stays_until_completion fair.1 lo staysAtB (fun j pos _ => absent j (after.trans pos))
    have readyAtK : localDone G i (node (r.stateAt k) i) := fun e owns =>
      ⟨stays.2 .search e (ready e owns).1,stays.2 .child e (ready e owns).2⟩
    exact disabled (complete_enabled fair.1 live stays.1 readyAtK)
```

#### active_found_has_discovery

Each positive return leads to an earlier local flag, until a search discovers a vertex.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSDiscoveryFlag.lean#L164)

```lean
/-- A set flag in an active phase has an actual search discovery as cause.
Following positive child returns strictly decreases the event index. -/
theorem active_found_has_discovery (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} {i : Node}
    (active : (node (r.stateAt b) i).mode = .active h)
    (found : (node (r.stateAt b) i).found = true) :
    ∃ j < b, ∃ e t, r.events.get? j = some (.receive e (.search h),t) ∧
      (node (r.stateAt j) (G.target e)).depth = none := by
  induction b using Nat.strong_induction_on generalizing i with
  | ind b ih =>
    obtain ⟨a,earlier,_,_,_,entry,_⟩ := active_has_activation run active
    have first : (node (r.stateAt (a+1)) i).mode = .active h := by
      rw [entry]
      unfold startLayer
      split <;> rfl
    have reset : (node (r.stateAt (a+1)) i).found = false := by
      rw [entry]
      unfold startLayer
      split <;> rfl
    obtain ⟨k,_,before,event,t,hit,positive⟩ :=
      flag_has_earlier_positive run live earlier
        (fun _ lo hi => active_between run first active lo hi) reset found
    obtain ⟨e,kind,rfl⟩ := positive_reply_shape positive
    obtain ⟨j,l,gen,sent,a,u,_,produced,_,origin⟩ := received_reply_origin run kind hit
    have lower := gen.trans (sent.trans before)
    cases kind with
    | search =>
      obtain ⟨rfl,unseen⟩ := origin
      exact ⟨j,lower,G.reverse e,u,produced,(G.target_reverse e).symm ▸ unseen.mp rfl⟩
    | child =>
      obtain ⟨_,active,_,found,_⟩ := origin
      obtain ⟨k,early,e,t,discovery,unseen⟩ := ih j lower active found.symm
      exact ⟨k,early.trans lower,e,t,discovery,unseen⟩
```

#### active_has_activation

An active state traces to a root begin or a fresh announcement from the stored parent.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSActivation.lean#L76)

```lean
/-- An active local phase has an actual prior triggering event and the
state at entry is the transition's own startLayer state. -/
theorem active_has_activation (run : r.IsExecution (network G root))
    {b : Nat} {i : Node} {h : Nat} (active : (node (r.stateAt b) i).mode = .active h) :
    ∃ j < b, ∃ a t, r.events.get? j = some (a,t) ∧
      node (r.stateAt (j+1)) i = startLayer G i h (node (r.stateAt j) i) ∧
      PhaseTrigger (root := root) i h (node (r.stateAt j) i) a := by
  induction b with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init] at active
    by_cases same : i = root <;> simp [start,same] at active
  | succ b ih =>
    by_cases prior : (node (r.stateAt b) i).mode = .active h
    · obtain ⟨j,before,a,t,hit,started,trigger⟩ := ih prior
      exact ⟨j,before.trans (Nat.lt_succ_self _),a,t,hit,started,trigger⟩
    · cases hit : r.events.get? b with
      | none => exfalso; apply prior; simpa [Path.stateAt,hit] using active
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at active
        by_cases here : actor G a = i
        · subst i
          obtain ⟨began,trigger⟩ := local_activation (actor_step move) prior active
          exact ⟨b,Nat.lt_succ_self _,a,t,hit,(congrArg (fun s => node s (actor G a)) (Path.poststate hit)).trans began,trigger⟩
        · rw [other_endpoint move here] at active
          exact (prior active).elim
```

#### active_phase_started_at_root

An announcement traces back to a strictly earlier activation at its source.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseOrigin.lean#L172)

```lean
/-- Every actual activation of phase h can be traced back to the root's
actual begin event for h, through strictly earlier activation boundaries. -/
theorem active_phase_started_at_root (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} {h : Nat} (active : (node (r.stateAt k) i).mode = .active h) :
    ∃ b < k, ∃ t, r.events.get? b = some (.internal root .begin,t) ∧
      node (r.stateAt (b+1)) root = startLayer G root h (node (r.stateAt b) root) := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    obtain ⟨j,before,a,t,hit,entry,trigger⟩ := active_has_activation run active
    rcases trigger with ⟨rfl,rfl⟩ | ⟨d,rfl,_⟩
    · exact ⟨j,before,t,hit,entry⟩
    · obtain ⟨earlier,strict,parent⟩ := probe_received_has_active_source .phase run hit
      obtain ⟨b,low,u,began,start⟩ := ih earlier (strict.trans before) parent
      exact ⟨b,low.trans (strict.trans before),u,began,start⟩
```

#### active_stays_until_completion

The phase remains active and its cleared waits stay clear until an actual close.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSWaitProgress.lean#L72)

```lean
/-- Without a completion in its current phase, the node stays active and
any wait that was cleared stays clear. -/
theorem active_stays_until_completion (run : r.IsExecution (network G root))
    {a b h : Nat} {i : Node} (span : a ≤ b)
    (active : (node (r.stateAt a) i).mode = .active h)
    (noClose : ∀ k, a ≤ k → k < b → ¬ CompletedAt r i h k) :
    (node (r.stateAt b) i).mode = .active h ∧
      ∀ kind e, waiting kind (node (r.stateAt a) i) e = false → waiting kind (node (r.stateAt b) i) e = false := by
  induction span with
  | refl => exact ⟨active,fun kind _ prior => by cases kind <;> exact prior⟩
  | @step k span ih =>
    obtain ⟨prior,cleared⟩ := ih (fun j lo hi => noClose j lo (hi.trans (Nat.lt_succ_self _)))
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using And.intro prior cleared
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        have change := active_step_until_close (actor_step move) prior
          (fun eq => noClose k span (Nat.lt_succ_self k) ⟨prior,t,eq ▸ hit⟩)
        exact ⟨change.1,fun kind e old => change.2 kind e (cleared kind e old)⟩
      · rw [other_endpoint move here]
        exact ⟨prior,cleared⟩
```

#### actual_parent_depth

The installed port leads from a node whose stored depth is exactly one less.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSHistory.lean#L330)

```lean
/-- Every installed parent points at the endpoint that sent the discovery
search. Its current depth is exactly one less than the discovered depth. -/
theorem actual_parent_depth (run : r.IsExecution (network G root)) (k : Nat)
    {i : Node} {e : Edge} (parent : (node (r.stateAt k) i).parent = some e) :
    G.target e = i ∧ ∃ h, (node (r.stateAt k) (G.source e)).depth = some h ∧
      (node (r.stateAt k) i).depth = some (h+1) := by
  induction k generalizing i e with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init] at parent
    cases parent
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih (by simpa [Path.stateAt,hit] using parent)
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      have childPost : r.stateAt (k+1) = t := Path.poststate hit
      have liftOld (oldParent : (node (r.stateAt k) i).parent = some e) :
          G.target e = i ∧ ∃ h, (node (r.stateAt (k+1)) (G.source e)).depth = some h ∧
            (node (r.stateAt (k+1)) i).depth = some (h+1) := by
        obtain ⟨target,h,sourceDepth,childDepth⟩ := ih oldParent
        exact ⟨target,h,depth_persists run (Nat.le_succ k) sourceDepth,
          depth_persists run (Nat.le_succ k) childDepth⟩
      rw [childPost] at parent
      by_cases here : actor G a = i
      · subst i
        rcases local_memory_change (actor_step step) with unchanged | ⟨port,h,rfl,target,_,child,installed⟩
        · exact liftOld ((congrArg Prod.snd unchanged).symm.trans parent)
        · have same := Option.some.inj (installed.symm.trans parent)
          subst e
          have auth := actual_search_source_depth run hit
          exact ⟨target,h,depth_persists run (Nat.le_succ k) auth,childPost.symm ▸ child⟩
      · exact liftOld (by rwa [other_endpoint step here] at parent)
```

#### actual_probe_budget

Queued copies plus actual sends fit in the credit installed at phase entry.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSProbeBudget.lean#L185)

```lean
theorem actual_probe_budget (run : r.IsExecution (network G root))
    (kind : ProbeKind) (h : Nat) (e : Edge) (k : Nat) :
    probeCount kind h e (node (r.stateAt k) (G.source e)) + probeSpent kind h e r k ≤
      probeCredit h (node (r.stateAt k) (G.source e)) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    simp [init,start,probeCount,probeSpent]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      simpa [same,probeSpent,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      simp only [probeSpent,hit]
      by_cases actorIsSource : actor G a = G.source e
      · have localMove := actor_step move
        rw [actorIsSource] at localMove
        have step := local_probe_budget kind h e (actual_clock_ok run k (G.source e)) localMove
        omega
      · have notSpent : probeSend kind h e a = 0 := by
          cases a <;> simp [probeSend]
          case send d m =>
            intro same
            exact (actorIsSource (congrArg G.source same)).elim
        rw [other_endpoint move actorIsSource,notSpent,Nat.add_zero]
        exact ih
```

#### actual_search_source_depth

The matching earlier send carried the source depth, and that recorded depth persists.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSHistory.lean#L280)

```lean
/-- A delivered search carries the depth of its source, both when it was
sent and at the delivery boundary. -/
theorem actual_search_source_depth (run : r.IsExecution (network G root))
    {k : Nat} {e : Edge} {h : Nat} {t : Config Node Edge}
    (hit : r.events.get? k = some (.receive e (.search h),t)) :
    (node (r.stateAt k) (G.source e)).depth = some h := by
  obtain ⟨j,earlier,u,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root) r e run hit
  obtain ⟨_,_,tail,prior,_⟩ := actor_step (run.2 _ _ _ sent)
  change (node (r.stateAt j) (G.source e)).pending e = .search h :: tail at prior
  have queued : Frame.search h ∈ (node (r.stateAt j) (G.source e)).pending e := by
    rw [prior]
    exact List.mem_cons_self
  exact depth_persists run earlier.le (actual_pending_search run j (G.source e) e h queued)
```

#### advance_eq_ball

The radius-h ball plus the neighbors of the exact frontier gives the radius-(h+1) ball.

[Lean source](../DistributedAlgorithms/IOA/LayeredBFSReference.lean#L39)

```lean
/-- A single complete frontier expansion gives exactly the next bounded
hop ball. An edge from a strictly earlier layer cannot discover a new
vertex this time, since its target already has a short enough walk. -/
theorem advance_eq_ball (depth : Nat) : advance G root depth = ball G root (depth+1) := by
  classical
  ext i
  constructor
  · rintro (known | ⟨e,source,eq⟩)
    · exact ball_mono G root known (Nat.le_succ depth)
    · subst i
      exact ⟨depth+1,le_rfl,.extend (e := e) source.1⟩
  · rintro ⟨h,bound,walk⟩
    by_cases early : h ≤ depth
    · exact Or.inl ⟨h,early,walk⟩
    · have last : h = depth+1 := by omega
      subst h
      cases walk with
      | extend previous =>
        rename_i e
        by_cases older : ∃ h < depth, HopWalk G root (G.source e) h
        · obtain ⟨h,lt,prior⟩ := older
          exact Or.inl ⟨h+1,by omega,.extend (e := e) prior⟩
        · exact Or.inr ⟨e,⟨previous,fun h lt hw => older ⟨h,lt,hw⟩⟩,rfl⟩
```

#### answer_send_count_le_one

The paired port supplies at most one search receipt to fund an answer.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSAnswerCost.lean#L135)

```lean
theorem answer_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (sentOn e isAnswer) k ≤ 1 := by
  have accounted := answer_credit_balance run e k
  have unique := search_receive_count_le_one run (G.reverse e) k
  omega
```

#### begun_root_phase_completes_by

Descend through phase announcements and collect returns along the actual registered tree.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClockBound.lean#L26)

```lean
/-- A begun root phase finishes within one search/reply or broadcast/return
budget per level. The proof times actual FIFO events and commands. -/
theorem begun_root_phase_completes_by
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    {a h : Nat} {t : Config Node Edge}
    (begin : r.events.get? a = some (.internal root .begin,t))
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b > a, CompletedAt r root h b ∧
      time (b+1) ≤ time (a+1)+roundDuration h delta ell.val := by
  obtain ⟨_,_,_,g,tag,post⟩ := actor_step (run.2 _ _ _ begin)
  change (node (r.stateAt a) root).mode = .advance g at tag
  change node t root = startLayer G root g (node (r.stateAt a) root) at post
  rw [ready] at tag
  cases tag
  have rootEntry : node (r.stateAt (a+1)) root = startLayer G root h (node (r.stateAt a) root) :=
    (congrArg (fun s => node s root) (Path.poststate begin)).trans post
  have first : (node (r.stateAt (a+1)) root).mode = .active h := by
    rw [rootEntry]
    unfold startLayer
    split <;> rfl
  let deadline := time (a+1)+roundDuration h delta ell.val
  by_contra! absent
  have rootActive {j : Nat} (later : a+1 ≤ j) (due : time j ≤ deadline) :
      (node (r.stateAt j) root).mode = .active h := by
    apply (active_stays_until_completion run later first ?_).1
    intro b lo hi completed
    exact (not_lt_of_ge ((clock.mono hi).trans due)) (absent b lo completed)
  have snapshot := (every_root_advance_invariant run live ready).1
  have visit (rank : Nat) :
      ∀ {q d : Nat} {i : Node} {s : Local Edge},
        h-d = rank → a+1 ≤ q → d ≤ h → s.depth = some d →
        node (r.stateAt q) i = startLayer G i h s →
        time q + roundDuration rank delta ell.val ≤ deadline →
        ∃ b ≥ q, CompletedAt r i h b ∧ time (b+1) ≤ time q+roundDuration rank delta ell.val := by
    induction rank using Nat.strong_induction_on with
    | ind rank ih =>
      intro q d i s exactly after within depth entry boundNode
      by_cases frontier : d = h
      · subst d
        have zero : rank = 0 := by simpa using exactly.symm
        subst rank
        obtain ⟨b,later,complete,due⟩ :=
          frontier_completes_by_of_pending_cap run live clock delivery (completeCap i) entry depth
        exact ⟨b,later,complete,by simpa [roundDuration,add_assoc] using due⟩
      · have interior : s.depth ≠ some h := by simp [depth,frontier]
        let limit := time q + delta + roundDuration (h-(d+1)) delta ell.val
        have descend : h-(d+1)+1 = rank := by omega
        have parentsBudget : limit+delta+ell.val = time q+roundDuration rank delta ell.val := by
          rw [← descend,roundDuration_succ]
          simp [limit,add_assoc]
        have onTime : time q ≤ limit := by
          unfold limit
          exact (le_self_add ..).trans (le_self_add ..)
        have childDue : ∀ e, childPort G i s e →
            ∃ b ≥ q, CompletedAt r (G.target e) h b ∧
              (node (r.stateAt b) (G.target e)).parent = some e ∧ G.target e ≠ root ∧
              time (b+1) ≤ limit := by
          intro e child
          have reg : (node (r.stateAt q) i).children e = true := by
            rw [entry]; simp [startLayer,interior,child.2]
          obtain ⟨source,parent⟩ := registered_child_has_parent run live q i e reg
          obtain ⟨_,g,sourceD,childD⟩ := actual_parent_depth run q parent
          have current : (node (r.stateAt q) i).depth = some d := by
            rw [entry]; simp [startLayer,depth,frontier]
          rw [source,current] at sourceD
          have same : d = g := Option.some.inj sourceD
          subst g
          have childWithin : d+1 ≤ h := by omega
          have nonroot : G.target e ≠ root := by
            intro atRoot
            rw [atRoot,root_depth_zero run q] at childD
            cases childD
          have initial : a ≤ q := (Nat.le_succ a).trans after
          have oldDepth := exact_snapshot_already_contains run initial snapshot childD childWithin
          have oldParent := (known_parent_constant run initial oldDepth).symm.trans parent
          have queued : Frame.phase h ∈ (node (r.stateAt q) (G.source e)).pending e := by
            rw [source,entry]; simp [startLayer,interior,child]
          obtain ⟨j,ordered,u,delivered,deliveryDue⟩ := delivery e q _ queued
          have childBudget : time (j+1)+roundDuration (h-(d+1)) delta ell.val ≤ limit :=
            add_le_add deliveryDue le_rfl
          have limitBound : limit ≤ deadline := by
            exact (le_self_add ..).trans ((le_self_add ..).trans (parentsBudget ▸ boundNode))
          have atDelivery : time j ≤ deadline :=
            (clock.mono (Nat.le_succ j)).trans (deliveryDue.trans ((le_self_add ..).trans limitBound))
          have childEntry := started_root_phase_admits_child run live (initial.trans ordered)
            ready (rootActive (after.trans ordered) atDelivery) nonroot oldDepth childWithin oldParent delivered
          have depthAtDelivery := depth_persists run ordered childD
          have decreasing : h-(d+1) < rank := by omega
          obtain ⟨b,afterEntry,completed,byChild⟩ := ih (h-(d+1)) decreasing rfl
            (after.trans (ordered.trans (Nat.le_succ j))) childWithin depthAtDelivery childEntry
            (childBudget.trans limitBound)
          have late : q ≤ b := ordered.trans ((Nat.le_succ j).trans afterEntry)
          exact ⟨b,late,completed,parent_persists run late parent,nonroot,byChild.trans childBudget⟩
        obtain ⟨b,later,complete,due⟩ := interior_completes_by_of_child_completions
          run live clock delivery (completeCap i) entry interior onTime childDue
        exact ⟨b,later,complete,by rwa [parentsBudget] at due⟩
  obtain ⟨b,later,completed,due⟩ :=
    visit h (by simp) le_rfl (Nat.zero_le h) (root_depth_zero run a) rootEntry le_rfl
  exact (not_lt_of_ge due) (absent b later completed)
```

#### bounded_tag_partition

An actual tagged send within the bound contributes once to its corresponding phase bucket.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L25)

```lean
private theorem bounded_tag_partition (number : Frame → Option Nat) (H : Nat) (e : Edge)
    (k : Nat)
    (bounded : ∀ j < k, ∀ m t, r.events.get? j = some (.send e m,t) → ∀ h, number m = some h → h ≤ H) :
    occurrences r (sentOn e fun m => (number m).isSome) k =
      ∑ h ∈ Finset.range (H+1), occurrences r (sentOn e (tagged number h)) k := by
  induction k with
  | zero => simp [occurrences]
  | succ k ih =>
    have prev := ih (fun j early => bounded j (early.trans (Nat.lt_succ_self k)))
    cases hit : r.events.get? k with
    | none => simpa [occurrences,hit] using prev
    | some event =>
      obtain ⟨a,t⟩ := event
      have step : sentOn e (fun m => (number m).isSome) a =
          ∑ h ∈ Finset.range (H+1), sentOn e (tagged number h) a := by
        cases a <;> simp only [sentOn,Finset.sum_const_zero]
        case send d m =>
          by_cases same : d = e
          · subst d
            by_cases absent : number m = none
            · simp [tagged,absent]
            · have someTag : ∃ h, number m = some h := by
                cases actual : number m with
                | none => exact (absent actual).elim
                | some h => exact ⟨h,rfl⟩
              obtain ⟨h,actual⟩ := someTag
              have inRange : h ∈ Finset.range (H+1) :=
                Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded k (Nat.lt_succ_self _) m t hit h actual))
              simp only [actual,Option.isSome_some,eq_self,true_and,ite_true,tagged,Option.some.injEq,decide_eq_true_eq]
              rw [Finset.sum_eq_single h]
              · simp
              · intro j _ ne
                simp [Ne.symm ne]
              · intro missing
                exact (missing inRange).elim
          · simp [same]
      simp only [occurrences,hit,prev,step,Finset.sum_add_distrib]
```

#### child_completion_queues_return

A nonroot completion enqueues its current discovery bit on the reverse parent port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairInterior.lean#L12)

```lean
/-- An actual nonroot completion queues its tagged return on the reverse
of the installed parent port. -/
theorem child_completion_queues_return (run : r.IsExecution (network G root))
    {k h : Nat} {e : Edge} (nonroot : G.target e ≠ root)
    (completed : CompletedAt r (G.target e) h k)
    (parent : (node (r.stateAt k) (G.target e)).parent = some e) :
    Frame.done h (node (r.stateAt k) (G.target e)).found ∈
      (node (r.stateAt (k+1)) (G.source (G.reverse e))).pending (G.reverse e) := by
  obtain ⟨active,t,hit⟩ := completed
  obtain ⟨_,_,_,j,was,closes⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at was closes
  rw [active] at was
  have same : h = j := Mode.active.inj was
  subst j
  unfold closeLayer at closes
  rw [ite_eq_right nonroot] at closes
  obtain ⟨d,stored,post⟩ := closes
  have equal : d = e := Option.some.inj (stored.symm.trans parent)
  subst d
  rw [Path.poststate hit,G.source_reverse,post]
  simp [appendOn]
```

#### clockCommandTask

Begin and complete are distinct tasks with their own deadline obligations.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSCommandClock.lean#L15)

```lean
def clockCommandTask (G : Wiring Node Edge) (root i : Node) (cmd : Command) : (tasks G root).Task :=
  ⟨.inl i,.inr (.inl cmd)⟩
```

#### clockOutputTask

A node with a terminal notification has a deadline for its external parent response.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutputClock.lean#L91)

```lean
def clockOutputTask (G : Wiring Node Edge) (root i : Node) : (tasks G root).Task :=
  ⟨.inl i,.inr (.inr ())⟩
```

#### complete_requires_replies

Every wait installed for an active interval has a matching receive before local completion.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSBarrier.lean#L174)

```lean
/-- A required reply occurred before the actual completion boundary. -/
theorem complete_requires_replies {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ found t,
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),t) := by
  obtain ⟨k,lo,hi,found,t,hit,_⟩ :=
    complete_requires_reply_while_waiting run span active ready kind e port initialWait
  exact ⟨k,lo,hi,found,t,hit⟩
```

#### complete_requires_reply_origins

A receive matches an earlier send and an earlier local generation.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSReplies.lean#L182)

```lean
/-- Every obligation discharged at a local phase barrier has a FIFO
receive, a preceding matching send, and an earlier local action of the
required kind that generated an equal reply. -/
theorem complete_requires_reply_origins {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ j l k, j < l ∧ l < k ∧ a ≤ k ∧ k < b ∧ ∃ found generation t u v,
      r.events.get? j = some (generation,t) ∧
      r.events.get? l = some (.send (G.reverse e) (reply kind h found),u) ∧
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),v) ∧
      ReplyOrigin (G := G) (root := root) kind h found (G.reverse e) (G.target e)
        (node (r.stateAt j) (G.target e)) generation := by
  obtain ⟨k,lower,upper,found,v,received⟩ :=
    complete_requires_replies run span active ready kind e port initialWait
  obtain ⟨j,l,generated,sentBefore,generation,t,u,produced,sent,origin⟩ :=
    received_reply_origin run kind received
  rw [G.source_reverse] at origin
  exact ⟨j,l,k,generated,sentBefore,lower,upper,found,generation,t,u,v,produced,sent,received,origin⟩
```

#### complete_requires_reply_while_waiting

The event that cleared the wait occurred while the node still had that obligation.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSBarrier.lean#L156)

```lean
/-- At the boundary where a node can complete a continuously active phase,
every obligation raised at the starting boundary has a corresponding actual
receive event within that phase. -/
theorem complete_requires_reply_while_waiting {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ found t,
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),t) ∧
      waiting kind (node (r.stateAt k) i) e = true := by
  apply active_interval_reply run kind span active initialWait
  obtain ⟨search,child⟩ := ready e port
  cases kind
  · exact search
  · exact child
```

#### count_only_on_support

Every send outside the specified support contributes zero to the prefix count.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L131)

```lean
private theorem count_only_on_support (accept : Frame → Bool) (support : Finset Edge) (n bound : Nat)
    (locations : ∀ j < n, ∀ e m t, r.events.get? j = some (.send e m,t) → accept m = true → e ∈ support)
    (perPort : ∀ e ∈ support, occurrences r (sentOn e accept) n ≤ bound) :
    occurrences r (countSent accept) n ≤ support.card * bound := by
  rw [sum_port_occurrences]
  have outside (e : Edge) (off : e ∉ support) : occurrences r (sentOn e accept) n = 0 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      have prev := ih (fun j early => locations j (early.trans (Nat.lt_succ_self k))) (fun e mem =>
        (Nat.le_add_right _ _).trans (perPort e mem))
      cases hit : r.events.get? k with
      | none => simpa [occurrences,hit] using prev
      | some event =>
        obtain ⟨a,t⟩ := event
        have zero : sentOn e accept a = 0 := by
          cases a <;> simp only [sentOn]
          case send d m =>
            by_contra! present
            have yes : d = e ∧ accept m = true := by by_contra off; simp [off] at present
            exact off (yes.1 ▸ locations k (Nat.lt_succ_self _) d m t hit yes.2)
        simp [occurrences,hit,prev,zero]
  rw [← Finset.sum_subset (s₁ := support) (s₂ := Finset.univ) (f := fun e => occurrences r (sentOn e accept) n)
    (Finset.subset_univ _) (fun e _ mem => outside e mem)]
  simpa [Nat.mul_comm] using Finset.sum_le_sum perPort
```

#### delivered_phase_enters

An idle live node with the matching parent, a suitable depth and a fresh layer enters the phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairInterior.lean#L34)

```lean
/-- A delivered phase announcement really initializes the receiving child
when it is idle, its predecessor is the sender, and the tag is fresh. -/
theorem delivered_phase_enters (run : r.IsExecution (network G root)) (live : NoStops r)
    {j h d : Nat} {e : Edge} {t : Config Node Edge}
    (hit : r.events.get? j = some (.receive e (.phase h),t))
    (idle : (node (r.stateAt j) (G.target e)).mode = .idle)
    (parent : (node (r.stateAt j) (G.target e)).parent = some e)
    (depth : (node (r.stateAt j) (G.target e)).depth = some d) (within : d ≤ h)
    (fresh : stamp (node (r.stateAt j) (G.target e)) ≤ h) :
    node (r.stateAt (j+1)) (G.target e) = startLayer G (G.target e) h (node (r.stateAt j) (G.target e)) := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at post
  rw [Path.poststate hit,post]
  have running := actual_running run live j (G.target e)
  simp only [receiveFrame,running,Bool.false_eq_true,ite_false,handleFrame,phaseReceived,idle,parent,
    depth,Option.map_some,Option.getD_some,decide_eq_true_eq,within,true_and]
  cases known : (node (r.stateAt j) (G.target e)).lastPhase with
  | none => simp
  | some g =>
    have earlier : g < h := by simpa [stamp,known,Nat.succ_le_iff] using fresh
    simp [earlier]
```

#### delivered_reply_clears_wait

The matching reply clears its port obligation irrespective of the discovery bit.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSWaitProgress.lean#L98)

```lean
/-- Delivering the matching reply clears the local wait, even if it was
already cleared. Its Boolean payload is immaterial for readiness. -/
theorem delivered_reply_clears_wait (run : r.IsExecution (network G root)) (live : NoStops r)
    (kind : ReplyKind) {k h : Nat} {e : Edge} {found : Bool} {t : Config Node Edge}
    (hit : r.events.get? k = some (.receive (G.reverse e) (reply kind h found),t))
    (active : (node (r.stateAt k) (G.source e)).mode = .active h) :
    waiting kind (node (r.stateAt (k+1)) (G.source e)) e = false := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor,G.target_reverse] at post
  rw [Path.poststate hit,post]
  have running := actual_running run live k (G.source e)
  cases kind
  · by_cases waited : (node (r.stateAt k) (G.source e)).waitAnswer e = true
    · simp [receiveFrame,running,reply,handleFrame,answerReceived,G.reverse_reverse,waiting,active,waited]
    · simp [receiveFrame,running,reply,handleFrame,answerReceived,G.reverse_reverse,waiting,active,
        Bool.eq_false_of_not_eq_true waited]
  · by_cases waited : (node (r.stateAt k) (G.source e)).waitDone e = true
    · simp [receiveFrame,running,reply,handleFrame,doneReceived,G.reverse_reverse,waiting,active,waited]
    · simp [receiveFrame,running,reply,handleFrame,doneReceived,G.reverse_reverse,waiting,active,
        Bool.eq_false_of_not_eq_true waited]
```

#### delivered_search_queues_answer

Both a new and a previously discovered target return a matching Boolean answer.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairFrontier.lean#L12)

```lean
/-- A live search delivery queues its answer on the actual reverse port,
whether the receiver is new or previously discovered. -/
theorem delivered_search_queues_answer (run : r.IsExecution (network G root)) (live : NoStops r)
    {k h : Nat} {e : Edge} {t : Config Node Edge}
    (hit : r.events.get? k = some (.receive e (.search h),t)) :
    ∃ found, Frame.answer h found ∈ (node (r.stateAt (k+1)) (G.source (G.reverse e))).pending (G.reverse e) := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at post
  rw [G.source_reverse,Path.poststate hit,post]
  have running := actual_running run live k (G.target e)
  simp only [receiveFrame,running,Bool.false_eq_true,ite_false,handleFrame,searchReceived]
  split
  · exact ⟨true,by simp [appendOn]⟩
  · exact ⟨false,by simp [appendOn]⟩
```

#### every_installed_parent_in_final_tree

Earlier parents persist. A later recorded parent belongs to a vertex that was already known at finish.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFinalTree.lean#L31)

```lean
/-- Every parent installed anywhere in the entire actual execution is in
the final tree. Before the root finish this follows from persistence; after
the root finish the vertex's witnessed walk implies that it was already known
at the certified boundary, with the same fixed parent. -/
theorem every_installed_parent_in_final_tree (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h q : Nat} {e : Edge} (finish : RootFinishesAt r root b h)
    (held : (node (r.stateAt q) (G.target e)).parent = some e) :
    (node (r.stateAt b) (G.target e)).parent = some e := by
  rcases le_total q b with earlier | later
  · exact parent_persists run earlier held
  · obtain ⟨_,d,_,depth⟩ := actual_parent_depth run q held
    have early := finish_depth_already_known run live finish later depth
    exact (known_parent_constant run later early).symm.trans held
```

#### every_root_advance_invariant

A valid advance boundary inherits exact depths and reciprocal registration.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSAllLayers.lean#L145)

```lean
theorem every_root_advance_invariant (run : r.IsExecution (network G root)) (live : NoStops r)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ExactThrough (G := G) (root := root) (r.stateAt a) h ∧ Reciprocal G (r.stateAt a) := by
  cases h with
  | zero => exact layer_invariant_carries_to_advance run (Nat.zero_le a) (initial_layer_invariant run) ready
  | succ h =>
    obtain ⟨j,earlier,closed⟩ := root_advance_has_previous_completion run ready
    exact layer_invariant_carries_to_advance run earlier.le (every_root_completion_exact run live closed) ready
```

#### exact_layer_carries_to_advance

Under the same root stamp cap every recorded vertex was already in the exact ball.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseExact.lean#L121)

```lean
/-- No distance bookkeeping can disturb an exact layer between the root's
completion of the preceding phase and its next actual advance boundary. -/
theorem exact_layer_carries_to_advance (run : r.IsExecution (network G root))
    {a b h : Nat} (span : a ≤ b) (old : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (ready : (node (r.stateAt b) root).mode = .advance h) :
    ExactThrough (G := G) (root := root) (r.stateAt b) h :=
  exact_layer_persists_under_stamp_bound run span old (root_entry_has_no_later_phase run ready root)
```

#### fair_run_reaches_exact_root_finish

Termination and the phase safety invariant give the exact distances at a real root finish.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSRootTermination.lean#L75)

```lean
/-- A finite, stop-free weakly fair run reaches an actual certified root
finish, and its stored distances characterize all minimum-hop layers. -/
theorem fair_run_reaches_exact_root_finish
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b h, RootFinishesAt r root b h ∧
      ∀ i d, (node (r.stateAt b) i).depth = some d ↔ i ∈ frontier G root d := by
  obtain ⟨b,h,finish⟩ := root_eventually_finishes fair live
  refine ⟨b,h,finish,?_⟩
  obtain ⟨active,t,hit,done⟩ := finish
  exact root_finish_certifies_shortest_hops fair.1 live hit active done
```

#### finite_boundary_max

The execution clock remains within the same absolute time cap at the latest of the selected boundaries.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontierClock.lean#L47)

```lean
theorem finite_boundary_max {I : Type} [Fintype I] {a : Nat} {limit : ℝ≥0}
    (onTime : time a ≤ limit) (cut : I → Nat)
    (bounded : ∀ i, time (cut i) ≤ limit) :
    ∃ b ≥ a, (∀ i, cut i ≤ b) ∧ time b ≤ limit := by
  classical
  let last := Finset.univ.sup cut
  refine ⟨max a last,Nat.le_max_left _ _,fun i => ?_,?_⟩
  · exact (Finset.le_sup (s := Finset.univ) (f := cut) (Finset.mem_univ i)).trans (Nat.le_max_right _ _)
  · by_cases nonempty : (Finset.univ : Finset I).Nonempty
    · obtain ⟨i,_,equals⟩ := (Finset.univ : Finset I).exists_mem_eq_sup nonempty cut
      change last = cut i at equals
      rw [equals]
      rcases le_total a (cut i) with le | le
      · simpa only [max_eq_right le] using bounded i
      · simpa only [max_eq_left le] using onTime
    · have empty : (Finset.univ : Finset I) = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
      have lastZero : last = 0 := by simp [last,empty]
      simpa [lastZero] using onTime
```

#### first_send_by

Local deadline admissibility forces a real send and leaves the remaining original prefix at the head.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSLocalClock.lean#L29)

```lean
theorem first_send_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {ell : Duration}
    (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    {start : Nat} {m : Frame} {tail : List Frame}
    (queued : (node (r.stateAt start) (G.source e)).pending e = m::tail) :
    ∃ j ≥ start, ∃ t extra, r.events.get? j = some (.send e m,t) ∧ time (j+1) ≤ time start+ell.val ∧
      (node t (G.source e)).pending e = tail++extra := by
  obtain ⟨j,later,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (send_enabled (by simp [queued]) (actual_running run live start (G.source e)))
  obtain ⟨extra,holds⟩ := pending_until_send run later (by
    rintro k after earlier ⟨message,s,sends⟩
    exact first k after earlier ⟨_,s,sends,Or.inl ((clock_send_member_iff e _).mpr ⟨message,rfl⟩)⟩)
  have belongs : (tasks G root).member (sendTask (G := G) (root := root) e) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra noSend
      have same : (node (r.stateAt start) (G.source e)).pending e <+: (node t (G.source e)).pending e :=
        (show (node (r.stateAt start) (G.source e)).pending e <+:
          (node (r.stateAt j) (G.source e)).pending e from ⟨extra,holds⟩).trans
          (pending_prefix (run.2 _ _ _ hit) e (fun m eq => noSend ((clock_send_member_iff e _).mpr ⟨m,eq⟩)))
      obtain ⟨tail',before⟩ := same
      have still : (node t (G.source e)).pending e ≠ [] := by
        rw [← before,queued]
        simp
      have active := actual_running run live (j+1) (G.source e)
      rw [Path.poststate hit] at active
      exact disabled (send_enabled still active)
  obtain ⟨packet,rfl⟩ := (clock_send_member_iff e _).mp belongs
  obtain ⟨_,_,rest,head,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at head post
  rw [queued,head] at holds
  have parts := List.cons.inj holds
  exact ⟨j,later,t,extra,parts.1.symm ▸ hit,due,by rw [post]; simpa using parts.2.symm⟩
```

#### frontier_accepts_discovery

The unique search delivery on this port also generated the accepted positive reply.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSRegistration.lean#L24)

```lean
/-- Any frontier search that actually installed its target cannot be
answered by a negative reply on the same phase and port. The completion
certifies that the matching positive reply was accepted. -/
theorem frontier_accepts_discovery (run : r.IsExecution (network G root))
    {a b j h : Nat} {i : Node} {e : Edge} {s : Local Edge} {t u : Config Node Edge}
    (span : a ≤ b) (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    (eligible : searchEligible G i s e)
    (discover : r.events.get? j = some (.receive e (.search h),u))
    (unseen : (node (r.stateAt j) (G.target e)).depth = none) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ v,
      r.events.get? k = some (.receive (G.reverse e) (.answer h true),v) ∧
      (node (r.stateAt k) i).waitAnswer e = true := by
  have first : (node (r.stateAt a) i).mode = .active h := by rw [began]; simp [startLayer,frontier]
  have waits : waiting .search (node (r.stateAt a) i) e = true := by
    rw [began]
    exact (start_layer_waiting h s i e).1.mpr ⟨frontier,eligible⟩
  obtain ⟨_,_,ready,_,_,_⟩ := actor_step (run.2 _ _ _ closed)
  obtain ⟨k,lo,hi,found,v,replyHit,wasWaiting⟩ :=
    complete_requires_reply_while_waiting run span
      (fun _ lower upper => active_between run first last lower upper) ready .search e eligible.1 waits
  obtain ⟨p,_,_,_,action,q,_,originHit,_,origin⟩ := received_reply_origin run .search replyHit
  have reason : action = .receive e (.search h) ∧
      (found = true ↔ (node (r.stateAt p) (G.target e)).depth = none) := by
    simpa [ReplyOrigin,G.reverse_reverse,G.source_reverse] using origin
  have other : r.events.get? p = some (.receive e (probe .search h),q) := reason.1 ▸ originHit
  have same := probe_receive_unique run .search discover other
  subst p
  have positive := reason.2.mpr unseen
  subst found
  exact ⟨k,lo,hi,v,replyHit,wasWaiting⟩
```

#### frontier_all_neighbors_discovered

The skipped reverse parent port already reaches a discovered node.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontier.lean#L109)

```lean
/-- Every neighbor of a completed frontier node is discovered. The
omitted reverse parent port already leads to a discovered node. -/
theorem frontier_all_neighbors_discovered {i : Node} {h a b : Nat}
    {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (live : NoStops r) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (port : G.source e = i) :
    ∃ g, (node (r.stateAt b) (G.target e)).depth = some g := by
  by_cases omitted : s.parent = some (G.reverse e)
  · have recorded : (node (r.stateAt a) i).parent = some (G.reverse e) := by
      rw [began]
      simp [startLayer,frontier,omitted]
    obtain ⟨_,g,parentDepth,_⟩ := actual_parent_depth run a recorded
    rw [G.source_reverse] at parentDepth
    exact ⟨g,depth_persists run span parentDepth⟩
  · exact frontier_neighbors_discovered run live span began frontier closed last ⟨port,omitted⟩
```

#### frontier_completed_searches

Each eligible search was received before the frontier process completes.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClock.lean#L231)

```lean
/-- An actual frontier completion proves that every eligible outgoing search
was received, then answered, before the completion. -/
theorem frontier_completed_searches {i : Node} {h a b : Nat} {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (eligible : searchEligible G i s e) :
    ∃ j l k, j < l ∧ l < k ∧ a ≤ k ∧ k < b ∧ ∃ found u v w,
      r.events.get? j = some (.receive e (.search h),u) ∧
      r.events.get? l = some (.send (G.reverse e) (.answer h found),v) ∧
      r.events.get? k = some (.receive (G.reverse e) (.answer h found),w) ∧
      (found = true ↔ (node (r.stateAt j) (G.target e)).depth = none) := by
  have first : (node (r.stateAt a) i).mode = .active h := by rw [began,start_layer_active]
  have waits : waiting .search (node (r.stateAt a) i) e = true := by
    rw [began]
    exact (start_layer_waiting h s i e).1.mpr ⟨frontier,eligible⟩
  obtain ⟨_,_,ready,_,_,_⟩ := actor_step (run.2 _ _ _ closed)
  obtain ⟨j,l,k,gen,send,lower,upper,found,event,u,v,w,produced,sent,received,origin⟩ :=
    phase_barrier_reply_origins run span first last ready .search e eligible.1 waits
  have reason : event = .receive e (.search h) ∧
      (found = true ↔ (node (r.stateAt j) (G.target e)).depth = none) := by
    simpa [ReplyOrigin,G.reverse_reverse] using origin
  exact ⟨j,l,k,gen,send,lower,upper,found,u,v,w,reason.1 ▸ produced,sent,received,reason.2⟩
```

#### frontier_neighbors_discovered

The recorded depth persists after the search delivery that installed it.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontier.lean#L92)

```lean
/-- Before a live frontier node can complete its phase, every eligible
neighbor has a stored depth. Earlier discoveries persist. -/
theorem frontier_neighbors_discovered {i : Node} {h a b : Nat}
    {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (live : NoStops r) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (eligible : searchEligible G i s e) :
    ∃ g, (node (r.stateAt b) (G.target e)).depth = some g := by
  obtain ⟨j,l,k,gen,sent,_,before,_,u,_,_,received,_,_,_⟩ :=
    frontier_completed_searches run span began frontier closed last eligible
  have depth := received_search_discovery run live received
  rw [← Path.poststate received] at depth
  exact ⟨_,depth_persists run (by omega) depth⟩
```

#### frontier_registers_discovery

The accepted positive answer sets a persistent registration.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSRegistration.lean#L58)

```lean
/-- The matched positive reply installs the child flag before closure. -/
theorem frontier_registers_discovery (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b j h : Nat} {i : Node} {e : Edge} {s : Local Edge} {t u : Config Node Edge}
    (span : a ≤ b) (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    (eligible : searchEligible G i s e)
    (discover : r.events.get? j = some (.receive e (.search h),u))
    (unseen : (node (r.stateAt j) (G.target e)).depth = none) :
    (node (r.stateAt b) i).children e = true := by
  obtain ⟨k,lo,hi,v,hit,wasWaiting⟩ :=
    frontier_accepts_discovery run span began frontier closed last eligible discover unseen
  have first : (node (r.stateAt a) i).mode = .active h := by rw [began]; simp [startLayer,frontier]
  have localActive : (node (r.stateAt k) (G.source e)).mode = .active h := by
    rw [eligible.1]
    exact active_between run first last lo hi.le
  have waited : (node (r.stateAt k) (G.source e)).waitAnswer e = true := by
    rw [eligible.1]
    exact wasWaiting
  rw [← eligible.1]
  exact child_registration_persists run hi (matching_positive_registers run live hit localActive waited)
```

#### interior_children_completed

Each required child return identifies a real earlier completion in the same phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSChildren.lean#L184)

```lean
/-- Closing an interior phase waits for a completed phase of the same layer
at every child present when that node entered the phase. -/
theorem interior_children_completed {i : Node} {h a b : Nat}
    {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (interior : s.depth ≠ some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (child : childPort G i s e) :
    ∃ j < b, ∃ u, r.events.get? j = some (.internal (G.target e) .complete,u) ∧
      (node (r.stateAt j) (G.target e)).mode = .active h ∧
      (node (r.stateAt j) (G.target e)).parent = some e := by
  have first : (node (r.stateAt a) i).mode = .active h := by
    rw [began]
    simp [startLayer,interior]
  have waits : waiting .child (node (r.stateAt a) i) e = true := by
    rw [began]
    exact (start_layer_waiting h s i e).2.mpr ⟨interior,child⟩
  obtain ⟨_,_,ready,_,_,_⟩ := actor_step (run.2 _ _ _ closed)
  obtain ⟨j,l,k,gen,send,_,upper,found,event,u,_,_,produced,_,_,origin⟩ :=
    phase_barrier_reply_origins run span first last ready .child e child.1 waits
  rcases origin with ⟨eventEq,active,parent,_,_⟩
  refine ⟨j,gen.trans (send.trans upper),u,eventEq ▸ produced,active,?_⟩
  simpa only [G.reverse_reverse] using parent
```

#### interior_eventually_completes_of_children

Fair delivery supplies each required return. Cleared waits then force completion.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairInterior.lean#L58)

```lean
/-- An interior phase completes when all its children eventually complete
in that phase. Fair local sends and FIFO deliveries discharge the child
return obligations at the parent. -/
theorem interior_eventually_completes_of_children
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {i : Node} {s : Local Edge}
    (entry : node (r.stateAt a) i = startLayer G i h s) (interior : s.depth ≠ some h)
    (children : ∀ e, childPort G i s e →
      ∃ b ≥ a, CompletedAt r (G.target e) h b ∧
        (node (r.stateAt b) (G.target e)).parent = some e ∧ G.target e ≠ root) :
    ∃ b ≥ a, CompletedAt r i h b := by
  classical
  have first : (node (r.stateAt a) i).mode = .active h := by
    rw [entry]
    simp [startLayer,interior]
  apply active_completion_of_clear_waits fair live first
  intro absent
  have stays {p q : Nat} (began : a ≤ p) (later : p ≤ q)
      (active : (node (r.stateAt p) i).mode = .active h) :=
    active_stays_until_completion fair.1 later active (fun k lo _ => absent k (began.trans lo))
  have activeAt (b : Nat) (after : a ≤ b) : (node (r.stateAt b) i).mode = .active h :=
    (stays (Nat.le_refl _) after first).1
  have clearChild (e : Edge) : ∃ cut ≥ a, ∀ b ≥ cut, waiting .child (node (r.stateAt b) i) e = false := by
    by_cases child : childPort G i s e
    · obtain ⟨j,after,closed,parent,nonroot⟩ := children e child
      have queued := child_completion_queues_return fair.1 nonroot closed parent
      obtain ⟨k,later,t,replyHit⟩ := pending_eventually_delivered fair live queued
      have afterReply : a ≤ k+1 := after.trans ((Nat.le_succ j).trans (later.trans (Nat.le_succ k)))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [child.1]
        exact activeAt k (after.trans ((Nat.le_succ j).trans later))
      have cleared := delivered_reply_clears_wait fair.1 live .child (e := e)
        (found := (node (r.stateAt j) (G.target e)).found) (t := t) replyHit pre
      rw [child.1] at cleared
      exact ⟨k+1,afterReply,fun b later => (stays afterReply later (activeAt (k+1) afterReply)).2 .child e cleared⟩
    · have clear : waiting .child (node (r.stateAt a) i) e = false := by
        rw [entry]
        simp [waiting,startLayer,interior,child]
      exact ⟨a,le_rfl,fun b later => (stays le_rfl later first).2 .child e clear⟩
  choose cut _ clears using clearChild
  let last := max a (Finset.univ.sup cut)
  have after : a ≤ last := Nat.le_max_left _ _
  refine ⟨last,after,fun e _ => ⟨?_,?_⟩⟩
  · have noSearch : waiting .search (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,interior]
    exact (stays le_rfl after first).2 .search e noSearch
  · have sufficient : cut e ≤ last := le_trans (Finset.le_sup (s := Finset.univ) (f := cut) (Finset.mem_univ e))
      (Nat.le_max_right _ _)
    exact clears e last sufficient
```

#### layer_invariant_carries_to_advance

Under the old phase cap all known depths and corresponding parent ports persist.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseInvariant.lean#L92)

```lean
/-- An interval before the next phase activation preserves registration
when the exact depth set is already valid at its start. -/
theorem layer_invariant_carries_to_advance (run : r.IsExecution (network G root))
    {a b h : Nat} (span : a ≤ b)
    (older : ExactThrough (G := G) (root := root) (r.stateAt a) h ∧ Reciprocal G (r.stateAt a))
    (ready : (node (r.stateAt b) root).mode = .advance h) :
    ExactThrough (G := G) (root := root) (r.stateAt b) h ∧ Reciprocal G (r.stateAt b) := by
  have exactAtEnd := exact_layer_carries_to_advance run span older.1 ready
  refine ⟨exactAtEnd,?_⟩
  intro e parent
  obtain ⟨_,g,_,depth⟩ := actual_parent_depth run b parent
  have known := (older.1 (G.target e) (g+1)).mpr ((exactAtEnd (G.target e) (g+1)).mp depth)
  have oldParent := (known_parent_constant run span known).symm.trans parent
  exact child_registration_persists run span (older.2 e oldParent)
```

#### layered_bfs_reports_within_time

Add the depth-specific notification delay and one local output interval to the root budget.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutputClock.lean#L131)

```lean
/-- The same actual terminal phase certifies all depths and provides
absolute deadlines for every reachable node's parent report. -/
theorem layered_bfs_reports_within_time
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    (outputCap : ∀ i, bound (clockOutputTask G root i) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      time (b+1) ≤ phaseSeriesBudget (H+1) delta ell.val ∧
      ∀ i depth, i ∈ frontier G root depth →
        ∃ j p t, r.events.get? j = some (.respond i p,t) ∧
          time (j+1) ≤ phaseSeriesBudget (H+1) delta ell.val+(depth : ℝ≥0)*delta+ell.val := by
  obtain ⟨b,H,finish,eccentricity,rootDue⟩ :=
    layered_bfs_root_finish_time fair live clock delivery beginCap completeCap
  refine ⟨b,H,finish,eccentricity,rootDue,?_⟩
  intro i depth shortest
  obtain ⟨a,_,entry,notificationDue⟩ :=
    terminal_notification_by_depth fair.1 live clock delivery finish shortest
  have marked : (node (r.stateAt (a+1)) i).notified = true := by rw [entry]; rfl
  obtain ⟨j,p,t,hit,reportDue⟩ := notified_reports_by fair.1 live clock (outputCap i) marked
  exact ⟨j,p,t,hit,reportDue.trans (add_le_add (notificationDue.trans (add_le_add rootDue le_rfl)) le_rfl)⟩
```

#### layered_bfs_root_finish_time_of_wire

The execution’s proved local queue bound supplies a uniform waiting-frame interval.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSQueueClock.lean#L108)

```lean
/-- Derive the complete root deadline from admissible local send and
command bounds and a congestion-free wire cap. The local queue budget is
proved for this execution rather than supplied by the caller. -/
theorem layered_bfs_root_finish_time_of_wire
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {d : ℝ≥0} {ell wireSend : Duration} (wire : WireDeliveryCap r time d)
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some wireSend)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      time (b+1) ≤ phaseSeriesBudget (H+1) ((↑(2*(H+1)+3) : ℝ≥0)*wireSend.val+d) ell.val := by
  obtain ⟨b,H,finish⟩ := root_eventually_finishes fair live
  have queueLimit := local_queue_length_le_port_budget fair live clock sendCap finish
  have delivery := pending_cap_from_wire fair.1 live clock _ sendCap wire queueLimit
  refine ⟨b,H,finish,terminal_phase_is_eccentricity fair.1 live finish,?_⟩
  obtain ⟨active,t,hit,_⟩ := finish
  exact root_completion_within_cumulative_budget fair.1 live clock delivery beginCap completeCap ⟨active,t,hit⟩
```

#### localStep

A process acts on local memory. The network adds one reliable FIFO per directed port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSModel.lean#L144)

```lean
def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send d m,t =>
    G.source d = i ∧ s.stopped = false ∧ ∃ tail, s.pending d = m::tail ∧
      t = {s with pending := Function.update s.pending d tail}
  | .receive d m,t => G.target d = i ∧ t = receiveFrame G i d m s
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .internal j .begin,t =>
    j = i ∧ i = root ∧ s.stopped = false ∧ ∃ layer, s.mode = .advance layer ∧ t = startLayer G i layer s
  | .internal j .complete,t =>
    j = i ∧ s.stopped = false ∧ localDone G i s ∧ ∃ h, s.mode = .active h ∧ closeLayer G root i h s t
  | .respond j p,t =>
    j = i ∧ s.stopped = false ∧ s.notified = true ∧ s.reported = false ∧ p = s.parent ∧
      t = {s with reported := true}
  | .invoke _ x,_ => nomatch x
```

#### local_wait_cleared

A cleared obligation requires the matching reply kind, layer tag, and reverse port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSBarrier.lean#L43)

```lean
/-- At a node that stays active in the same phase, clearing an outstanding
obligation requires receiving the reply of the matching kind and layer on the
reverse port. -/
theorem local_wait_cleared {i : Node} {a : Act Node Edge} {s t : Local Edge}
    {h : Nat} {e : Edge} (kind : ReplyKind)
    (move : localStep G root i s a t) (active : s.mode = .active h)
    (nextActive : t.mode = .active h)
    (pending : waiting kind s e = true) (cleared : waiting kind t e = false) :
    ∃ found, a = .receive (G.reverse e) (reply kind h found) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    cases kind <;> simp_all [waiting]
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    cases kind <;> simp_all [waiting]
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    cases kind <;> simp_all [waiting]
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,j,ready,_⟩ := move
      rw [active] at ready
      cases ready
    | complete =>
      obtain ⟨_,_,_,_,_,close⟩ := move
      exact False.elim (closed_not_active close nextActive)
  | receive d m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at cleared
    by_cases stopped : s.stopped = true
    · simp [stopped,pending] at cleared
    · rw [ite_eq_right stopped] at cleared
      cases m <;> simp only [handleFrame] at cleared
      case phase j =>
        simp [phaseReceived,active,pending] at cleared
      case search j =>
        cases kind <;> simp only [waiting,searchReceived] at pending cleared <;>
          split at cleared <;> simp_all [appendOn]
      case answer j found =>
        simp only [answerReceived] at cleared
        split at cleared
        · rename_i matchAnswer
          have same : j = h := by simpa [active] using matchAnswer.1.symm
          subst j
          cases kind with
          | child => exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
          | search =>
            by_cases port : G.reverse d = e
            · have rev : d = G.reverse e := by rw [← port,G.reverse_reverse]
              exact ⟨found,by simp [reply, rev]⟩
            · have ne : e ≠ G.reverse d := Ne.symm port
              simp [waiting,Function.update_of_ne ne,waiting] at cleared
              exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
        · exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
      case done j found =>
        simp only [doneReceived] at cleared
        split at cleared
        · rename_i matchDone
          have same : j = h := by simpa [active] using matchDone.1.symm
          subst j
          cases kind with
          | search => exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
          | child =>
            by_cases port : G.reverse d = e
            · have rev : d = G.reverse e := by rw [← port,G.reverse_reverse]
              exact ⟨found,by simp [reply, rev]⟩
            · have ne : e ≠ G.reverse d := Ne.symm port
              simp [waiting,Function.update_of_ne ne,waiting] at cleared
              exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
        · exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
      case finished =>
        simp [active,pending] at cleared
```

#### node_reported_iff_occurrence

A set report latch means the node performed an earlier output event.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutput.lean#L122)

```lean
theorem node_reported_iff_occurrence (run : r.IsExecution (network G root)) (i : Node) (k : Nat) :
    (node (r.stateAt k) i).reported = true ↔
      ∃ j < k, ∃ p t, r.events.get? j = some (.respond i p,t) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      rw [same,ih]
      constructor
      · rintro ⟨j,earlier,p,t,occurs⟩
        exact ⟨j,earlier.trans (Nat.lt_succ_self _),p,t,occurs⟩
      · rintro ⟨j,earlier,p,t,occurs⟩
        have before : j < k := by
          by_contra! atOrAfter
          rw [show j = k by omega,hit] at occurs
          contradiction
        exact ⟨j,before,p,t,occurs⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,reported_step (run.2 _ _ _ hit) i,ih]
      constructor
      · rintro (⟨j,earlier,p,u,occurs⟩ | ⟨p,rfl⟩)
        · exact ⟨j,earlier.trans (Nat.lt_succ_self _),p,u,occurs⟩
        · exact ⟨k,Nat.lt_succ_self _,p,t,hit⟩
      · rintro ⟨j,earlier,p,u,occurs⟩
        by_cases same : j = k
        · subst j
          exact Or.inr ⟨p,congrArg Prod.fst (Option.some.inj (hit.symm.trans occurs))⟩
        · exact Or.inl ⟨j,by omega,p,u,occurs⟩
```

#### notified_reports_by

The response already occurred or the output remains enabled until its clock deadline.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutputClock.lean#L104)

```lean
/-- An already notified process produces its actual parent report within
one output-task deadline, or already reported before the anchor boundary. -/
theorem notified_reports_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {a : Nat} {i : Node} {ell : Duration}
    (cap : bound (clockOutputTask G root i) = some ell)
    (marked : (node (r.stateAt a) i).notified = true) :
    ∃ j p t, r.events.get? j = some (.respond i p,t) ∧ time (j+1) ≤ time a+ell.val := by
  by_cases reported : (node (r.stateAt a) i).reported = true
  · obtain ⟨j,earlier,p,t,hit⟩ := (node_reported_iff_occurrence run i a).mp reported
    exact ⟨j,p,t,hit,(clock.mono earlier).trans (le_self_add ..)⟩
  · have enabled := notified_output_enabled run live marked (Bool.eq_false_of_not_eq_true reported)
    obtain ⟨j,after,⟨label,t,hit,closed⟩,due⟩ := clock.wait
      (clockOutputTask G root i) a ell cap enabled
    rcases closed with actual | disabled
    · obtain ⟨p,rfl⟩ := (clock_output_member i label).mp actual
      exact ⟨j,p,t,hit,due⟩
    · have markedAfter := notification_stays run (after.trans (Nat.le_succ j)) marked
      have latch : (node (r.stateAt (j+1)) i).reported = true := by
        by_contra fresh
        have enabledAfter := notified_output_enabled run live markedAfter (Bool.eq_false_of_not_eq_true fresh)
        rw [Path.poststate hit] at enabledAfter
        exact disabled enabledAfter
      obtain ⟨k,earlier,p,u,report⟩ := (node_reported_iff_occurrence run i (j+1)).mp latch
      exact ⟨k,p,u,report,(clock.mono earlier).trans due⟩
```

#### pending_cap_from_wire

Multiply the uniform local queue bound by the send deadline and add the per-frame wire interval.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFrontierClock.lean#L22)

```lean
/-- The per-frame wire hypothesis and a bound on each local FIFO length
give an end-to-end service cap for every already pending frame. -/
theorem pending_cap_from_wire
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (Q : Nat)
    {ell : Duration} {d : ℝ≥0}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some ell)
    (wire : WireDeliveryCap r time d)
    (size : ∀ a e, ((node (r.stateAt a) (G.source e)).pending e).length ≤ Q) :
    PendingDeliveryCap G r time (Q*ell.val+d) := by
  intro e a m pending
  obtain ⟨ahead,tail,queue⟩ := List.append_of_mem pending
  obtain ⟨j,later,t,delivery,due⟩ :=
    pending_delivered_by_of_wire_cap run live clock e (sendCap e) wire ahead queue
  have slots := size a e
  rw [queue,List.length_append,List.length_cons] at slots
  have mul : (↑(ahead.length+1) : ℝ≥0)*ell.val ≤ Q*ell.val := by
    gcongr
    exact_mod_cast (show ahead.length+1 ≤ Q by omega)
  have enlarged : time a + (↑(ahead.length+1) : ℝ≥0)*ell.val + d ≤
      time a + (↑Q : ℝ≥0)*ell.val + d :=
    add_le_add (add_le_add (le_rfl : time a ≤ time a) mul) (le_rfl : d ≤ d)
  exact ⟨j,later,t,delivery,by simpa only [add_assoc] using due.trans enlarged⟩
```

#### pending_delivered_by_of_wire_cap

Add the wait for the frame’s local send to its wire interval.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSLocalClock.lean#L99)

```lean
/-- A queued frame is transmitted by its local send-task budget, plus a
fixed wire delay under the simplified delivery hypothesis. -/
theorem pending_delivered_by_of_wire_cap (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (e : Edge) {ell : Duration} {d : ℝ≥0}
    (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    (wire : WireDeliveryCap r time d) (ahead : List Frame)
    {start : Nat} {m : Frame} {tail : List Frame}
    (queued : (node (r.stateAt start) (G.source e)).pending e = ahead++m::tail) :
    ∃ j ≥ start, ∃ t, r.events.get? j = some (.receive e m,t) ∧
      time (j+1) ≤ time start+(↑(ahead.length+1) : ℝ≥0)*ell.val+d := by
  obtain ⟨i,after,s,sent,deadline⟩ := pending_sent_by run live clock e cap ahead queued
  obtain ⟨j,later,t,received,_,due⟩ := wire e i m s sent
  exact ⟨j,after.trans later.le,t,received,due.trans (add_le_add deadline le_rfl)⟩
```

#### pending_prefix_forces_send_increase

Forward induction retains the surviving original queue prefix after each scheduled send.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSQueueClock.lean#L70)

```lean
/-- Each member of a currently queued prefix consumes a distinct future
send on its port, despite concurrent appends and unrelated events. -/
theorem pending_prefix_forces_send_increase
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {ell : Duration}
    (e : Edge) (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    (frames : List Frame) {a : Nat} {rest : List Frame}
    (queued : (node (r.stateAt a) (G.source e)).pending e = frames++rest) :
    ∃ k ≥ a, portSends e r a + frames.length ≤ portSends e r k := by
  induction frames generalizing a rest with
  | nil => exact ⟨a,le_rfl,by simp⟩
  | cons m tail ih =>
    obtain ⟨j,after,u,extra,hit,_,remains⟩ := first_send_by run live clock e cap queued
    have carried : (node (r.stateAt (j+1)) (G.source e)).pending e = tail++(rest++extra) := by
      rw [Path.poststate hit,remains]
      exact List.append_assoc tail rest extra
    obtain ⟨k,later,count⟩ := ih carried
    have mono : portSends e r a ≤ portSends e r j := port_sends_mono e after
    have one : portSends e r (j+1) = portSends e r j + 1 := by simp [portSends,occurrences,hit,sentOn]
    rw [one] at count
    exact ⟨k,after.trans ((Nat.le_succ j).trans later),by simp only [List.length_cons]; omega⟩
```

#### phaseSeriesBudget

The closed form includes each begin command and the active completion budget for each completed phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L28)

```lean
/-- Absolute budget after completing `phases` phases from initialization.
The first term counts packet-service intervals and the second counts local
phase-start and phase-completion budgets along each critical path. -/
noncomputable def phaseSeriesBudget (phases : Nat) (delta ell : ℝ≥0) : ℝ≥0 :=
  (phases : ℝ≥0) * ((phases : ℝ≥0)+1) * delta +
  (phases : ℝ≥0) * ((phases : ℝ≥0)+3) * ell / 2
```

#### phaseSeriesBudget_succ

Adding the next phase gives the same expression evaluated at the next phase count.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L35)

```lean
theorem phaseSeriesBudget_succ (n : Nat) (delta ell : ℝ≥0) :
    phaseSeriesBudget (n+1) delta ell =
      phaseSeriesBudget n delta ell + ell + roundDuration n delta ell := by
  simp only [phaseSeriesBudget,roundDuration,Nat.cast_add,Nat.cast_one]
  ring
```

#### phase_barrier_reply_origins

The phase stamp supplies the entire active interval between endpoints.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClock.lean#L208)

```lean
/-- The local completion theorem needs only the endpoints of the active
phase. The execution invariant supplies the continuous interval. -/
theorem phase_barrier_reply_origins {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (first : (node (r.stateAt a) i).mode = .active h)
    (last : (node (r.stateAt b) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ j l k, j < l ∧ l < k ∧ a ≤ k ∧ k < b ∧ ∃ found generation t u v,
      r.events.get? j = some (generation,t) ∧
      r.events.get? l = some (.send (G.reverse e) (reply kind h found),u) ∧
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),v) ∧
      ReplyOrigin (G := G) (root := root) kind h found (G.reverse e) (G.target e)
        (node (r.stateAt j) (G.target e)) generation :=
  complete_requires_reply_origins run span (fun _ lo hi => active_between run first last lo hi)
    ready kind e port initialWait
```

#### phase_count_bound

Each possible phase tag up to the terminal tag contributes at most one actual send.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L63)

```lean
theorem phase_count_bound [Countable Edge] [Countable Node] (fair : r.IsFairExecution (tasks G root))
    {b H : Nat} (finish : RootFinishesAt r root b H) (e : Edge) (n : Nat) :
    occurrences r (sentOn e fun m => (phaseNumber m).isSome) n ≤ H+1 := by
  have bounded (j : Nat) (_ : j < n) (m : Frame) (t : Config Node Edge)
      (hit : r.events.get? j = some (.send e m,t)) (h : Nat) (label : phaseNumber m = some h) :
      h ≤ H := by
    have same : m = .phase h := by cases m <;> simp_all [phaseNumber]
    subst m
    obtain ⟨k,_,u,delivered,_⟩ :=
      PointToPoint.network_send_eventually_received (endpoints G root) (processTasks G root) r e fair hit
    obtain ⟨j,_,active⟩ := probe_received_has_active_source .phase fair.1 delivered
    have cap := terminal_phase_caps_all_stamps fair.1 finish j (G.source e)
    rw [active_stamp fair.1 active] at cap
    omega
  rw [bounded_tag_partition phaseNumber H e n bounded]
  have each (h : Nat) (_ : h ∈ Finset.range (H+1)) :
      occurrences r (sentOn e (tagged phaseNumber h)) n ≤ 1 := by
    have mark : tagged phaseNumber h = probeMark .phase h := by
      funext m
      cases m <;> simp [tagged,phaseNumber,probeMark]
    rw [mark]
    have same (j : Nat) :
        occurrences r (sentOn e (probeMark .phase h)) j = probeSpent .phase h e r j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        cases hit : r.events.get? j with
        | none => simp [occurrences,probeSpent,hit,ih]
        | some event =>
          obtain ⟨a,t⟩ := event
          simp only [occurrences,probeSpent,hit,ih]
          congr 1
    rw [same]
    have budget := actual_probe_budget fair.1 .phase h e n
    unfold probeCredit at budget
    split at budget <;> omega
  simpa using Finset.sum_le_sum each
```

#### probe_received_has_active_source

The actual matching send gives a local queue origin in its tagged phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseOrigin.lean#L155)

```lean
/-- A received phase announcement implies an earlier activation at its
source. This derives announcement provenance from actual local queue updates
and the matching physical FIFO send. -/
theorem probe_received_has_active_source (kind : ProbeKind) (run : r.IsExecution (network G root))
    {k : Nat} {e : Edge} {h : Nat} {t : Config Node Edge}
    (delivery : r.events.get? k = some (.receive e (probe kind h),t)) :
    ∃ j < k, (node (r.stateAt j) (G.source e)).mode = .active h := by
  obtain ⟨l,before,u,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root) r e run delivery
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ sent)
  change (node (r.stateAt l) (G.source e)).pending e = probe kind h :: tail at head
  have queued : probe kind h ∈ (node (r.stateAt l) (G.source e)).pending e := by
    rw [head]
    exact List.mem_cons_self
  obtain ⟨j,early,active⟩ := pending_probe_has_activation kind run queued
  exact ⟨j,early.trans_lt before,active⟩
```

#### probe_send_unique

The phase credit is at most one per directed port and probe kind.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSProbeBudget.lean#L225)

```lean
theorem probe_send_unique (run : r.IsExecution (network G root))
    (kind : ProbeKind) {h : Nat} {e : Edge} {j k : Nat} {s t : Config Node Edge}
    (first : r.events.get? j = some (.send e (probe kind h),s))
    (second : r.events.get? k = some (.send e (probe kind h),t)) : j = k := by
  have increment {i : Nat} {u : Config Node Edge}
      (hit : r.events.get? i = some (.send e (probe kind h),u)) :
      probeSpent kind h e r (i+1) = probeSpent kind h e r i + 1 := by
    simp [probeSpent,hit,probeSend]
  have bound (i : Nat) : probeSpent kind h e r i ≤ 1 := by
    have budget := actual_probe_budget run kind h e i
    unfold probeCredit at budget
    split at budget <;> omega
  rcases lt_trichotomy j k with small | same | large
  · have growth : probeSpent kind h e r (j+1) ≤ probeSpent kind h e r k :=
      probe_spent_mono kind h e small
    have final := bound (k+1)
    rw [increment first] at growth
    rw [increment second] at final
    omega
  · exact same
  · have growth : probeSpent kind h e r (k+1) ≤ probeSpent kind h e r j :=
      probe_spent_mono kind h e large
    have final := bound (j+1)
    rw [increment second] at growth
    rw [increment first] at final
    omega
```

#### reachable_node_reports_once

A notified endpoint has a fair output task. The report latch prevents a second output.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutput.lean#L212)

```lean
theorem reachable_node_reports_once (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {b h : Nat} (finish : RootFinishesAt r root b h) {i : Node} {d : Nat} (walk : HopWalk G root i d) :
    ∃ j p t, r.events.get? j = some (.respond i p,t) ∧ p = (node (r.stateAt j) i).parent ∧
      ∀ k q u, r.events.get? k = some (.respond i q,u) → k = j := by
  obtain ⟨k,_,entry⟩ := root_finish_reaches_every_reachable_node fair live finish walk
  have notified : (node (r.stateAt (k+1)) i).notified = true := by rw [entry]; rfl
  obtain ⟨j,p,t,hit⟩ := notified_node_eventually_reports fair live notified
  obtain ⟨_,_,_,_,parent,_⟩ := actor_step (fair.1.2 _ _ _ hit)
  exact ⟨j,p,t,hit,parent,fun _ _ _ other => node_reports_once fair.1 other hit⟩
```

#### received_reply_origin

An answer originates at a search delivery. A child return originates at a nonroot completion.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSReplies.lean#L167)

```lean
/-- A reply on an actual FIFO comes from an earlier local generation event:
a search reception, or a nonroot child's phase-completion step. -/
theorem received_reply_origin (run : r.IsExecution (network G root)) (kind : ReplyKind)
    {k : Nat} {e : Edge} {h : Nat} {found : Bool} {s : Config Node Edge}
    (received : r.events.get? k = some (.receive e (reply kind h found),s)) :
    ∃ j l, j < l ∧ l < k ∧ ∃ a t u, r.events.get? j = some (a,t) ∧
      r.events.get? l = some (.send e (reply kind h found),u) ∧
      ReplyOrigin (G := G) (root := root) kind h found e (G.source e) (node (r.stateAt j) (G.source e)) a := by
  obtain ⟨l,earlier,u,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root) r e run received
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ sent)
  change (node (r.stateAt l) (G.source e)).pending e = reply kind h found :: tail at head
  obtain ⟨j,before,a,t,hit,origin⟩ := pending_reply_origin run kind (by rw [head]; exact List.mem_cons_self)
  exact ⟨j,l,before,earlier,a,t,u,hit,sent,origin⟩
```

#### recorded_depth_has_walk

Actual search and send provenance give a rooted walk of the recorded length at every observation.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSHistory.lean#L295)

```lean
/-- Each recorded depth comes from a real rooted directed walk, using the
matching send of the search that caused first discovery. -/
theorem recorded_depth_has_walk (run : r.IsExecution (network G root)) (k : Nat)
    (i : Node) (h : Nat) (record : (node (r.stateAt k) i).depth = some h) :
    HopWalk G root i h := by
  induction k using Nat.strong_induction_on generalizing i h with
  | ind k ih =>
    cases k with
    | zero =>
      have initial : node (r.stateAt 0) i = start root i := run.1 (.inl i)
      rw [initial] at record
      by_cases here : i = root
      · subst i
        have zero : 0 = h := Option.some.inj (by simpa only [start,ite_true] using record)
        subst h
        exact .zero
      · simp only [start,here,ite_false] at record
        contradiction
    | succ k =>
      cases hit : r.events.get? k with
      | none => exact ih k (Nat.lt_succ_self _) i h (by simpa [Path.stateAt,hit] using record)
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at record
        by_cases here : actor G a = i
        · subst i
          rcases local_memory_change (actor_step move) with old | ⟨e,depth,rfl,same,_,stored,_⟩
          · exact ih k (Nat.lt_succ_self _) _ _ ((congrArg Prod.fst old).symm.trans record)
          · have equal : depth+1 = h := Option.some.inj (stored.symm.trans record)
            have sourceDepth := actual_search_source_depth run hit
            have walk := ih k (Nat.lt_succ_self _) (G.source e) depth sourceDepth
            exact equal ▸ HopWalk.extend (e := e) walk
        · exact ih k (Nat.lt_succ_self _) i h (by rwa [other_endpoint move here] at record)
```

#### recorded_depth_le_root_stamp

A discovery installs a depth one larger than the phase that generated the search.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseOrigin.lean#L233)

```lean
/-- A depth installed by a search is bounded by the root's actual
phase stamp at all later observations. -/
theorem recorded_depth_le_root_stamp (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} {h : Nat}
    (stored : (node (r.stateAt k) i).depth = some h) :
    h ≤ stamp (node (r.stateAt k) root) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init] at stored
    by_cases atRoot : i = root
    · have zero : 0 = h := Option.some.inj (by simpa [start,atRoot] using stored)
      subst h
      exact Nat.zero_le _
    · simp [start,atRoot] at stored
  | succ k ih =>
    have extend (old : (node (r.stateAt k) i).depth = some h) :
        h ≤ stamp (node (r.stateAt (k+1)) root) :=
      (ih old).trans (actual_stamp_mono run root (Nat.le_succ k))
    cases hit : r.events.get? k with
    | none => exact extend (by simpa [Path.stateAt,hit] using stored)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at stored
      by_cases here : actor G a = i
      · subst i
        rcases local_memory_change (actor_step move) with old | ⟨e,depth,rfl,_,_,registered,_⟩
        · exact extend ((congrArg Prod.fst old).symm.trans stored)
        · have same : depth+1 = h := Option.some.inj (registered.symm.trans stored)
          obtain ⟨j,earlier,active⟩ := probe_received_has_active_source .search run hit
          rw [← same,← active_stamp run active]
          exact (root_stamp_dominates run j (G.source e)).trans
            (actual_stamp_mono run root (earlier.le.trans (Nat.le_succ k)))
      · exact extend (by rwa [other_endpoint move here] at stored)
```

#### recorded_in_known_tree

Follow stored parents of strictly decreasing depth and use reciprocal registration.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTreeBarrier.lean#L108)

```lean
/-- At a snapshot where all installed parents have been registered, every
discovered node within the phase radius belongs to the known root tree. -/
theorem recorded_in_known_tree (run : r.IsExecution (network G root))
    {a h : Nat} {i : Node} {d : Nat}
    (reciprocal : ∀ e, (node (r.stateAt a) (G.target e)).parent = some e →
      (node (r.stateAt a) (G.source e)).children e = true)
    (recorded : (node (r.stateAt a) i).depth = some d) (within : d ≤ h) :
    Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root i := by
  induction d generalizing i with
  | zero =>
    have witness := recorded_depth_has_walk run a i 0 recorded
    cases witness
    exact .refl
  | succ d ih =>
    obtain ⟨e,parent⟩ := positive_depth_has_parent run recorded
    obtain ⟨target,parentDepth,sourceDepth,childDepth⟩ := actual_parent_depth run a parent
    have same : parentDepth = d := Nat.succ.inj (Option.some.inj (childDepth.symm.trans recorded))
    subst parentDepth
    refine .tail (ih sourceDepth (Nat.le_of_succ_le within)) ?_
    exact ⟨e,d+1,rfl,target,reciprocal e (target ▸ parent),recorded,within⟩
```

#### registered_child_has_parent

A positive answer corresponds to the incoming port installed by the discovery.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSChildren.lean#L140)

```lean
/-- Every child flag in an actual stop-free run has a genuine, persistent
reverse-parent witness. The witness follows the positive answer back to the
search reception that installed the child's parent. -/
theorem registered_child_has_parent (run : r.IsExecution (network G root)) (live : NoStops r)
    (k : Nat) (i : Node) (e : Edge) (child : (node (r.stateAt k) i).children e = true) :
    G.source e = i ∧ (node (r.stateAt k) (G.target e)).parent = some e := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start] at child
  | succ k ih =>
    have prior (already : (node (r.stateAt k) i).children e = true) :
        G.source e = i ∧ (node (r.stateAt (k+1)) (G.target e)).parent = some e := by
      obtain ⟨edge,parent⟩ := ih already
      exact ⟨edge,parent_persists run (Nat.le_succ k) parent⟩
    cases hit : r.events.get? k with
    | none => exact prior (by simpa [Path.stateAt,hit] using child)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at child
      by_cases here : actor G a = i
      · subst i
        rcases local_children_change (actor_step move) with unchanged | ⟨d,h,rfl,_,_,post⟩
        · exact prior (by rwa [unchanged] at child)
        · by_cases same : e = G.reverse d
          · subst e
            have answer : r.events.get? k = some (.receive d (reply .search h true),t) := hit
            obtain ⟨j,l,gen,sent,action,u,v,produced,_,origin⟩ :=
              received_reply_origin run .search answer
            have first : action = .receive (G.reverse d) (.search h) ∧
                (node (r.stateAt j) (G.source d)).depth = none := by
              simpa [ReplyOrigin] using origin
            have found : r.events.get? j = some (.receive (G.reverse d) (.search h),u) :=
              first.1 ▸ produced
            have unseen : (node (r.stateAt j) (G.target (G.reverse d))).depth = none := by
              rw [G.target_reverse]
              exact first.2
            have installed := search_installs_parent run live found unseen
            exact ⟨G.source_reverse d,
              parent_persists run (Nat.succ_le_succ (gen.trans sent).le) installed⟩
          · exact prior (by rwa [post,Function.update_of_ne same] at child)
      · exact prior (by rwa [other_endpoint move here] at child)
```

#### response_witnesses_reachability

A nonroot report has a recorded parent and a rooted walk that witnesses discovery.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSOutput.lean#L223)

```lean
/-- No output is possible at an unreachable node. A nonroot output
has an installed parent and a rooted walk witnessing its recorded depth. -/
theorem response_witnesses_reachability (run : r.IsExecution (network G root))
    {j : Nat} {i : Node} {p : Option Edge} {t : Config Node Edge}
    (hit : r.events.get? j = some (.respond i p,t)) :
    ∃ d, HopWalk G root i d := by
  by_cases atRoot : i = root
  · subst i
    exact ⟨0,.zero⟩
  · obtain ⟨_,_,notified,_,_,_⟩ := actor_step (run.2 _ _ _ hit)
    have done := notified_implies_done run j i notified
    obtain ⟨e,parent⟩ := nonroot_done_has_parent run atRoot done
    obtain ⟨_,g,_,depth⟩ := actual_parent_depth run j parent
    exact ⟨g+1,recorded_depth_has_walk run j i (g+1) depth⟩
```

#### return_count_bound

Every return tag has a recorded active-phase origin and contributes at most one send.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSMessageBound.lean#L101)

```lean
theorem return_count_bound (run : r.IsExecution (network G root))
    {b H : Nat} (finish : RootFinishesAt r root b H) (e : Edge) (n : Nat) :
    occurrences r (sentOn e fun m => (returnNumber m).isSome) n ≤ H+1 := by
  have bounded (j : Nat) (_ : j < n) (m : Frame) (t : Config Node Edge)
      (hit : r.events.get? j = some (.send e m,t)) (h : Nat) (label : returnNumber m = some h) :
      h ≤ H := by
    have shape : ∃ f, m = .done h f := by cases m <;> simp_all [returnNumber]
    obtain ⟨f,rfl⟩ := shape
    obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ hit)
    change (node (r.stateAt j) (G.source e)).pending e = .done h f :: tail at head
    have loaded : reply .child h f ∈ (node (r.stateAt j) (G.source e)).pending e := by
      rw [head]
      exact List.mem_cons_self
    obtain ⟨p,_,_,_,_,origin⟩ := pending_reply_origin run .child loaded
    have cap := terminal_phase_caps_all_stamps run finish p (G.source e)
    rw [active_stamp run origin.2.1] at cap
    omega
  rw [bounded_tag_partition returnNumber H e n bounded]
  have each (h : Nat) (_ : h ∈ Finset.range (H+1)) :
      occurrences r (sentOn e (tagged returnNumber h)) n ≤ 1 := by
    have mark : tagged returnNumber h = returnTag h := by
      funext m
      cases m <;> simp [tagged,returnNumber,returnTag]
    rw [mark]
    exact return_send_count_le_one run e h n
  simpa using Finset.sum_le_sum each
```

#### root_advance_eventually_begins

The root begin task stays enabled throughout the advance mode until that begin occurs.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSRootProgress.lean#L83)

```lean
/-- Weak fairness forces a root that is ready to advance to activate the
next phase. Its begin task remains enabled until it occurs. -/
theorem root_advance_eventually_begins (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b ≥ a, ∃ t, r.events.get? b = some (.internal root .begin,t) ∧
      (node (r.stateAt b) root).mode = .advance h := by
  classical
  have existsBegin : ∃ b, a ≤ b ∧ ∃ t, r.events.get? b = some (.internal root .begin,t) := by
    rcases fair.2 (rootBeginTask G root) with acts | off
    · obtain ⟨b,after,event,t,hit,member⟩ := acts a
      change taskOf G root event = some (.inr (.inl .begin)) at member
      have same : event = .internal root .begin := by
        cases event with
        | invoke _ x => exact x.elim
        | internal j cmd => by_cases here : j = root <;> simp_all [taskOf]
        | send e m => by_cases here : G.source e = root <;> simp_all [taskOf]
        | respond j x => by_cases here : j = root <;> simp_all [taskOf]
        | stop | receive => simp [taskOf] at member
      exact ⟨b,after,t,same ▸ hit⟩
    · by_contra! absent
      obtain ⟨b,after,disabled⟩ := off a
      have still := advance_persists_until_begin fair.1 after ready (fun k lo _ => absent k lo)
      exact disabled (root_begin_enabled still (actual_running fair.1 live b root))
  obtain ⟨after,t,hit⟩ := Nat.find_spec existsBegin
  refine ⟨Nat.find existsBegin,after,t,hit,?_⟩
  exact advance_persists_until_begin fair.1 after ready
    (fun k lo hi u found => Nat.find_min existsBegin hi ⟨lo,u,found⟩)
```

#### root_advance_eventually_completes

Weak fairness supplies both the begin and the corresponding actual close.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFairPhase.lean#L110)

```lean
/-- Every root-ready boundary progresses through a real completion. -/
theorem root_advance_eventually_completes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ b ≥ a, CompletedAt r root h b := by
  obtain ⟨begin,after,t,event,pre⟩ := root_advance_eventually_begins fair live ready
  obtain ⟨b,later,closed⟩ := begun_root_phase_eventually_completes fair live event pre
  exact ⟨b,after.trans later.le,closed⟩
```

#### root_advance_has_previous_completion

A positive advance tag was installed by closing the preceding phase.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSAllLayers.lean#L100)

```lean
/-- A noninitial root advance boundary has an earlier actual completion
of the immediately preceding phase. -/
theorem root_advance_has_previous_completion (run : r.IsExecution (network G root)) {k h : Nat}
    (advance : (node (r.stateAt k) root).mode = .advance (h+1)) :
    ∃ j < k, CompletedAt r root h j := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    simp [init,start] at advance
  | succ k ih =>
    by_cases prior : (node (r.stateAt k) root).mode = .advance (h+1)
    · obtain ⟨j,earlier,closed⟩ := ih prior
      exact ⟨j,earlier.trans (Nat.lt_succ_self k),closed⟩
    · cases hit : r.events.get? k with
      | none => exact (prior (by simpa [Path.stateAt,hit] using advance)).elim
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at advance
        by_cases here : actor G a = root
        · have rootMove := actor_step move
          rw [here] at rootMove
          obtain ⟨rfl,active⟩ := local_advance_origin rootMove prior advance
          exact ⟨k,Nat.lt_succ_self k,active,t,hit⟩
        · rw [other_endpoint move here] at advance
          exact (prior advance).elim
```

#### root_begins_by

A persistent advance state enables the next phase until the command occurs.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSCommandClock.lean#L28)

```lean
/-- A ready root starts its next phase within the local begin-task deadline. -/
theorem root_begins_by (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {a h : Nat} {ell : Duration} (cap : bound (clockCommandTask G root root .begin) = some ell)
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∃ j ≥ a, ∃ t, r.events.get? j = some (.internal root .begin,t) ∧
      (node (r.stateAt j) root).mode = .advance h ∧ time (j+1) ≤ time a+ell.val := by
  obtain ⟨j,later,⟨label,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (root_begin_enabled ready (actual_running run live a root))
  have noBegin {k : Nat} (lo : a ≤ k) (hi : k < j) (u : Config Node Edge) :
      r.events.get? k ≠ some (.internal root .begin,u) := by
    intro event
    exact first k lo hi ⟨_,u,event,Or.inl ((clock_command_member root .begin _).mpr rfl)⟩
  have still := advance_persists_until_begin run later ready (fun k lo hi u => noBegin lo hi u)
  have actual : label = .internal root .begin := by
    rcases closed with occurred | disabled
    · exact (clock_command_member root .begin label).mp occurred
    · by_contra other
      have atPost : (node (r.stateAt (j+1)) root).mode = .advance h := by
        apply advance_persists_until_begin run (later.trans (Nat.le_succ j)) ready
        intro k lo hi u occurrence
        by_cases eq : k = j
        · subst k
          exact other (congrArg Prod.fst (Option.some.inj (hit.symm.trans occurrence)))
        · exact noBegin lo (by omega) u occurrence
      have enabled := root_begin_enabled (G := G) atPost (actual_running run live (j+1) root)
      rw [Path.poststate hit] at enabled
      exact disabled enabled
  exact ⟨j,later,t,actual ▸ hit,still,due⟩
```

#### root_completion_discovers_next_ball

Root closure covers the old frontier, whose local completions discover all next neighbors.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTreeBarrier.lean#L129)

```lean
/-- Starting with a registered snapshot that represents the current hop ball
and precedes activations, a root completion discovers the next hop ball.
The result is a one-phase step, parameterized by the boundary invariant. -/
theorem root_completion_discovers_next_ball (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (before : ∀ v, stamp (node (r.stateAt a) v) ≤ h)
    (reciprocal : ∀ e, (node (r.stateAt a) (G.target e)).parent = some e →
      (node (r.stateAt a) (G.source e)).children e = true)
    (known : ∀ i, i ∈ ball G root h → ∃ d, (node (r.stateAt a) i).depth = some d)
    (atFrontier : ∀ i, i ∈ frontier G root h → (node (r.stateAt a) i).depth = some h)
    (closed : CompletedAt r root h b)
    {i : Node} (reachable : i ∈ ball G root (h+1)) :
    ∃ g, (node (r.stateAt b) i).depth = some g := by
  rw [← advance_eq_ball] at reachable
  rcases reachable with old | ⟨e,front,eq⟩
  · obtain ⟨d,atStart⟩ := known i old
    exact ⟨d,depth_persists run span atStart⟩
  · subst i
    have record := atFrontier (G.source e) front
    have inTree := recorded_in_known_tree run reciprocal record (Nat.le_refl h)
    obtain ⟨k,earlier,active,t,completion⟩ :=
      root_completion_covers_known_tree run live before closed inTree
    obtain ⟨j,prior,_,_,_,entry,_⟩ := active_has_activation run active
    have after : a ≤ j := activation_after_boundary run (before (G.source e)) entry
    have still := depth_persists run after record
    obtain ⟨g,discovered⟩ := frontier_all_neighbors_discovered run live prior entry still completion active rfl
    exact ⟨g,depth_persists run earlier discovered⟩
```

#### root_completion_exact_next_layer

Root completion gives both complete discovery and the bound needed to certify minimum hops.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseExact.lean#L26)

```lean
/-- At an actual phase close every recorded distance is exactly the minimum
hop distance, and every vertex within the new radius is discovered. This is
the safety step from an exact, reciprocally registered start snapshot. -/
theorem root_completion_exact_next_layer (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (reciprocal : ∀ e, (node (r.stateAt a) (G.target e)).parent = some e →
      (node (r.stateAt a) (G.source e)).children e = true)
    (oldExact : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (closed : CompletedAt r root h b) :
    ExactThrough (G := G) (root := root) (r.stateAt b) (h+1) := by
  have known (i : Node) (member : i ∈ ball G root h) :
      ∃ d, (node (r.stateAt a) i).depth = some d := by
    obtain ⟨d,bound,layer⟩ := ball_has_minimal_layer member
    exact ⟨d,(oldExact i d).mpr ⟨bound,layer⟩⟩
  have complete {i : Node} (member : i ∈ ball G root (h+1)) :
      ∃ d, (node (r.stateAt b) i).depth = some d :=
    root_completion_discovers_next_ball run live span (root_entry_has_no_later_phase run ready)
      reciprocal known (fun i boundary => (oldExact i h).mpr ⟨le_rfl,boundary⟩) closed member
  have sound (i : Node) (d : Nat) (value : (node (r.stateAt b) i).depth = some d) :
      d ≤ h+1 ∧ i ∈ frontier G root d := by
    cases old : (node (r.stateAt a) i).depth with
    | some g =>
      have same : d = g := Option.some.inj (value.symm.trans (depth_persists run span old))
      subst g
      obtain ⟨bound,exactDepth⟩ := (oldExact i d).mp old
      exact ⟨bound.trans (Nat.le_succ h),exactDepth⟩
    | none =>
      have bound := recorded_depth_le_root_stamp run value
      rw [active_stamp run closed.1] at bound
      refine ⟨bound,recorded_depth_has_walk run b i d value,?_⟩
      intro g shorter witness
      obtain ⟨m,installed⟩ := known i ⟨g,by omega,witness⟩
      rw [old] at installed
      contradiction
  intro i d
  refine ⟨sound i d,?_⟩
  intro ⟨radius,exactDepth⟩
  obtain ⟨g,installed⟩ := complete ⟨d,radius,exactDepth.1⟩
  obtain ⟨_,exactOther⟩ := sound i g installed
  have ge : d ≤ g := Nat.le_of_not_gt (fun smaller => exactDepth.2 g smaller exactOther.1)
  have le : g ≤ d := Nat.le_of_not_gt (fun smaller => exactOther.2 d smaller exactDepth.1)
  have eq := Nat.le_antisymm le ge
  exact eq ▸ installed
```

#### root_completion_preserves_layer_invariant

A completed phase preserves the combined invariant from its advance snapshot.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseInvariant.lean#L81)

```lean
/-- Exactness and reciprocal registration hold together at a phase boundary. -/
theorem root_completion_preserves_layer_invariant
    (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (older : ExactThrough (G := G) (root := root) (r.stateAt a) h ∧ Reciprocal G (r.stateAt a))
    (closed : CompletedAt r root h b) :
    ExactThrough (G := G) (root := root) (r.stateAt b) (h+1) ∧ Reciprocal G (r.stateAt b) :=
  ⟨root_completion_exact_next_layer run live span ready older.2 older.1 closed,
    root_completion_registers_parents run live span ready older.2 older.1 closed⟩
```

#### root_completion_registers_parents

Both old parents and newly installed parent ports are registered by the closure.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseInvariant.lean#L28)

```lean
/-- The actual same-phase reply at the discovering endpoint records every
new parent edge. Thus the root's global completion preserves reciprocal tree
registration, in addition to closing the next exact minimum-hop layer. -/
theorem root_completion_registers_parents (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} (span : a ≤ b)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (reciprocal : Reciprocal G (r.stateAt a))
    (oldExact : ExactThrough (G := G) (root := root) (r.stateAt a) h)
    (closed : CompletedAt r root h b) :
    Reciprocal G (r.stateAt b) := by
  intro e parent
  cases known : (node (r.stateAt a) (G.target e)).depth with
  | some d =>
    have oldParent := (known_parent_constant run span known).symm.trans parent
    exact child_registration_persists run span (reciprocal e oldParent)
  | none =>
    obtain ⟨j,_,tag,u,discovered,unseen,depth⟩ := parent_installation_event run parent
    have exactAtClose := root_completion_exact_next_layer run live span ready reciprocal oldExact closed
    obtain ⟨bound,correct⟩ := (exactAtClose (G.target e) (tag+1)).mp depth
    have next : tag = h := by
      by_contra notSame
      have earlier : tag+1 ≤ h := by omega
      have was := (oldExact (G.target e) (tag+1)).mpr ⟨earlier,correct⟩
      rw [known] at was
      contradiction
    subst tag
    obtain ⟨_,d,sourceDepth,targetDepth⟩ := actual_parent_depth run b parent
    have same : d = h := Nat.succ.inj (Option.some.inj (targetDepth.symm.trans depth))
    subst d
    obtain ⟨_,exactSource⟩ := (exactAtClose (G.source e) h).mp sourceDepth
    have oldSource := (oldExact (G.source e) h).mpr ⟨le_rfl,exactSource⟩
    have inTree := recorded_in_known_tree run reciprocal oldSource (Nat.le_refl h)
    have before := root_entry_has_no_later_phase run ready
    obtain ⟨k,beforeRoot,active,t,completion⟩ :=
      root_completion_covers_known_tree run live before closed inTree
    obtain ⟨p,entered,_,_,_,entry,_⟩ := active_has_activation run active
    have after : a ≤ p := phase_entry_after run (before (G.source e)) entry
    have frontier := depth_persists run after oldSource
    have eligible : searchEligible G (G.source e) (node (r.stateAt p) (G.source e)) e := by
      refine ⟨rfl,?_⟩
      intro omitted
      rw [← G.target_reverse e] at omitted
      obtain ⟨_,g,shallower,sourceValue⟩ := actual_parent_depth run p omitted
      rw [G.source_reverse] at shallower
      rw [G.target_reverse,frontier] at sourceValue
      have atEnd := depth_persists run (entered.le.trans beforeRoot) shallower
      have smaller : h = g+1 := Option.some.inj sourceValue
      have same := Option.some.inj (atEnd.symm.trans depth)
      omega
    have registered := frontier_registers_discovery run live entered entry frontier completion
      active eligible discovered unseen
    exact child_registration_persists run beforeRoot registered
```

#### root_entry_has_no_later_phase

When the root advances to h no other stamp exceeds h.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseOrigin.lean#L223)

```lean
/-- At a real root phase-entry boundary the global stamp premise of the
next-ball lemma follows from execution, rather than a supplied schedule. -/
theorem root_entry_has_no_later_phase (run : r.IsExecution (network G root)) {a h : Nat}
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∀ i, stamp (node (r.stateAt a) i) ≤ h := by
  intro i
  have exactStamp : stamp (node (r.stateAt a) root) = h := by
    simpa [PhaseClockOK,ready] using actual_clock_ok run a root
  exact (root_stamp_dominates run a i).trans exactStamp.le
```

#### root_finish_certifies_shortest_hops

A clear flag at the actual terminal close makes the old hop ball closed under all rooted walks.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSDiscoveryFlag.lean#L352)

```lean
/-- Closing a phase into the terminal mode certifies exact shortest hop
distances for every reachable vertex, without a supplied diameter. -/
theorem root_finish_certifies_shortest_hops (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} {t : Config Node Edge}
    (hit : r.events.get? b = some (.internal root .complete,t))
    (active : (node (r.stateAt b) root).mode = .active h)
    (finished : (node t root).mode = .done) :
    ∀ i d, (node (r.stateAt b) i).depth = some d ↔ i ∈ frontier G root d := by
  obtain ⟨_,_,_,j,_,move⟩ := actor_step (run.2 _ _ _ hit)
  change closeLayer G root root j (node (r.stateAt b) root) (node t root) at move
  simp only [closeLayer,ite_true] at move
  have clear : (node (r.stateAt b) root).found ≠ true := by
    intro found
    rw [ite_eq_left found] at move
    rw [move] at finished
    cases finished
  let closed : CompletedAt r root h b := ⟨active,t,hit⟩
  have empty : ¬ ∃ i, i ∈ frontier G root (h+1) := fun discovered =>
    clear ((root_discovery_flag_exact run live closed).mpr discovered)
  have steady : ball G root (h+1) = ball G root h := by
    ext i
    constructor
    · intro member
      by_contra unseen
      obtain ⟨d,bound,witness⟩ := member
      have endLayer : d = h+1 := by
        by_contra wrong
        exact unseen ⟨d,by omega,witness⟩
      subst d
      exact empty ⟨i,witness,fun n shorter walk => unseen ⟨n,Nat.le_of_lt_succ shorter,walk⟩⟩
    · intro old
      exact ball_mono G root old (Nat.le_succ h)
  have exactState := (every_root_completion_exact run live closed).1
  intro i d
  constructor
  · exact fun stored => ((exactState i d).mp stored).2
  · intro shortest
    have known := unchanged_ball_complete G root h steady shortest.1
    obtain ⟨g,bound,witness⟩ := known
    have limited : d ≤ h := (Nat.le_of_not_gt (fun shorter => shortest.2 g shorter witness)).trans bound
    exact (exactState i d).mpr ⟨limited.trans (Nat.le_succ h),shortest⟩
```

#### root_finish_time_of_negligible_local_commands

Fix both the event clock and delivery cap and allow arbitrarily small begin and completion caps on that clock.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSTerminationClock.lean#L100)

```lean
/-- The ideal-local-time specialization. If the same event clock admits
arbitrarily small positive begin and completion deadlines, the local
command term vanishes. This uses a fixed clock and a fixed wire-service cap. -/
theorem root_finish_time_of_negligible_local_commands
    (run : r.IsExecution (network G root)) (live : NoStops r)
    {delta : ℝ≥0} (delivery : PendingDeliveryCap G r time delta)
    (ideal : ∀ ell : Duration, ∃ limits : (tasks G root).Task → Option Duration,
      r.Admissible (tasks G root) limits time ∧
      limits (clockCommandTask G root root .begin) = some ell ∧
      ∀ i, limits (clockCommandTask G root i .complete) = some ell)
    {b H : Nat} (finish : RootFinishesAt r root b H) :
    time (b+1) ≤ (↑(H+1) : ℝ≥0) * ((↑(H+1) : ℝ≥0)+1) * delta := by
  let m : ℝ≥0 := (↑(H+1) : ℝ≥0)
  let base := m*(m+1)*delta
  let factor := m*(m+3)/2
  change time (b+1) ≤ base
  by_contra! large
  let gap := time (b+1)-base
  have positive : 0 < gap := tsub_pos_of_lt large
  have divisor : 0 < factor+1 := by positivity
  let ell : Duration := ⟨gap/(factor+1),div_pos positive divisor⟩
  obtain ⟨limits,clock,beginCap,completeCap⟩ := ideal ell
  have actual : CompletedAt r root H b := by
    obtain ⟨active,t,event,_⟩ := finish
    exact ⟨active,t,event⟩
  have due := root_completion_within_cumulative_budget run live clock delivery beginCap completeCap actual
  have expand : phaseSeriesBudget (H+1) delta ell.val = base+factor*ell.val := by
    simp only [phaseSeriesBudget,base,factor,m]
    ring
  rw [expand] at due
  have below : factor*ell.val < gap := by
    change factor*(gap/(factor+1)) < gap
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ divisor).mpr
    have more : factor < factor+1 := lt_add_one _
    simpa [mul_comm] using mul_lt_mul_of_pos_right more positive
  have sum : base+gap = time (b+1) := add_tsub_cancel_of_le large.le
  exact (not_lt_of_ge due) (sum ▸ add_lt_add_right below base)
```

#### root_flag_certifies_new_layer

The witnessed discovery belongs to the next minimum-hop layer.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSDiscoveryFlag.lean#L198)

```lean
/-- A positive root flag certifies a vertex whose minimum-hop distance is
exactly the new layer. -/
theorem root_flag_certifies_new_layer (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (closed : CompletedAt r root h b)
    (found : (node (r.stateAt b) root).found = true) :
    ∃ i, i ∈ frontier G root (h+1) := by
  obtain ⟨j,earlier,e,t,discovery,unseen⟩ := active_found_has_discovery run live closed.1 found
  have depth := received_search_discovery run live discovery
  rw [unseen,← Path.poststate discovery] at depth
  have atClose := depth_persists run earlier depth
  exact ⟨G.target e,((every_root_completion_exact run live closed).1 _ _ |>.mp atClose).2⟩
```

#### root_stamp_dominates

Every recorded phase traces to an actual earlier root begin.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseOrigin.lean#L206)

```lean
/-- No node has started a later phase than the root. This includes idle
and finished nodes that retain their last phase stamp. -/
theorem root_stamp_dominates (run : r.IsExecution (network G root)) (k : Nat) (i : Node) :
    stamp (node (r.stateAt k) i) ≤ stamp (node (r.stateAt k) root) := by
  cases eq : stamp (node (r.stateAt k) i) with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨j,bound,h,active,value⟩ := recorded_stamp_activation run i (Nat.zero_lt_succ n) eq
    obtain ⟨b,prior,_,_,entry⟩ := active_phase_started_at_root run active
    have rootStamp : stamp (node (r.stateAt (b+1)) root) = h+1 := by
      rw [entry]
      unfold startLayer
      split <;> rfl
    change n.succ ≤ _
    rw [value,← rootStamp]
    exact actual_stamp_mono run root (prior.trans_le bound)
```

#### roundDuration

Each layer contributes two service intervals and one local completion interval.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClockBound.lean#L17)

```lean
def roundDuration (levels : Nat) (delta ell : ℝ≥0) : ℝ≥0 :=
  (↑(levels+1) : ℝ≥0) * (delta+delta+ell)
```

#### roundDuration_succ

The single-layer contribution accounts for one command propagation and one return.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseClockBound.lean#L20)

```lean
theorem roundDuration_succ (levels : Nat) (delta ell : ℝ≥0) :
    roundDuration (levels+1) delta ell =
      delta + roundDuration levels delta ell + delta + ell := by
  simp only [roundDuration,Nat.cast_add,Nat.cast_one]
  ring
```

#### search_receive_count_le_one

Every counted occurrence is a delivery of a search tag on that directed port.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSSearchCost.lean#L142)

```lean
theorem search_receive_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (deliveredOn e isSearch) k ≤ 1 := by
  apply count_at_most_one_of_unique r (deliveredOn e isSearch)
  · intro act
    cases act <;> simp [deliveredOn]
    split <;> decide
  · intro _ _ _ _ _ _ left right a b
    obtain ⟨_,rfl⟩ := search_receive_marker a
    obtain ⟨_,rfl⟩ := search_receive_marker b
    exact search_receive_once_per_port run left right
```

#### search_receive_once_per_port

Matching actual sends and receipt ranks rule out a duplicate delivery across phases.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSSearchCost.lean#L35)

```lean
/-- At most one actual search is delivered on a directed port across
all phases. -/
theorem search_receive_once_per_port (run : r.IsExecution (network G root))
    {e : Edge} {a b h j : Nat} {s t : Config Node Edge}
    (first : r.events.get? a = some (.receive e (.search h),s))
    (second : r.events.get? b = some (.receive e (.search j),t)) : a = b := by
  obtain ⟨i,_,u,sendA,_⟩ := PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run first
  obtain ⟨k,_,v,sendB,_⟩ := PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run second
  have same := search_send_once_per_port run sendA sendB
  subst k
  have tags : h = j := by
    have left := actual_search_send_depth run sendA
    have right := actual_search_send_depth run sendB
    exact Option.some.inj (left.symm.trans right)
  subst j
  exact probe_receive_unique run .search first second
```

#### search_send_count_le_one

Two matching search labels on the same directed port cannot occupy different global indices.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSSearchCost.lean#L131)

```lean
theorem search_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (sentOn e isSearch) k ≤ 1 := by
  apply count_at_most_one_of_unique r (sentOn e isSearch)
  · intro act
    cases act <;> simp [sentOn]
    split <;> decide
  · intro _ _ _ _ _ _ left right a b
    obtain ⟨_,rfl⟩ := search_send_marker a
    obtain ⟨_,rfl⟩ := search_send_marker b
    exact search_send_once_per_port run left right
```

#### start_layer_waiting

A frontier waits for answers from search ports. An interior process waits for returns from its child ports.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSBarrier.lean#L24)

```lean
/-- The obligations set by a phase start are exactly the outgoing frontier
searches or the phase announcements to the existing children. -/
theorem start_layer_waiting (h : Nat) (s : Local Edge) (i : Node) (e : Edge) :
    (waiting .search (startLayer G i h s) e = true ↔
      s.depth = some h ∧ searchEligible G i s e) ∧
    (waiting .child (startLayer G i h s) e = true ↔
      s.depth ≠ some h ∧ childPort G i s e) := by
  by_cases frontier : s.depth = some h <;> simp [startLayer, waiting, frontier]
```

#### tasks

Each outgoing port, each internal command, each output, and each FIFO delivery has its own task class.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSModel.lean#L243)

```lean
abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root) :=
  PointToPoint.tasks (endpoints G root) (processTasks G root)
```

#### terminal_node_implies_root_terminal

An actual nonroot finish follows a FIFO notification sent by a node that was already terminal.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSFinishOrigin.lean#L213)

```lean
/-- Every actual terminal endpoint has the root's terminal state in its
causal past, through actual finish-message sends and deliveries. -/
theorem terminal_node_implies_root_terminal (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} (done : (node (r.stateAt k) i).mode = .done) :
    (node (r.stateAt k) root).mode = .done := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases atRoot : i = root
    · simpa [atRoot] using done
    · cases k with
      | zero =>
        have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
        simp [init,start,atRoot] at done
      | succ k =>
        have carry {j : Nat} {v : Node} (before : j < k+1) (finished : (node (r.stateAt j) v).mode = .done) :
            (node (r.stateAt (k+1)) root).mode = .done :=
          done_persists run before.le (ih j before finished)
        by_cases prior : (node (r.stateAt k) i).mode = .done
        · exact carry (Nat.lt_succ_self _) prior
        · cases hit : r.events.get? k with
          | none => exact (prior (by simpa [Path.stateAt,hit] using done)).elim
          | some event =>
            obtain ⟨a,t⟩ := event
            have move := run.2 _ _ _ hit
            rw [Path.poststate hit] at done
            by_cases here : actor G a = i
            · subst i
              obtain ⟨e,rfl⟩ := nonroot_finishes_only_on_receive (actor_step move) atRoot prior done
              obtain ⟨j,earlier,u,sent,_⟩ :=
                PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run hit
              obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ sent)
              change (node (r.stateAt j) (G.source e)).pending e = .finished :: tail at head
              have loaded : Frame.finished ∈ (node (r.stateAt j) (G.source e)).pending e := by
                rw [head]
                exact List.mem_cons_self
              exact carry (earlier.trans (Nat.lt_succ_self _)) (queued_finished_requires_done run j (G.source e) e loaded)
            · exact (prior (by rwa [other_endpoint move here] at done)).elim
```

#### terminal_phase_caps_all_stamps

The root stamp dominates all node stamps and stays fixed after its terminal completion.

[Lean source](../DistributedAlgorithms/IOA/AsyncLayeredBFSPhaseLimit.lean#L77)

```lean
/-- Across the entire execution, including terminal notification, all
phase stamps are bounded by one plus the root's terminal phase index. -/
theorem terminal_phase_caps_all_stamps (run : r.IsExecution (network G root))
    {b h : Nat} (finish : RootFinishesAt r root b h) (k : Nat) (i : Node) :
    stamp (node (r.stateAt k) i) ≤ h+1 := by
  have active := finish.1
  have equal := active_stamp run active
  apply (root_stamp_dominates run k i).trans
  by_cases prior : k ≤ b
  · exact (actual_stamp_mono run root prior).trans equal.le
  · obtain ⟨_,t,hit,done⟩ := finish
    have rootDone : (node (r.stateAt (b+1)) root).mode = .done :=
      (congrArg (fun s => (node s root).mode) (Path.poststate hit)).trans done
    have upper : stamp (node (r.stateAt (b+1)) root) ≤ h+1 := by
      by_contra! larger
      have rise : stamp (node (r.stateAt b) root) < stamp (node (r.stateAt (b+1)) root) := by
        rwa [equal]
      obtain ⟨g,next⟩ := (actual_clock_step run b root (actual_clock_ok run b root)).2.2.2 rise
      rw [rootDone] at next
      cases next
    exact (stamp_fixed_once_done run (Nat.lt_of_not_ge prior) rootDone).le.trans upper
```

#### unchanged_ball_complete

If a complete expansion adds nothing, then every rooted walk stays within the discovered set.

[Lean source](../DistributedAlgorithms/IOA/LayeredBFSReference.lean#L91)

```lean
/-- Stabilization of the hop ball at consecutive layers implies that
every vertex reachable from the root already belongs to that ball. -/
theorem unchanged_ball_complete (depth : Nat) (finished : ball G root (depth+1) = ball G root depth)
    {i : Node} {h : Nat} (walk : HopWalk G root i h) : i ∈ ball G root depth := by
  induction walk with
  | zero => exact ⟨0,Nat.zero_le _, .zero⟩
  | @extend e previous _ ih =>
    obtain ⟨k,limited,prior⟩ := ih
    rw [← finished]
    exact ⟨k+1,Nat.succ_le_succ limited,.extend (e := e) prior⟩
```

# Chapter 6 · Agreement despite faulty processes

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

The fault model, topology, population and number of rounds constrain agreement.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/6"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 610 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[6.1 · Stopping failures](#section-6-1) · [6.2.1 · Full-set flooding consensus](#section-6-2) · [6.2.2 · Reducing communication](#section-6-3) · [6.2.3 · Exponential information gathering under stopping faults](#section-6-4) · [6.2.4 · Byzantine agreement with authentication](#section-6-5) · [6.3.1 · Three executions and two indistinguishable views](#section-6-6) · [6.3.2 · Agreement with unsigned information trees](#section-6-7) · [6.3.3 · Companion: the original paper’s two-round reduction](#section-6-8) · [6.3.3 · Textbook candidate and plurality reduction](#section-6-9) · [6.3.4 · ConsistentBroadcast (Theorem 6.24)](#section-6-10) · [6.3.4 · PolyByz (Theorem 6.25)](#section-6-11) · [6.4 · Population lower bound for unauthenticated agreement](#section-6-12) · [6.5 · Necessary vertex connectivity](#section-6-13) · [6.5 · Reliable transmission from disjoint-path certificates](#section-6-14) · [6.5 · Connectivity and Menger certificates](#section-6-15) · [6.5 · Local multiplexed transmission](#section-6-16) · [6.5 · Compiling repeated rounds and transferring correctness](#section-6-17) · [6.5 · Concrete EIG and graph solvability](#section-6-18) · [6.6 · Weak validity with two processes](#section-6-19) · [6.6 · Why one fault defeats three processes](#section-6-20) · [6.6 · How many processes does weak agreement need?](#section-6-21) · [6.6 · Can a small vertex cut defeat weak agreement?](#section-6-22) · [6.7 · Why can the last crash cost a round?](#section-6-23) · [6.8 · Sources and proof history](#section-6-24) · [6.9 · Exercise concordance](#section-6-25) · [6.9 · Following the hidden input](#section-6-26) · [Chapter 6 reading map · §§6.1–6.9](#section-6-27)

<a id="section-6-1"></a>

## 6.1 · Stopping failures

[Chapter 6 reading map · §§6.1–6.9](#section-6-27) · [Exercise inventory](#section-6-25)

For FloodSet on a synchronous complete network, at most f<n processes stop permanently. In its crash round a sender may emit only some of its packets. It is silent afterwards. Surviving nodes update from old sets that actually arrive. If all processes start with one common input, every decision must equal it. Stopping agreement compares every decision, including a decision by a process that later stops. An unsigned Byzantine sender can give different reports to different recipients. Strong Byzantine agreement compares honest decisions and requires the common honest input whenever honest inputs are unanimous. In §6.2.4 the shared source signs the inputs. With authentication, the textbook requires validity when every process starts with only the same signed value. Weak validity forces the input only in a failure-free unanimous run. See §§6.4 and 6.6 for the respective population assumptions. Exercise 6.1 (p. 153) calls the changed condition validity, then describes agreement among nonfaulty processes. The model discussion on p. 102 identifies the change as restricting agreement to permanent survivors. In the binary replay theorem, survivors agree across decision times. When the survivors’ inputs are unanimous, every survivor decision has that value. If all initial bits agree, extending the execution through a decision boundary proves validity even for a process that later stops. Exercise 6.2 adds a simultaneous-decision hypothesis for full stopping agreement. [Stopping execution replay](chapter-06.en.md#stopping-replay) · [Decisions before a crash](chapter-06.en.md#stopping-prefix) The general transfer preserves the original value type and the fixed graph. It covers the connected undirected graphs of §6.1. [Stopping decisions on a fixed graph](chapter-06.en.md#graph-stopping) Under the per-execution same-round hypothesis, every stopping decider agrees, including one that later crashes. [Uniform stopping agreement](chapter-06.en.md#simultaneous-stopping)

<a id="section-6-2"></a>

## 6.2.1 · Full-set flooding consensus

A sender can stop after sending its private value to only one survivor, so survivors may initially disagree about which values exist. A clean round among the first f+1 brings every survivor to one union. That equality persists until the singleton-or-default decision at f+1. At most (f+1)n(n−1) packets are emitted. Communication reductions, EIG and Byzantine faults are treated separately. [MIT 6.852J, class 4](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/c7d84af00dee6d548c959b4dfc418614_MIT6_852JF09_lec04.pdf#page=17). The checked cost counts emitted packets. A bit total would also need an encoding of values and sets. Exercise 6.30 (printed p. 157) asks how decision time changes when fewer processes fail. Keep flooding after deciding. At completed round r an updating receiver counts its missing incoming packets, skipping its own port. Call this count m. It can decide when r ≥ m + 2 or at the ordinary deadline f + 1. Every process that stopped before the current round is missing. If every one of the preceding r − 1 rounds had a crash, the receiver would be missing at least r − 1 distinct senders. Passing the early test therefore certifies a previous clean round. From that round onward the sets at live processes agree and stay fixed. With d actual crashes every permanent survivor decides by min(d + 2, f + 1). For positive d this is at most 3d. With no crashes the bound is two rounds, or one if f = 0. This covers stopping agreement, including decisions by processes that later crash. For Byzantine faults, the rotating-king construction gives a three-round phase and a deadline of 3(d + 2). [Byzantine early decision](chapter-06.en.md#byzantine-early-decision) [early_stopping_consensus](../DistributedAlgorithms/EarlyStopping.lean#L322) · [Lynch, MIT 6.852, problem 2](https://courses.csail.mit.edu/6.852/05/handouts/handout8.pdf). In Lemma 6.2 (p. 104, Exercise 6.3), start at any boundary r where all live processes hold the same values. A process still live after the next round retains those values. Each message it receives came from a sender live at r, so even a partial send in a crash round adds only values already present. Induction gives agreement at every boundary from r through f+1, including r itself. At each boundary the comparison uses the processes live there. Their lists may store the same values in different orders. [exercise_6_3](../DistributedAlgorithms/StoppingAgreement.lean#L84).

<a id="section-6-3"></a>

## 6.2.2 · Reducing communication

Each process broadcasts its own value once. If it later learns a different value, it may forward one such witness in the next round before the deadline. Under the same inputs and pattern of partial crash-round sends, both algorithms choose the same decision at f+1. The proof counts at most 2n(n−1) one-value transmissions. Three nonfaulty processes with three different inputs and f=2 give 12 sends through the deadline, compared with 18 for full-set flooding. [MIT 6.852J, class 4](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/c7d84af00dee6d548c959b4dfc418614_MIT6_852JF09_lec04.pdf#page=22). In Lynch’s §6.2.2 (pp. 106–107), OW counts all values a process has learned. If ports 0 and 1 deliver values 0 and 1 together to a process with input 2, its OW contains all three even though it selects only 0 to forward. [learned](../DistributedAlgorithms/OptFloodSet.lean#L26) records all processed packets. Lemma 6.5 transfers the full sender set across a processed FloodSet message. Lemma 6.6 explains how OptFloodSet can prune messages. A singleton sender’s value reaches the updating receiver, and diversity at the sender implies diversity at that receiver. This also holds when a sender active at the start stays silent according to its protocol. A crash can instead drop a due relay and leave the receiver with just one value. Under matching inputs, stops and crash-round port choices, Lemma 6.7 includes every learned value in the full set, with equality by membership when the full set is a singleton. The comparison covers every process from boundary 0 through f+1, including frozen states. Exercise 6.8 asks for the proofs of these three lemmas. Main-text Lemma 6.8 proves the converse diversity implication. For Lemma 6.9 both runs use the same round index and expose the same decision at f+1, including absence of a decision before the deadline. The stored arrival round identifies only the first conflicting receipt. [lemma_6_5_full_delivery](../DistributedAlgorithms/OptFloodSet.lean#L122) · [lemma_6_6_sparse_propagation](../DistributedAlgorithms/OptFloodSet.lean#L153) · [lemma_6_7_learned_subset_full](../DistributedAlgorithms/OptFloodSet.lean#L212) · [diverse_of_full](../DistributedAlgorithms/OptFloodSet.lean#L234) · [observation_matches_full](../DistributedAlgorithms/SparseCorrespondence.lean#L245) · [messages_bound](../DistributedAlgorithms/SparseTraffic.lean#L107).

<a id="section-6-4"></a>

## 6.2.3 · Exponential information gathering under stopping faults

Process 0 stops after sending only to process 1. Process 2 has an empty [0] slot, yet it reads 0’s input at [0,1] from 1’s bundle in the next round. In general, a history of actual receipts explains each populated slot. Conversely, a value first discovered by full-set flooding has a path of distinct senders that installs it in the tree. The two decisions coincide under the same failures. Each ordered pair of different processes carries at most one bundle per round, with at most (n−1)^h reports per bundle in zero-based round h. [MIT lecture 4](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/c7d84af00dee6d548c959b4dfc418614_MIT6_852JF09_lec04.pdf#page=25). Lynch’s Lemmas 6.11–6.13 (§6.2.3, pp. 111–114) follow the labels through the final trees. If [0,1] holds a value, its [0] parent is read at process 1. A receiver that wrote null during the update can account for it by an empty parent or a missed peer send. A stopped receiver may also have an unwritten slot even though its peer sent a packet. Every value at a process has a path there that omits that process. With at most f crashes, any two processes live after f+1 rounds have the same values. Their individual slots can still differ. Theorem 6.14 uses that agreement with the singleton-or-default decision rule. If all inputs are v, survivors decide v. A process that never stops observes its decision from f+1 onward. The packet bound counts all directed bundles emitted, including sends to stopped receivers. The entry bound counts empty reports too. Lemma 6.11 [lookup_root](../DistributedAlgorithms/StoppingTreeLookup.lean#L164) · [lemma_6_11_child_some](../DistributedAlgorithms/StoppingTreeLabels.lean#L63) · [finalDecoration](../DistributedAlgorithms/StoppingTreeLabels.lean#L84) · [lemma_6_11_null_parent_or_missed](../DistributedAlgorithms/StoppingTreeLabels.lean#L105). Lemma 6.12 [lemma_6_12_prefix](../DistributedAlgorithms/StoppingTreeLabels.lean#L130) · [lemma_6_12_origin](../DistributedAlgorithms/StoppingTreeLabels.lean#L142) · [lemma_6_12_omits_observer](../DistributedAlgorithms/StoppingTreeLabels.lean#L148). Lemma 6.13 [lemma_6_13_learned_values_agree](../DistributedAlgorithms/StoppingTreeLabels.lean#L161). Theorem 6.14 [agreement](../DistributedAlgorithms/StoppingTreeAgreement.lean#L126) · [termination](../DistributedAlgorithms/StoppingTreeAgreement.lean#L146) · [unanimous_validity](../DistributedAlgorithms/StoppingTreeAgreement.lean#L132). Traffic [packetMessages_bound](../DistributedAlgorithms/StoppingTreeTraffic.lean#L41) · [bundle_length_le_pow](../DistributedAlgorithms/StoppingTreeTraffic.lean#L106). In OptEIGStop (Lynch, pp. 114–115), each process first broadcasts its input under the empty root label. On first learning a different value, it may broadcast once more in the next round, through round f+1. It names the parent slot holding that value. A receiver appends the sender’s identifier. For example, if 0 sends only to 1 before stopping, 1 can relay the value at [0], and a receiver writes [0,1]. A local copy creates a slot without sending a peer packet. The implementation breaks simultaneous ties by sender-port order. Erasing each delivered label gives the OptFloodSet transmission on the same schedule. A singleton tree decides its root value, and a tree with conflicting values decides the default. With at most f crashes, all deadline decisions agree. Each process offers at most two broadcasts, for at most 2n(n−1) nonempty directed packets in total. Packets emitted to stopped peers still count. The parent label contains at most f identifiers. With b-bit values and fixed-width identifiers, Lynch gives O(n²(b+(f+1) log n)) bits. The Lean bounds count packets and identifiers per label. Label selection [update](../DistributedAlgorithms/OptEIGStop.lean#L58) · [lookup_child_iff](../DistributedAlgorithms/OptEIGStop.lean#L498) · [first_conflict](../DistributedAlgorithms/OptEIGStop.lean#L178) · [offered_parent](../DistributedAlgorithms/OptEIGStop.lean#L440) · [offer_on_first_conflict](../DistributedAlgorithms/OptEIGStop.lean#L561). Refinement [packet_projects](../DistributedAlgorithms/OptEIGStop.lean#L158) · [values_match_learned](../DistributedAlgorithms/OptEIGStop.lean#L262). Decisions [decision_matches_sparse](../DistributedAlgorithms/OptEIGStop.lean#L624) · [agreement](../DistributedAlgorithms/OptEIGStop.lean#L635) · [unanimous_validity](../DistributedAlgorithms/OptEIGStop.lean#L640) · [termination](../DistributedAlgorithms/OptEIGStop.lean#L645). Communication [offerRounds_bound](../DistributedAlgorithms/OptEIGStop.lean#L656) · [messages_bound](../DistributedAlgorithms/OptEIGStop.lean#L714).

<a id="section-6-5"></a>

## 6.2.4 · Byzantine agreement with authentication

Lynch (§6.2.4, pp. 115–116) gives each honest process one input signed by a common source. A Byzantine process may start with several such values and send different reports to different peers. In each synchronous round, an honest EIGStop sender signs the eligible non-null decorations in its preceding tree layer. OptEIGStop signs its input and may later sign one first conflict. The signature binds the source credential and the ordered path. A receiver checks its port and the path depth and keeps the first valid decoration per label. Absent slots contribute no value. The send log interprets ideal signatures. Honest sends depend only on local state. For example, with two faulty processes among four, their length-two chain may deliver a foreign value to a single honest receiver in round two. That receiver can spread a conflict in round three. A new length-three chain must already contain an honest signature. Honest receivers decide their sole retained value or the default if they see conflicting values. With at most f static Byzantine identities and f < n, both variants give honest processes a common decision at f + 1. If every process, including each faulty one, initially holds only the signed value v, that decision is v. Otherwise honest processes can decide the same default while retaining different sets of values. Separately, designated-origin signed broadcast works for f<n. Running one broadcast per origin and voting preserves a unanimous honest input for n>2f. [Dolev–Strong](https://doi.org/10.1137/0212045) · [Aspnes, §3.3](https://cs.yale.edu/homes/aspnes/pinewiki/SynchronousAgreement.html). Signed messages [stock](../DistributedAlgorithms/SourceSignedEIGModel.lean#L64) · [localOut](../DistributedAlgorithms/SourceSignedEIGModel.lean#L107) · [valid](../DistributedAlgorithms/SourceSignedEIGModel.lean#L122) · [exact_prefix_emitted](../DistributedAlgorithms/SourceSignedEIGDelivery.lean#L264). Deadline argument [optimized_relay_once](../DistributedAlgorithms/SourceSignedEIG.lean#L102) · [conflict_spreads](../DistributedAlgorithms/SourceSignedEIG.lean#L132) · [agreement](../DistributedAlgorithms/SourceSignedEIG.lean#L213) · [singleton_validity](../DistributedAlgorithms/SourceSignedEIG.lean#L261) · [observe_before](../DistributedAlgorithms/SourceSignedEIG.lean#L272) · [observe_from](../DistributedAlgorithms/SourceSignedEIG.lean#L275) · [lateRelease](../DistributedAlgorithms/SourceSignedEIGExamples.lean#L68).

<a id="section-6-6"></a>

## 6.3.1 · Three executions and two indistinguishable views

Fix the first round to send each input and the second to relay the third party’s report. One execution forces a to decide 1 and another forces c to decide 0. In a third execution both honest observers retain their respective complete local views, so their decisions differ. The argument permits any deterministic local decision rule for these sends. The later four-node repair and three-node EIG split illustrate the particular tree algorithm.

<a id="section-6-7"></a>

## 6.3.2 · Agreement with unsigned information trees

Assume at most f static Byzantine identities, n>3f and reliable synchronous honest ports. Forward one level per round, then resolve the f+1-level tree from the leaves using strict majorities among eligible children. Labels ending in an honest sender preserve their common raw value. Every complete branch has such a prefix, yielding agreement at the root and validity for unanimous honest inputs. [MIT 6.852J, class 5](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf). In the whole-bundle model each eligible key occurs exactly once, in any order. A duplicate discards even other well-formed entries in that packet. Legitimate nulls can be relayed by honest nodes until the decision boundary. Defaulting them at that point yields the same root as the per-slot early-default model.

<a id="section-6-8"></a>

## 6.3.3 · Companion: the original paper’s two-round reduction

This route verifies the 1984 Turpin–Coan paper. In round two only perplexed senders issue a one-bit notification. Binary agreement on local alerts selects the fallback on true. On false, honest content processes keep their input and perplexed observers recover the strict majority among their locally unmarked senders. A binary protocol taking R rounds gives R+2 rounds overall. The textbook presentation on pp. 123–125 sends a candidate value or null in round two and uses a positive common vote to choose a locally most frequent non-null value. That version has its own reading path. [Turpin–Coan, §§2–3](https://groups.csail.mit.edu/tds/papers/Coan/TurpinCoan-ipl84.pdf).

<a id="section-6-9"></a>

## 6.3.3 · Textbook candidate and plurality reduction

Each receiver chooses a value reported at least n−f times, then broadcasts that optional candidate. A local quorum in the second round gives a true binary vote. A common true output selects the locally most frequent non-null candidate; false selects the fallback. With n>3f, honest candidates are unique and a true voter gives every honest observer the same strict plurality. The unsigned EIG composition decides at f+3. This route is separate from the 1984 paper companion. Exercise 6.22 and the separate §6.3.4 construction are outside this reduction. With seven processes and two faults the threshold is five. In the checked example one honest receiver gets five second-round reports of 0 and another gets only three. Their votes differ, but 0 is the most frequent non-null value at both. A common true bit selects 0; a common false bit selects the fallback 99. [Lynch, Distributed Algorithms, §6.3.3](https://www.educate.elsevier.com/book/details/9781558603486). In Exercise 6.30 (printed p. 157), time is measured until every honest process decides. On a complete synchronous network with 3f < n, each phase starts with the two candidate/plurality rounds. In the third round each process broadcasts its Boolean vote and the rotating king offers its local plurality, using a common fallback for an empty row. A receiver with more than f true flags keeps its own proposal. Otherwise it takes the king’s proposal. With n − f true flags it also records its first decision. If one honest process decides, at least n − f − d honest senders voted true, where d ≤ f is the actual fault count. Every honest receiver sees more than f flags, and a single honest true vote gives all of them the same plurality. An honest king also aligns all estimates, even if nobody decides in its phase. At least one of the first d + 1 distinct kings is honest. In the following phase unanimous estimates make all honest processes decide. The deadline is 3(d + 2) rounds, at most 9d for d ≥ 1 and at most six for d = 0. Processes continue sending after they decide. [early_decision](../DistributedAlgorithms/ByzantineEarly.lean#L397).

<a id="section-6-10"></a>

## 6.3.4 · ConsistentBroadcast (Theorem 6.24)

For n>3f with at most f static Byzantine faults, a tag binds its origin, start round r and payload. A good origin’s INIT is accepted by all honest receivers by r+1. A silent good origin’s tag is never accepted. Even with a faulty origin, one honest acceptance implies all honest receivers accept by the following round. The four-process construction for Exercise 6.25 postpones first acceptance arbitrarily while preserving that one-round relay. For one tag there are at most n−1 honest INIT copies and (n−m)(n−1) honest ECHO copies for m actual faults. Cross-tag PolyByz costs are tracked separately. [Srikanth–Toueg](https://cseweb.ucsd.edu/classes/wi09/cse223a/srikanthTouegNew.pdf).

<a id="section-6-11"></a>

## 6.3.4 · PolyByz (Theorem 6.25)

On a complete synchronous network with n>3f and m≤f static Byzantine identities, PolyByz runs f+1 stages s=0,…,f. Every tag carries the same positive payload (represented by Unit), its origin and designated round 2s+1. Honest input-1 processes start in stage 0. At s>0, an honest process that has never initiated starts exactly when it knows at least f+s distinct origins by boundary 2s. Several accepted tags from one origin count once, including the local self-tag. Theorem 6.24 supplies per-tag delivery and one-round relay; no future tag is read when deriving an activation. Honest origins initiate at most once. Agreement and validity for unanimous honest inputs hold at the latched deadline D=2(f+1), with decision 1 exactly when at least 2f+1 distinct origins are known. This includes n=1,f=0. The book states cubic communication for this construction: [Lynch, §6.3.4, pp. 127–129, Theorem 6.25](https://www.educate.elsevier.com/book/details/9781558603486). Our measured costs distinguish honest high-level calls, individual tagged physical copies and envelopes. Calls are at most n−m. Traffic-bearing tags are at most (n−m)+m(f+1); the individual-copy bound is ((n−m)+m(f+1))(n−m+1)(n−1), and traffic_cubic_if_bearing requires trafficBearing≤n. Repeated faulty tags refute an unconditional cubic bound for that individual-copy convention: no_uniform_cubic provides arbitrarily large counterexamples to every constant coefficient. For n=7,f=m=2, six faulty tags cause 180 honest ECHO copies. PolyByzBundles proves a concrete implementation convention: combine all INIT/ECHO reports sharing a physical sender, receiver and absolute round into one variable-length envelope; send nothing for an empty list and stop honest reports after D. Faulty packet lists, including invalid tags and duplicates, pass through unchanged. Every admissible per-tag projection through D is preserved, and self-copy remains locally available. The actual honest nonself envelope count is at most 2(f+1)n(n−1)≤n³, without a bound on traffic-bearing tags. The repeated-fault example uses 90 envelopes. This is an explicit bundling implementation of the cubic envelope metric, not a source attribution of that transport convention to the book. No bit bound is proved; an encoding and size analysis are needed. Exercises 6.27 and 6.28 ask for a schedule attaining the deadline and for alternative thresholds.

<a id="section-6-12"></a>

## 6.4 · Population lower bound for unauthenticated agreement

Assume a complete synchronous network, identified point-to-point ports and at most f static Byzantine faults. Protocol state and message types are unrestricted, and methods may depend on identity and round. Each honest process must decide at some finite boundary; honest decisions agree even at different times, and unanimous honest inputs determine the result. Lemma 6.26 constructs three normal executions by replaying actual boundary messages of a six-copy cycle and preserving full local states at every round. This rules out three processes tolerating one fault. For 3≤n≤3f, partition identities by p mod 3 into three nonempty blocks, each of size at most f. Three simulators maintain owned states and send matrices indexed by original sender and receiver. Every reduced run lifts to an original run within the fault budget, preserving honest states and all three consensus obligations. This contradicts the three-process result. The n=2 case uses a separate replay of a fault-free mixed-input run. Consequently, solvability requires n>3f when n≥2. The n=1 case is outside this lower bound. The fixed two-round counterexample of §6.3.1 has its own reading route. Section 6.5 proves the necessary connectivity bound, protocol simulation and graph-solvability equivalence. Section 6.6 proves the two-process exception and the population and graph thresholds for weak agreement when n ≥ 3. [Section 6.7](chapter-06.en.md#section-6-23) proves the stopping-failure round lower bound. [Fischer, Lynch & Merritt](https://groups.csail.mit.edu/tds/papers/Lynch/FischerLynchMerritt-dc.pdf) · [MIT 6.852J, class 5](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf).

<a id="section-6-13"></a>

## 6.5 · Necessary vertex connectivity

Assume n≥2, symmetric adjacency, synchronous channels with identified immediate senders, and at most f static Byzantine faults. An arbitrary protocol may use identities and rounds; honest processes eventually decide, unanimous honest inputs determine the value, and honest decisions agree even at different times. Both send and receive sides mask nonedges while local self sends are preserved. Partition vertices into nonempty separated A and B and groups C and D of size at most f. In the doubled reference execution, only A–D edges cross copies. Two unanimous-input runs each fault D, and a mixed run faults C. Actual recipient-specific faulty replays preserve complete honest states at every round and transfer the opposite decisions of B0 and A1 into one admissible execution. For an arbitrary cut of size at most 2f, split its duplicate-free enumeration into a prefix of at most f and the remainder, and use surviving reachability to construct A and B. Solvability therefore requires n>3f and connectivity between every surviving pair after every deletion of at most 2f vertices, with at least two survivors. RobustConnectivity states this criterion explicitly; a separate numeric κ function has not been introduced. The singleton exception is proved separately. The necessary direction and the certified relay below are proved. The Menger bridge and generic protocol compiler follow below; the concrete EIG instance and graph characterization follow below. [Lynch, class 5, pp. 21–25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf).

<a id="section-6-14"></a>

## 6.5 · Reliable transmission from disjoint-path certificates

This component handles one transmission between known endpoints, using identified immediate ports and reliable synchronous honest edges. The configuration supplies 2f+1 valid simple directed paths with disjoint interiors, distinct honest endpoints and at most f faulty vertices. Each node stores an Option payload per route index; the source input enters only at initialization. In round r the scheduled predecessor sends its own old cache along hop r. The receiver parses only that round’s designated port: first matching tag wins and an empty match writes none. Unknown tags do not supply a matching payload. If the designated port has no matching tag, the scheduled write is still none and may overwrite an old some value. Other ports do not affect that slot; after the path has passed this vertex, later traffic cannot overwrite it. Hop induction and the path-length bound deliver on honest routes by n−1. Assigning a faulty internal witness to each bad route gives an injection into faulty vertices, so at most f routes are bad and at least f+1 destination slots equal the input. The decoder reads only f and these slots, treating none as a legitimate value, and returns the input at every t≥n−1. Every prefix has at most (2f+1)(n−1) actual honest report copies, including honest forwards of forged payloads. A silent input yields zero honest reports when faulty ports are silent too; this is sufficient, not necessary. Non-silent faulty ports can also yield zero honest reports if they cause no honest forwarding. No bit bound is asserted. Interior disjointness supports reliability; path-list injectivity is reserved for the Menger certificate, while repeated direct routes with distinct indices still work. Shared faulty interiors and repeated path vertices provide separate majority and deadline counterexamples. The separate bridge below derives path certificates from graph connectivity, and the all-channel component multiplexes tags within one window. Repeated windows and generic correctness transfer are supplied by the compiler below; the concrete EIG instance and graph characterization follow below. [Lynch, class 5, p. 22](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf).

<a id="section-6-15"></a>

## 6.5 · Connectivity and Menger certificates

Removing diagonal edges turns symmetric Boolean adjacency into a simple graph on the same Fin n. Boolean cut counts equal finite-set cardinalities; for surviving endpoints, waits and self hops erase to induced-graph reachability. Thus RobustConnectivity E k is equivalent to (k+1)-vertex connectivity, including k+2≤n. Instantiate external Menger at 2f+1 and take the actual walks’ supports to obtain valid, internally disjoint, distinct routes. Classical choice fixes the certificate from the graph, f and endpoints before quantifying over payloads, inputs and faulty executions. The existing relay proof then gives correct decoding after n−1 rounds and the all-prefix honest-report bound (2f+1)(n−1). The general selection is noncomputable; an explicitly supplied family is executable. The atlas shows direct proof dependencies between this project’s declarations, without expanding cslib-frontier, cslib or mathlib internals. The actual external Menger call appears in exists_config; pinned provenance and licenses are on the rights page. The generic compiler below supplies protocol simulation; the concrete EIG instance and graph characterization follow below.

<a id="section-6-16"></a>

## 6.5 · Local multiplexed transmission

Each node stores only its own cache row. Local sends order reports by virtual source, destination and route; the physical receiver comes from the current hop. Local updates read only that cache and the actual predecessor port, filtering the virtual channel before taking the first matching route tag; no match writes none. The good mask and arbitrary faulty lists occur only in execution semantics. Port, step and run proofs establish exact equality with each existing distinct-endpoint channel run, even for raw invalid routes. Valid internally disjoint routes, honest endpoints and at most f faulty vertices then yield reliable decoding after n−1 hops without a reliable-communication premise. Virtual self channels emit no network reports. Actual honest physical-list entries equal the sum of channel reports, giving n(n−1)(2f+1)(n−1) over every prefix when routes are valid. This is a report-copy bound for one window without resets, not an envelope or bit bound. The compiler below composes repeated windows and transfers protocol correctness. The concrete EIG instance and graph characterization follow below.

<a id="section-6-17"></a>

## 6.5 · Compiling repeated rounds and transferring correctness

For n≥2, the executable compiler takes an arbitrary identity- and round-dependent ByzantineLower.Protocol, decidable payload equality and explicit valid internally disjoint routes for each distinct ordered pair. The original state type need not have decidable equality. A local state contains only its base and its own relay row. At physical round rho, the virtual round is rho/(n−1) and the hop is rho mod (n−1)+1. The last hop updates caches before decoding; P.next uses those remote slots and its locally computed self slot, then initializes the next window from the new base. Physical self ports and nonedges are discarded even for faulty traffic. The actual masked execution determines an analytical virtual faulty transcript from each destination’s pre-reset decode; the local algorithm never reads that transcript or a global good mask. Window induction connects real ports to the existing relay, route certificates derive honest delivery, and virtual-time induction preserves every honest base state. Observations match at macro boundaries, including zero, and are absent between them. Solves therefore transfers to SolvesOn with unchanged inputs and fault budget, including per-observer eventual termination, cross-time agreement and honest-unanimity validity. A supplied virtual deadline R becomes R(n−1), without assuming persistent decisions. No uniform deadline is needed for general correctness. This construction implements the channel-simulation idea in Lynch’s lecture; the precise local cache protocol and clock proof are this project’s construction. The compiler is executable from supplied routes, while general Menger selection is noncomputable. The concrete EIG adapter and graph-solvability equivalence follow below. [Work through the physical traffic](chapter-06.en.md#window-traffic). [Lynch, class 5, connectivity sufficiency](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf).

<a id="section-6-18"></a>

## 6.5 · Concrete EIG and graph solvability

The local state is a path-labelled Option Bool tree. Each round sends its finite honestBundle; only the fresh distinct-name level changes, by a local parent copy for self and whole-packet parsing for a remote sender. Induction identifies every honest local tree with wholeHistory, with the sender/receiver transcript indices explicitly reversed. After virtual f+1 the depth-f+1 prefix is fixed, so resolving that same depth gives persistent observations equal to wholeObserve. Under n>3f, the existing whole-packet agreement and honest-unanimity theorems yield Solves for this actual protocol. Supplied valid internally disjoint routes give an executable compiled graph protocol and an observation at physical (f+1)(n−1); observations remain absent between macro boundaries. Menger separately chooses routes noncomputably from symmetric E and RobustConnectivity E (2f). Combining this witness with arbitrary-protocol necessity proves, for n≥2, existence iff n>3f and that connectivity condition. The existential state and message types range over Type 0; necessity assumes no decidable equality, while the witness’s finite-list Boolean message supplies it. Empty and singleton populations are outside the equivalence, and the singleton counterexample remains available. For the stopping-failure round bound, see [§6.7](chapter-06.en.md#section-6-23). The local EIG adapter and clock proofs are this project’s construction of the channel simulation sketched in Lynch’s class 5, pages 21–22. [Read the concrete construction](chapter-06.en.md#network-consensus).

Exercise 6.36 on p. 158 asks how much traffic the graph simulation generates. In this implementation a physical sender groups the reports for each neighbor into one envelope. Count one entry for each outer list element and one envelope for each nonempty list. The count includes a good relay forwarding a report supplied by a faulty predecessor and a good sender transmitting to a faulty recipient. A faulty sender can insert arbitrarily many raw entries into one envelope. The theorem measures honest sends.

For n ≥ 2, write L = n−1 and W = n(n−1)(2f+1)(n−1). Valid routes give at most W entries during a single window. For 0 ≤ k < L, the compiler’s actual cache at tL+k agrees with the single-window cache at offset k. The final send uses the old cache before the reset, so every completed window contributes its full prefix. After T complete windows and k additional hops, 0 ≤ k < L, the total is at most TW if k=0 and (T+1)W otherwise. Each nonempty envelope contains at least one report, and each physical round can use at most n(n−1) directed ports. At the EIG deadline (f+1)L, the entry bound is (f+1)W. A decision need not silence later windows. [Work through the physical traffic](chapter-06.en.md#window-traffic).

For Exercise 6.36 (p. 158), choose the following encoding. The physical link and round identify sender, recipient and time. Silence occupies zero bits. Each report begins with 1, followed by fixed-width virtual source, destination and route fields, least-significant bit first. Node fields have width w with n ≤ 2ʷ. The route field has width v with 2f+1 ≤ 2ᵛ. Choose an injective bit-string representation for payloads. Each represented bit b becomes the pair 1b. A 0 terminates the payload, and one final 0 terminates the nonempty envelope. Thus even an empty payload has a terminator. On an honest send the compiler constructs the tags from its scheduled channel and route. A relay may still carry the entire payload supplied by a faulty predecessor.

Let E count nonempty honest envelopes, A count honest report entries and S sum the lengths of their represented payloads. The exact bit count is E + (2 + 2w + v)A + 2S. If all represented payloads sent during the horizon have length at most b, each report costs at most 2 + 2w + v + 2b bits before the shared envelope terminator. Write L = n−1 and W = n(n−1)(2f+1)(n−1). For n ≥ 2 and valid routes, R complete windows cost at most RL·n(n−1) + RW·(2 + 2w + v + 2b). The EIG deadline uses R = f+1. To apply this bound to EIG, specify how a structured payload is represented and justify its size on relayed messages too. On the same three-node line with w = v = 2, let node 0 inject just one k-bit payload on route 1 for virtual channel 0→2. The honest forward on port 1→2 alone costs 9 + 2k bits by physical boundary 2. Varying k gives an unbounded cost with the graph, fault set and horizon fixed. [unbounded_relay](../checks/EncodedTraffic.lean#L67). [Count the encoded bits](chapter-06.en.md#encoded-traffic).

The physical port already tells the recipient where a transmission ends. Within that boundary the recipient can read three fixed-width fields, then read payload pairs 1b until the terminating 0. If any bits remain, the next record starts there. Even a record with zero-width fields and an empty payload consumes one bit. An empty frame decodes to zero reports. This framing preserves order, duplicate reports and empty payloads. A frame that ends inside a field or payload is incomplete.

Write A for the number of honest report entries, E for their nonempty envelopes and S for the total represented payload length over a physical prefix. The compact cost is (1 + 2w + v)A + 2S bits, saving A + E bits on exactly those sends. Every nonempty send saves at least two bits. Silence costs zero in either encoding. For R complete windows and represented payloads of at most B bits on all honest sends, the compact total is at most R·W·(1 + 2w + v + 2B), with W = n(n−1)(2f+1)(n−1), valid routes and n ≥ 2. At the EIG deadline take R = f+1. In the single-injection example with w = v = 2, the compact relay record takes 7 + 2k bits for a k-bit payload. Arbitrarily long forwarded data can still dominate the cost. This improves the number of bits on an already delimited port. The packet-level simulation takes the same hops and rounds. [Compare frame sizes](chapter-06.en.md#compact-framing).

<a id="section-6-19"></a>

## 6.6 · Weak validity with two processes

Suppose both processes start with true. Process 0 sends its input to process 1, but process 1 is faulty and sends nothing back. Process 0 treats the missing packet as false and decides false. Strong validity would force true because every honest input is true. Weak validity leaves the value free in this run: it forces the common input only when every process is honest and all inputs agree. Termination and agreement still apply to honest processes, including observations at different times. On the complete two-process network, each process sends its Boolean input to its peer in the first round, decides the conjunction of its own input and the received bit (default false), and keeps that decision. If both are honest, each computes the same conjunction. If only one is honest, its own decisions must still agree over time. With no honest process, there is no decision obligation. The proof covers every static fault mask, every recipient-specific faulty transcript, and every natural fault budget. There are zero honest sends before the first round and precisely one per honest process from then on, cumulatively. The two-process construction is an original example for the validity clause in Lynch’s lecture. The graph result below states its n ≥ 3 hypothesis explicitly. [Lynch, Class 5, Weak Byzantine Agreement](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=28). [Follow the two-process execution](chapter-06.en.md#weak-validity-boundary). Exercise 6.40 explicitly asks for the two-node link. The symmetric-graph equivalence in §6.6 assumes at least three processes. [WeakCorrect](../DistributedAlgorithms/WeakByzantine.lean#L12)

<a id="section-6-20"></a>

## 6.6 · Why one fault defeats three processes

Run the proposed protocol twice with every process honest. Give everyone false in the first run and true in the second. Process 0 must eventually decide in each run, and weak validity fixes its two decisions. Now repeat identities 0, 1 and 2 around a ring. Give one arc false and the other true. Make each arc long enough that its central copy of process 0 sees the corresponding uniform input throughout its own decision time. A message crosses at most one edge per round, so these two copies make opposite decisions. Yet every adjacent pair can run as the two honest processes of an ordinary triangle. The third identity sends each receiver the packet produced by its outer neighbor on the ring. This reproduces both honest states at every boundary. Termination gives a decision at each intermediate copy, and agreement equates neighboring decisions even when they occur at different times. Following the path between the centers forces the two opposite values to agree. This proves the three-process, one-fault case. The next proof applies this result to larger populations. [Lynch, Class 5, pp. 30–32](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=30) · [Trace the adjacent pair](chapter-06.en.md#weak-three-process-bound)

<a id="section-6-21"></a>

## 6.6 · How many processes does weak agreement need?

Assume a complete synchronous network with at least three processes. If n ≤ 3f, split the identities by their remainders modulo three. Each block has a representative and at most f members. A simulator runs the local steps for its block and exchanges packets containing the individual messages. One faulty simulator therefore induces at most f faulty original processes. When all three simulators are honest and start with the same bit, the lifted execution also satisfies both weak validity premises. Honest representatives have exactly the same decision events in both executions, including their times. A solution at size n would thus solve the impossible three-process, one-fault case. Conversely, EIG solves weak agreement when n > 3f. For example, six processes cannot tolerate two faults, while seven suffice. With two processes the previously proved one-round exchange works for every budget under this validity clause. [Lynch, Class 5, pp. 19–20](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=19) · [Weak agreement, pp. 28–32](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=28) · [Inspect the three-block proof](chapter-06.en.md#weak-population-bound)

<a id="section-6-22"></a>

## 6.6 · Can a small vertex cut defeat weak agreement?

Suppose removing at most 2f vertices separates A from B. Split the removed vertices into C and D, each small enough to be faulty. For the companion’s proof, arrange copies of the graph in sheets indexed by integers. A on sheet i reads D on sheet i−1, and D reads A on sheet i+1. Other adjacent groups, including C and D, exchange messages within their sheet. With D faulty, an ordinary execution can reproduce honest A and B on the same sheet. With C faulty, a second execution reproduces B there and A one sheet ahead. Agreement in these runs equates the decisions along any finite chain of sheets, at each process’s own decision time. Now give negative sheets input 0 and all other sheets input 1. A local state at boundary t depends only on sheets at distance at most t. Far enough on either side, A sees its corresponding failure-free unanimous execution through its decision time. Weak validity forces opposite decisions, contradicting the chain. This construction derives graph necessity for n ≥ 3. The graph EIG protocol gives the converse when n > 3f and deleting up to 2f vertices leaves every surviving pair connected. The complete two-process graph remains an exception under the stated validity clause. [Lynch, Class 5, pp. 21–25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=21) · [Weak agreement, pp. 28–32](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=28) · [Follow the graph-cut proof](chapter-06.en.md#weak-graph-connectivity)

<a id="section-6-23"></a>

## 6.7 · Why can the last crash cost a round?

Suppose every nonfaulty process could decide within f rounds, even if f processes can stop mid-send. Compare two failure-free executions, one with all inputs 0 and one with all inputs 1. Validity forces opposite decisions. To connect them, change one input at a time. When a sender’s state differs, first let it stop after sending all its nominal packets. Keep that stopping time fixed and remove one recipient at a time until the sender is silent. Add the deliveries back on the other side of the comparison. Changing one delivery can affect only its recipient’s new state. Each round of this construction spends at most one new crash. After f rounds, n ≥ f + 2 leaves a common survivor outside the exceptional identity. That survivor has the same local state and stored first decision in the neighboring executions. Agreement propagates the same decision along the chain, contradicting validity at its ends. So there is an admissible execution in which some nonfaulty process has yet to decide at boundary f. FloodSet in §6.2.1 reaches agreement by f + 1. [Lynch, Class 5, pp. 34–42](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=34) · [Follow the proof](chapter-06.en.md#stopping-round-lower-bound) The lower bound already uses validity only on the two failure-free unanimous binary inputs and compares decisions of permanent survivors. Applying the stopping lower bound to the replay adapter produces a Byzantine execution with at most f faulty identities and an honest process with no decision at any boundary from 0 through f, for n ≥ f + 2. Thus a solution can require at least f + 1 rounds. The witness uses only stopping behaviour on faulty peer ports. [byzantine_round_lower_bound](../DistributedAlgorithms/StoppingReplay.lean#L147) For the upper bound, §6.2.1 shows that all permanent survivors decide by min(d + 2, f + 1) rounds when d processes crash. [Early FloodSet decision](chapter-06.en.md#early-stopping) A related MIT exercise asks deciding processes to keep participating after an early decision. [Solves](../DistributedAlgorithms/StoppingRounds.lean#L105) · [Early-decision exercise](https://courses.csail.mit.edu/6.852/05/handouts/handout8.pdf)

<a id="section-6-24"></a>

## 6.8 · Sources and proof history

Lynch’s first-edition notes distinguish the origins of results from the proofs used to teach them. Pease, Shostak and Lamport established the resilience threshold on a complete network. Lamport, Shostak and Pease gave a recursive presentation of oral and signed messages. Dolev treated general network graphs. Fischer, Lynch and Merritt gave the indistinguishability arguments behind the population and connectivity proofs here. Turpin and Coan reduce multivalued agreement to binary agreement. The companion treats the original reduction and Lynch’s candidate/plurality variant separately. Srikanth and Toueg supply the consistent-broadcast idea used in PolyByz. The worst-case stopping bound and the response time on favorable runs are separate results. [First-edition contents](https://www.educate.elsevier.com/book/details/9781558603486) · [Author’s book page and errata](https://groups.csail.mit.edu/tds/distalgs.html) · [Lamport, Shostak and Pease](https://lamport.azurewebsites.net/pubs/byz.pdf) · [Fischer, Lynch and Merritt](https://groups.csail.mit.edu/tds/papers/Lynch/FischerLynchMerritt-dc.pdf) · [Turpin and Coan](https://groups.csail.mit.edu/tds/papers/Coan/TurpinCoan-ipl84.pdf) · [Srikanth and Toueg](https://cseweb.ucsd.edu/classes/wi09/cse223a/srikanthTouegNew.pdf)

<a id="section-6-25"></a>

## 6.9 · Exercise concordance

The first edition lists 46 numbered exercises on pp. 153–160. The author added two unnumbered questions after 6.5 and 6.13 in the second-printing errata (†). The status column records 12 theorems, 2 checked traces, 7 partial results, 24 open exercises and 3 research questions. The scope column identifies 6 exercises used in the main text, 11 covered within the stated limits, 28 further exercises and 3 research questions. Exercises 6.4 and 6.10 check one four-process execution apiece. [Follow the two traces](#section-6-26) · [Second-printing errata, pp. 154–155](https://groups.csail.mit.edu/tds/errata-second-printing.ps.gz)

The 28 further exercises are 6.5, 6.5 †, 6.6, 6.7, 6.9, 6.13, 6.13 †, 6.14, 6.18–6.24, 6.26–6.29, 6.31, 6.33, 6.34, 6.37, 6.38, 6.42–6.45. The research questions are 6.17, 6.32 and 6.46. Within the results used here, 6.8 leaves a separate proof for further study, 6.11 requires the raw slot’s layer to have been processed, 6.15 leaves the second simulation open, 6.16 leaves three path assertions open, and 6.36 leaves further framing optimizations open.

| Exercise | Status | Scope and result | Lean evidence |
| --- | --- | --- | --- |
| 6.1 | Theorem | Covered here · For any value type and protocol solving Byzantine agreement on the given graph, replay gives termination and cross-time agreement for permanent survivors. All-input unanimity fixes every stopping decision, even before a later crash. | [survivor_agreement](../DistributedAlgorithms/StoppingReplay.lean#L119) · [survivor_validity](../DistributedAlgorithms/StoppingReplay.lean#L128) · [exercise_6_1](../DistributedAlgorithms/StoppingPrefix.lean#L128) · [recorded_validity](../DistributedAlgorithms/StoppingPrefix.lean#L108) · [exercise_6_1](../DistributedAlgorithms/GraphStopping.lean#L267) · [recorded_validity](../DistributedAlgorithms/GraphStopping.lean#L252) |
| 6.2 | Theorem | Covered here · If all honest processes first decide in the same round within each admissible Byzantine run, every actual stopping decider agrees. The common round can vary between runs. Extending at the earlier first decision keeps both deciders alive. | [exercise_6_2](../DistributedAlgorithms/SimultaneousStopping.lean#L211) · [firstEvent_agreement](../DistributedAlgorithms/SimultaneousStopping.lean#L149) · [recorded_agreement](../DistributedAlgorithms/SimultaneousStopping.lean#L198) |
| 6.3 | Theorem | Main-text result · Agreement by membership at r implies agreement among the processes live at every r′ with r ≤ r′ ≤ f+1 (Lemma 6.2). | [exercise_6_3](../DistributedAlgorithms/StoppingAgreement.lean#L84) · [equalLiveSets_of_le](../DistributedAlgorithms/StoppingAgreement.lean#L77) · [equal_stable](../DistributedAlgorithms/StoppingAgreement.lean#L64) |
| 6.4 | Checked trace | Covered here · One checked four-process FloodSet trace, including the crash-round sends, successive sets and decisions. | [Four-process trace](../checks/StoppingExerciseTrace.lean) |
| 6.5 | Open | Further exercise · Construct a FloodSet execution in which deciding one round early fails. The general round lower bound and the four-process trace supply context. | — |
| 6.5 † | Open | Further exercise · Find the maximum number of distinct survivor decisions when FloodSet runs for only f rounds (added after 6.5, p. 154). | — |
| 6.6 | Open | Further exercise · Alternative rules and their full characterization | — |
| 6.7 | Open | Further exercise · Analyze FloodSet itself on incomplete graphs. Section 6.5 implements a separate simulation of complete-network ports. | — |
| 6.8 | Theorem | Main-text result · Lemmas 6.5–6.7 give full-set delivery, propagation on receipt or protocol silence, and same-schedule inclusion with equality for a singleton full set. These three proofs supply the chapter argument. An independent exercise proof is left for further study. | [lemma_6_5_full_delivery](../DistributedAlgorithms/OptFloodSet.lean#L122) · [lemma_6_6_sparse_propagation](../DistributedAlgorithms/OptFloodSet.lean#L153) · [lemma_6_7_learned_subset_full](../DistributedAlgorithms/OptFloodSet.lean#L212) · [decision_matches_full](../DistributedAlgorithms/SparseCorrespondence.lean#L219) |
| 6.9 | Open | Further exercise · Minimum-value flooding over an ordered domain | — |
| 6.10 | Checked trace | Covered here · One checked four-process EIGStop trace, including the labelled slots and missing reports at each boundary. | [Four-process trace](../checks/StoppingExerciseTrace.lean) |
| 6.11 | Partial | Main-text result · The three clauses hold for assigned decorations. For a raw empty slot the receiver must have processed its layer. A stopped receiver can leave a slot unwritten even when its peer sends. | [lookup_root](../DistributedAlgorithms/StoppingTreeLookup.lean#L164) · [lookup_received](../DistributedAlgorithms/StoppingTreeLookup.lean#L81) · [lookup_retained](../DistributedAlgorithms/StoppingTreeLookup.lean#L183) · [final_child_eq](../DistributedAlgorithms/StoppingTreeLabels.lean#L39) · [lemma_6_11_child_some](../DistributedAlgorithms/StoppingTreeLabels.lean#L63) · [lemma_6_11_child_none_iff](../DistributedAlgorithms/StoppingTreeLabels.lean#L74) · [lemma_6_11_null_parent_or_missed](../DistributedAlgorithms/StoppingTreeLabels.lean#L105) · [Frozen receiver example](../checks/StoppingTreeLabels.lean) |
| 6.12 | Theorem | Main-text result · Exercise 6.12 asks for the prefix clause. Input origin and the path omitting the observer are the other two clauses of main-text Lemma 6.12. | [report_history](../DistributedAlgorithms/StoppingTreeAgreement.lean#L21) · [lemma_6_12_prefix](../DistributedAlgorithms/StoppingTreeLabels.lean#L130) |
| 6.13 | Open | Further exercise · Construct a premature-decision counterexample for EIGStop itself. The chapter compares EIGStop and FloodSet at their common deadline. | — |
| 6.13 † | Open | Further exercise · Find the maximum number of distinct survivor decisions when EIGStop runs for only f rounds (added after 6.13, p. 155). | — |
| 6.14 | Partial | Further exercise · The value-set and decision correspondences apply to the existing distinct-name tree. Proving the exercise’s alternate send-label rule is deferred. | [learned_values_match_full](../DistributedAlgorithms/StoppingTreeAgreement.lean#L98) · [observation_matches_full](../DistributedAlgorithms/StoppingTreeAgreement.lean#L142) |
| 6.15 | Theorem | Main-text result · OptEIGStop correctness by refinement to OptFloodSet, with a concrete port-order tie-break. The alternative proof through the ordinary tree is deferred. | [offered_parent](../DistributedAlgorithms/OptEIGStop.lean#L440) · [decision_matches_sparse](../DistributedAlgorithms/OptEIGStop.lean#L624) · [agreement](../DistributedAlgorithms/OptEIGStop.lean#L635) · [offerRounds_bound](../DistributedAlgorithms/OptEIGStop.lean#L656) |
| 6.16 | Partial | Main-text result · In each source-signed variant, honest decisions agree at f + 1. When all initial stocks equal {v}, honest processes decide v. The three additional path assertions remain deferred. The linked majority theorem has its own honest-unanimity hypothesis. | [honest_unanimity](../DistributedAlgorithms/AuthenticatedConsensus.lean#L101) · [agreement](../DistributedAlgorithms/SourceSignedEIG.lean#L213) · [singleton_validity](../DistributedAlgorithms/SourceSignedEIG.lean#L261) · [observe_from](../DistributedAlgorithms/SourceSignedEIG.lean#L275) |
| 6.17 | Research · open | Research question · A model of authentication and its limits. One ideal-signature broadcast model is available | [AuthenticatedBroadcast](../DistributedAlgorithms/AuthenticatedBroadcast.lean) |
| 6.18 | Open | Further exercise · A Byzantine execution that defeats EIGStop | — |
| 6.19 | Open | Further exercise · A fully worked seven-process EIGByz sample | — |
| 6.20 | Open | Further exercise · Disagreement at a resolved internal or leaf label in a correct EIGByz execution | — |
| 6.21 | Open | Further exercise · Exhibit failures of the specified algorithm separately with too few rounds and too few processes. The chapter proves general lower bounds. | — |
| 6.22 | Open | Further exercise · Classify other threshold pairs for the textbook reduction. Its candidate and vote thresholds are both n − f. | — |
| 6.23 | Open | Further exercise · Different fault sets before and during binary agreement | — |
| 6.24 | Open | Further exercise · A one-extra-round multivalued reduction | — |
| 6.25 | Theorem | Covered here · Unbounded delay to first honest acceptance for the given primitive | [arbitrarily_late](../DistributedAlgorithms/DelayedBroadcast.lean#L52) |
| 6.26 | Open | Further exercise · An absolute acceptance deadline for a broadcast primitive | — |
| 6.27 | Open | Further exercise · Find an execution attaining the PolyByz deadline. The chapter bounds the time to decision. | — |
| 6.28 | Open | Further exercise · Effect of weakening the two PolyByz thresholds | — |
| 6.29 | Open | Further exercise · Direct polynomial communication for multivalued consensus | — |
| 6.30 | Theorem | Covered here · For d actual stops and budget f < n, survivors decide by min(d + 2, f + 1) rounds and all decisions agree. On complete synchronous unsigned ports with a fixed set of d ≤ f Byzantine identities and n > 3f, honest processes decide by 3(d + 2). For d = 0 the respective bounds are min(2, f + 1) and 6. Optimality in d is left open. | [early_stopping_consensus](../DistributedAlgorithms/EarlyStopping.lean#L322) · [early_decision](../DistributedAlgorithms/ByzantineEarly.lean#L397) |
| 6.31 | Open | Further exercise · One four-process protocol tolerating either fault regime | — |
| 6.32 | Research · open | Research question · Jointly tight rounds and population with polynomial communication and a simple protocol | — |
| 6.33 | Partial | Further exercise · The three-process/six-copy replay is formalized. The concrete no-fault example and arbitrary pasted rings need separate answers | [ByzantineLower](../DistributedAlgorithms/ByzantineLower.lean) |
| 6.34 | Open | Further exercise · Fault capacity of rings, three-dimensional grids and balanced complete bipartite graphs | — |
| 6.35 | Theorem | Covered here · Strong agreement is impossible for two processes and one Byzantine fault | [no_two_process_protocol_one](../DistributedAlgorithms/ByzantinePopulation.lean#L270) |
| 6.36 | Partial | Covered here · Through (f + 1)(n − 1) physical rounds, the compiled EIG has bounds on honest envelopes and reports. A bit bound needs sufficient tag widths, an injective payload encoding and a length cap on every honest send, including relays of faulty data. One decodable framing saves one bit per entry and per nonempty delimited envelope. Further optimizations are deferred. Unbounded injections can make even honest relay bits unbounded. | [graphEIG_deadline](../DistributedAlgorithms/NetworkConsensus.lean#L326) · [messages_bound](../DistributedAlgorithms/MultiplexedTransmission.lean#L580) · [envelopes_le_ports](../DistributedAlgorithms/WindowTraffic.lean#L57) · [entries_partial_window_le](../DistributedAlgorithms/WindowTraffic.lean#L140) · [compiledEIG_traffic_and_decision](../DistributedAlgorithms/WindowTraffic.lean#L166) · [decode_goodPort](../DistributedAlgorithms/EncodedTraffic.lean#L184) · [bits_eq](../DistributedAlgorithms/EncodedTraffic.lean#L270) · [bits_complete_windows_le](../DistributedAlgorithms/EncodedTraffic.lean#L323) · [compiledEIG_bits_le](../DistributedAlgorithms/EncodedTraffic.lean#L351) · [decode_goodPort_eq_baseline](../DistributedAlgorithms/CompactTraffic.lean#L103) · [baseline_bits_eq](../DistributedAlgorithms/CompactTraffic.lean#L128) · [bits_complete_windows_le](../DistributedAlgorithms/CompactTraffic.lean#L170) |
| 6.37 | Partial | Further exercise · The arbitrary-partition proof handles blocks directly. An explicit reduction to singleton blocks is a separate construction | [partition_obstruction](../DistributedAlgorithms/ByzantineConnectivity.lean#L247) |
| 6.38 | Open | Further exercise · The graph change in Figure 6.21 and the failure of the replay | — |
| 6.39 | Theorem | Covered here · On a symmetric graph with n ≥ 2, any strong binary protocol tolerating f Byzantine faults requires every pair of surviving vertices to remain connected after any deletion of at most 2f vertices. | [connectivity_necessity](../DistributedAlgorithms/ByzantineConnectivity.lean#L445) |
| 6.40 | Theorem | Covered here · Weak binary agreement across a single two-process link | [two_solves](../DistributedAlgorithms/WeakByzantine.lean#L118) |
| 6.41 | Theorem | Covered here · With n ≥ 3, weak binary agreement requires n > 3f on complete networks and also robust connectivity after deleting up to 2f vertices on symmetric graphs. The graph EIG construction gives sufficiency. | [weak_population_necessity](../DistributedAlgorithms/WeakPopulation.lean#L42) · [weak_connectivity_necessity](../DistributedAlgorithms/WeakGraph.lean#L277) |
| 6.42 | Open | Further exercise · Simultaneous signalling after asynchronous wakeups, both directions of the population threshold | — |
| 6.43 | Partial | Further exercise · The general stopping bound specializes to three faults. A direct proof for that case remains open | [stopping_round_lower_bound](../DistributedAlgorithms/StoppingRounds.lean#L496) |
| 6.44 | Open | Further exercise · Effect of removing regularity from the chain lemma | — |
| 6.45 | Open | Further exercise · Chain length and shortening the chain with Byzantine faults | — |
| 6.46 | Research · open | Research question · Matching time bounds on noncomplete networks under stopping or Byzantine faults | — |

Numbers refer to exercises in §6.9. Theorem and lemma numbers belong to a separate sequence.

<a id="section-6-26"></a>

## 6.9 · Following the hidden input

Processes A, B, C and D are the book’s processes 1–4 and Lean indices 0–3. The fault budget is f=2. A starts with 1 and the others with 0. A sends only to B in round 1. B sends to A and C in round 2, including the already stopped A. Brackets in the table denote stored sets. A stopped process retains its old state and makes no decision. C receives A’s value along the EIG label [0,1]; D first sees it at [0,1,2] in round 3. Both survivors then decide 0 with fallback 0. Run python3 checks/stopping_exercise_reference.py --show from the repository root after lake build to print every distinct-name label through depth three, including missing values. [Lean execution](../checks/StoppingExerciseTrace.lean) · [Independent trace comparison](../checks/stopping_exercise_reference.py)

| Completed rounds | A | B | C | D |
| --- | --- | --- | --- | --- |
| 0 | [1] | [0] | [0] | [0] |
| 1 | [1] (stopped) | [0,1] | [0] | [0] |
| 2 | [1] (stopped) | [0,1] (stopped) | [0,1] | [0] |
| 3 | [1] (stopped) | [0,1] (stopped) | [0,1] | [0,1] |

Neither survivor decides through boundary 2. Both make their only decision at boundary 3.

<a id="section-6-27"></a>

## Chapter 6 reading map · §§6.1–6.9

Follow a section to its explanation, or open a named Lean declaration for the exact statement and proof. Here n counts processes and f is the fault budget. A synchronous round delivers honest peer sends by its end. Byzantine identities are fixed within a run and may omit messages or equivocate by recipient. Except for the graph results in §6.5 and §6.6 and the fixed-graph transfer in §6.1, the protocols below use complete networks with identified peer ports. Values tested for equality in the executable algorithms have decidable equality. To rerun a proof, build the library with lake build, then run its check file with Lean. For example, lake env lean checks/StoppingTreeLabels.lean checks the label laws and the frozen-receiver counterexample. [Rebuild and check the atlas](reader/README.en.md).

| Section | Result and hypotheses | Evidence and sources |
| --- | --- | --- |
| [§6.1 Fault models and decisions](#section-6-1) | A stopping sender may reach only some peers in its last round, then stays silent. Replay its actual peer sends on the same graph, compute self messages locally and preserve each permanent survivor’s state and first decision. For a Byzantine solution over any value type and at most f stops, survivors terminate and agree across times. Extending the prefix makes all-input unanimity valid for every stopping decider. If honest first decisions share a round within each Byzantine run, all stopping deciders agree, including those who later stop. The cutoff keeps the two deciders alive even if the original run has no permanent survivor. | Replay and transfer theorems · [replay_inbox](../DistributedAlgorithms/StoppingReplay.lean#L80) · [replay_seen](../DistributedAlgorithms/StoppingReplay.lean#L91) · [replay_state](../DistributedAlgorithms/GraphStopping.lean#L163) · [event_extend](../DistributedAlgorithms/GraphStopping.lean#L197) · [exercise_6_1](../DistributedAlgorithms/GraphStopping.lean#L267) · [exercise_6_2](../DistributedAlgorithms/SimultaneousStopping.lean#L211) · [Lynch, pp. 101–102, Exs. 6.1–2 on p. 153](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.2.1 FloodSet](#section-6-2) | With at most f < n stops, at least one of the first f + 1 rounds has no new stop. Its survivors learn the same union. Equality by membership at any boundary r persists among those live at each r′ from r through f + 1 (Lemma 6.2). All deadline decisions agree, permanent survivors decide, and unanimity of all inputs fixes the value. Through the deadline at most (f + 1)n(n − 1) directed packets carry sets. | Persistence, correctness and packet bound · [clean_round_union](../DistributedAlgorithms/StoppingAgreement.lean#L41) · [exercise_6_3](../DistributedAlgorithms/StoppingAgreement.lean#L84) · [stopping_consensus](../DistributedAlgorithms/StoppingAgreement.lean#L173) · [unanimous_validity](../DistributedAlgorithms/StoppingAgreement.lean#L141) · [messages_bound](../DistributedAlgorithms/StoppingBounds.lean#L54) · [Lynch, class 4, FloodSet](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/c7d84af00dee6d548c959b4dfc418614_MIT6_852JF09_lec04.pdf#page=17) |
| [§6.2.2 OptFloodSet](#section-6-3) | Compare identical inputs, stop times and last-round deliveries. In round t + 1 ≤ f + 1, Lemma 6.5 carries the full sender set into a receiver that updates. For that receiver, Lemma 6.6 propagates a singleton or preserves diversity upon receipt or protocol silence by a live sender. A crash can drop a due send. At every t ≤ f + 1, Lemma 6.7 includes all sparse learned values in the full set, with equality for a singleton full set. Decisions and observation times coincide. At most two broadcasts per sender give at most 2n(n − 1) single-value transmissions. | Propagation lemmas and refinement · [lemma_6_5_full_delivery](../DistributedAlgorithms/OptFloodSet.lean#L122) · [lemma_6_6_sparse_propagation](../DistributedAlgorithms/OptFloodSet.lean#L153) · [lemma_6_7_learned_subset_full](../DistributedAlgorithms/OptFloodSet.lean#L212) · [observation_matches_full](../DistributedAlgorithms/SparseCorrespondence.lean#L245) · [messages_bound](../DistributedAlgorithms/SparseTraffic.lean#L107) · [Lynch, class 4, optimized flooding](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/c7d84af00dee6d548c959b4dfc418614_MIT6_852JF09_lec04.pdf#page=22) |
| [§6.2.3 EIGStop labels](#section-6-4) | The root stores the owner’s input. A populated child copies its sender’s parent. On a distinct-name path of depth at most f + 1, the empty-parent or missed-send test for a raw null requires the receiver to have processed that layer (Lemma 6.11). A populated path traces to an input through its sender prefixes and has a witness omitting the observer (6.12). With at most f stops, processes live at f + 1 agree on values (6.13) and decide as in FloodSet. Round h + 1 emits at most n(n − 1) directed bundles, counting sends to stopped peers. Each bundle has at most (n − 1)ʰ entries, including nulls. | Label laws, cost bounds and counterexample · [lemma_6_11_child_none_iff](../DistributedAlgorithms/StoppingTreeLabels.lean#L74) · [lemma_6_11_null_parent_or_missed](../DistributedAlgorithms/StoppingTreeLabels.lean#L105) · [lemma_6_12_prefix](../DistributedAlgorithms/StoppingTreeLabels.lean#L130) · [lemma_6_13_learned_values_agree](../DistributedAlgorithms/StoppingTreeLabels.lean#L161) · [decision_matches_full](../DistributedAlgorithms/StoppingTreeAgreement.lean#L119) · [packetMessages_bound](../DistributedAlgorithms/StoppingTreeTraffic.lean#L41) · [bundle_length_le_pow](../DistributedAlgorithms/StoppingTreeTraffic.lean#L106) · [Frozen-receiver counterexample](../checks/StoppingTreeLabels.lean#L89) · [Lynch, pp. 110–114](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.2.3 OptEIGStop sends](#stopping-eig) | A labelled report names the parent of the transmitted value. A process offers its input, then at most one first conflicting value, breaking ties by port order. Erasing the label gives the OptFloodSet packet on the same directed port. This refinement transfers the f + 1 decision with at most f stops. Each process offers at most two broadcasts, hence at most 2n(n − 1) nonempty directed packets in all. Each parent label has at most f identifiers. | Refinement and broadcast bound · [offered_parent](../DistributedAlgorithms/OptEIGStop.lean#L440) · [packet_projects](../DistributedAlgorithms/OptEIGStop.lean#L158) · [decision_matches_sparse](../DistributedAlgorithms/OptEIGStop.lean#L624) · [offerRounds_bound](../DistributedAlgorithms/OptEIGStop.lean#L656) · [messages_bound](../DistributedAlgorithms/OptEIGStop.lean#L714) · [Lynch, pp. 114–115](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.2.4 Source-signed inputs](#section-6-5) | Each honest process starts with one source-signed value. Faulty processes may hold several. Verification binds the source credential and ordered path to actual honest signatures. With at most f < n static faults, honest observers of either EIG variant have a common decision from f + 1 onward. If every process initially holds exactly {v}, honest processes decide v. A faulty extra credential can defeat honest-input unanimity. For designated-origin broadcast, assume honest signatures verify and any verified honest signature on a faulty port has an actual signed prefix. Honest receivers agree at f + 1 and preserve an honest origin’s value. Voting across origins preserves unanimous honest inputs for n > 2f. | Validity theorems and counterexample · [exact_prefix_emitted](../DistributedAlgorithms/SourceSignedEIGDelivery.lean#L264) · [agreement](../DistributedAlgorithms/SourceSignedEIG.lean#L213) · [singleton_validity](../DistributedAlgorithms/SourceSignedEIG.lean#L261) · [observe_from](../DistributedAlgorithms/SourceSignedEIG.lean#L275) · [sets_agree](../DistributedAlgorithms/AuthenticatedAgreement.lean#L114) · [honest_origin](../DistributedAlgorithms/AuthenticatedAgreement.lean#L171) · [honest_unanimity](../DistributedAlgorithms/AuthenticatedConsensus.lean#L101) · [Extra-credential example](../checks/SourceSignedEIG.lean#L31) · [Lynch, pp. 115–116](https://www.educate.elsevier.com/book/details/9781558603486) · [Dolev–Strong](https://doi.org/10.1137/0212045) |
| [§6.3.1 Two-round views](#section-6-6) | Three identities, binary inputs and one unsigned Byzantine sender. Honest peers send their inputs, then relay the third party’s report. Across three executions, a has the same view as in the honest-input-1 case and c as in the honest-input-0 case. These view equalities rule out every deterministic final decision rule for those sends. Section 6.4 allows arbitrary sends and any finite decision time. | Impossibility for fixed sends · [indistinguishable_a](../DistributedAlgorithms/TwoRoundViews.lean#L31) · [indistinguishable_c](../DistributedAlgorithms/TwoRoundViews.lean#L32) · [no_decision_rules](../DistributedAlgorithms/TwoRoundViews.lean#L33) · [Lynch, pp. 117–119](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.3.2 Unsigned EIG](#section-6-7) | With n > 3f and at most f static faults, every distinct-name path of length f + 1 has an honest prefix endpoint. Such prefixes cover each full branch. Resolving the tree by strict majorities gives a common root and preserves unanimous honest inputs. The complete-key parser rejects the entire packet for a missing, repeated or extraneous key. A valid null survives forwarding and receives the default at resolution. Honest processes decide at f + 1. | Packet parser and correctness theorems · [agreement_via_honest_cover](../DistributedAlgorithms/ByzantineCover.lean#L100) · [parsePacket](../DistributedAlgorithms/ByzantineWhole.lean#L39) · [whole_decision_alignment](../DistributedAlgorithms/ByzantineWhole.lean#L116) · [whole_agreement](../DistributedAlgorithms/ByzantineWhole.lean#L126) · [whole_unanimity](../DistributedAlgorithms/ByzantineWhole.lean#L135) · [whole_termination](../DistributedAlgorithms/ByzantineWhole.lean#L149) · [Lynch, class 5, EIG](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf) |
| [§6.3.3 Candidate and plurality reduction](#section-6-9) | On complete unsigned ports with n > 3f and a fixed set of at most f faulty identities, both candidate selection and the positive vote require n − f reports of one value. A common true binary output selects the local non-null plurality, false the common fallback. Binary agreement on these votes preserves agreement and honest unanimity. If the binary stage decides at R, the wrapper decides at R + 2, or f + 3 with EIG. | Reduction and composition theorems · [plurality_of_true_voter](../DistributedAlgorithms/QuorumReduction.lean#L182) · [eig_agreement](../DistributedAlgorithms/QuorumReduction.lean#L409) · [eig_honest_unanimity](../DistributedAlgorithms/QuorumReduction.lean#L417) · [timed_composition](../DistributedAlgorithms/QuorumReduction.lean#L381) · [timed_eig](../DistributedAlgorithms/QuorumReduction.lean#L398) · [Lynch, pp. 123–125](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.3.3 Turpin–Coan paper](#section-6-8) | Under the same unsigned fault and population bounds, the original reduction exchanges values and then perplexity flags. Binary agreement runs on alerts. True selects the common fallback. On false, content processes keep their input and perplexed processes recover it from unflagged senders. With a binary R-round deadline the total is R + 2, including f + 3 for the EIG instance. | Reduction and composition theorems · [recovery_of_content](../DistributedAlgorithms/TurpinCoan.lean#L198) · [eig_agreement](../DistributedAlgorithms/TurpinCoan.lean#L323) · [eig_honest_unanimity](../DistributedAlgorithms/TurpinCoan.lean#L330) · [timed_composition](../DistributedAlgorithms/TurpinCoanTiming.lean#L17) · [timed_eig](../DistributedAlgorithms/TurpinCoanTiming.lean#L34) · [Turpin & Coan, §§2–3](https://groups.csail.mit.edu/tds/papers/Coan/TurpinCoan-ipl84.pdf) |
| [§6.3.4 Consistent broadcast](#section-6-10) | For a tag starting in round r ≥ 1, n > 3f and at most f static faults, every honest receiver accepts an honest initiator’s tag by r + 1. A silent honest origin’s tag is never accepted. Even with a faulty origin, one honest acceptance implies all honest receivers accept by the next round. A four-process, one-fault family delays the first acceptance arbitrarily (Ex. 6.25). | Broadcast theorem and delay counterexample · [consistent_broadcast](../DistributedAlgorithms/ConsistentBroadcast.lean#L412) · [arbitrarily_late](../DistributedAlgorithms/DelayedBroadcast.lean#L52) · [Srikanth & Toueg](https://cseweb.ucsd.edu/classes/wi09/cse223a/srikanthTouegNew.pdf) · [Lynch, Theorem 6.24](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.3.4 PolyByz and its traffic](#section-6-11) | With n > 3f and at most f static faults, f + 1 stages of the tagged primitive count distinct origins. The binary decision at D = 2(f + 1) agrees and preserves unanimous honest inputs. Bundling all reports per sender, peer and round gives at most 2(f + 1)n(n − 1) ≤ n³ honest nonempty envelopes. Repeated faulty tags defeat a uniform cubic bound on separate copies. At most n traffic-bearing tags suffice for a cubic copy estimate. A bit estimate also needs a size bound and encoding. | Decision rule, correctness, envelope bound and copy-count counterexample · [agreement](../DistributedAlgorithms/PolyByz.lean#L246) · [honest_unanimity](../DistributedAlgorithms/PolyByz.lean#L277) · [decisionAt](../DistributedAlgorithms/PolyByz.lean#L313) · [envelope_cubic](../DistributedAlgorithms/PolyByzBundles.lean#L271) · [traffic_cubic_if_bearing](../DistributedAlgorithms/PolyByzAccounting.lean#L169) · [no_uniform_cubic](../DistributedAlgorithms/PolyByzRepetition.lean#L100) · [Lynch, Theorem 6.25, pp. 127–129](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.4 Population lower bound](#section-6-12) | For any deterministic binary protocol on a synchronous complete unsigned network with n ≥ 2, eventual honest decisions, cross-time honest agreement and honest-input unanimity require n > 3f. A six-copy replay excludes three processes and one fault. Three nonempty blocks of size at most f extend that argument to 3 ≤ n ≤ 3f. A separate two-process replay excludes one fault. | Arbitrary-protocol lower bound · [no_three_process_protocol](../DistributedAlgorithms/ByzantineLower.lean#L217) · [compile_solves](../DistributedAlgorithms/ByzantinePopulation.lean#L199) · [no_two_process_protocol_one](../DistributedAlgorithms/ByzantinePopulation.lean#L270) · [population_necessity](../DistributedAlgorithms/ByzantinePopulation.lean#L296) · [Fischer, Lynch & Merritt](https://groups.csail.mit.edu/tds/papers/Lynch/FischerLynchMerritt-dc.pdf) |
| [§6.5 Cuts and disjoint paths](#section-6-13) | Let adjacency be symmetric and n ≥ 2. A strong binary solution requires n > 3f and robust connectivity. The latter requires n ≥ 2f + 2 and a path between every surviving pair after any deletion of at most 2f vertices. A separating cut splits into two groups of at most f that can replay different sides. Menger’s theorem supplies 2f + 1 simple paths with disjoint interiors for each pair of distinct endpoints. | Cut obstruction and path-existence theorems · [necessary_conditions](../DistributedAlgorithms/ByzantineConnectivity.lean#L457) · [RobustConnectivity](../DistributedAlgorithms/ByzantineConnectivity.lean#L434) · [robustConnectivity_iff_isVertexConnected](../DistributedAlgorithms/VertexConnectivity.lean#L103) · [exists_config](../DistributedAlgorithms/VertexConnectivity.lean#L215) · [Fischer, Lynch & Merritt](https://groups.csail.mit.edu/tds/papers/Lynch/FischerLynchMerritt-dc.pdf) · [Lynch, class 5, pp. 21–25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=21) |
| [§6.5 Transmission and protocol simulation](#section-6-18) | On those routes, at most f static faults can corrupt at most f routes between honest endpoints. After L = n − 1 physical hops the receiver decodes the original virtual message. Simulating each virtual round in one such window preserves honest boundary observations, including a local self message. The compiled EIG reaches its decision at (f + 1)L. Together with cut necessity this proves the symmetric-graph conditions are sufficient as well. | Simulation and solvability theorems · [reliable_transmission](../DistributedAlgorithms/MultiplexedTransmission.lean#L304) · [solvesOn](../DistributedAlgorithms/NetworkSimulation.lean#L405) · [deadline_dilation](../DistributedAlgorithms/NetworkSimulation.lean#L420) · [compiledEIG_deadline](../DistributedAlgorithms/NetworkConsensus.lean#L240) · [exists_protocol_iff](../DistributedAlgorithms/NetworkConsensus.lean#L334) · [Lynch, class 5, channel simulation](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=21) |
| [§6.5 Traffic through the EIG deadline](#compact-framing) | For valid routes and n ≥ 2, one window costs at most W = n(n − 1)(2f + 1)(n − 1) honest report entries. Through (f + 1)(n − 1) physical rounds there are at most (f + 1)W entries and n(n − 1) honest nonempty envelopes per round. On delimited ports, adequate fixed tag widths and an injective payload encoding give a decodable frame saving one bit per entry and per nonempty envelope. A uniform bit budget needs a length cap on every payload sent by an honest node, including faulty data it forwards. | Cost bounds, decoder and unbounded-relay example · [envelopes_le_ports](../DistributedAlgorithms/WindowTraffic.lean#L57) · [compiledEIG_traffic_and_decision](../DistributedAlgorithms/WindowTraffic.lean#L166) · [compiledEIG_bits_le](../DistributedAlgorithms/EncodedTraffic.lean#L351) · [decode_goodPort_eq_baseline](../DistributedAlgorithms/CompactTraffic.lean#L103) · [baseline_bits_eq](../DistributedAlgorithms/CompactTraffic.lean#L128) · [Unbounded relay cost](../checks/EncodedTraffic.lean#L67) · [Lynch, Ex. 6.36, p. 158](https://www.educate.elsevier.com/book/details/9781558603486) |
| [§6.6 Weak validity and the two-process link](#section-6-22) | Only a failure-free execution with unanimous inputs forces that input under weak validity. Honest termination and cross-time agreement still apply in every admissible run. On symmetric graphs with n ≥ 3, a deterministic weak binary protocol exists exactly when n > 3f and the §6.5 deletion condition holds. The complete-network population bound follows from three-block simulation. On a single two-process link, one exchange and a Boolean conjunction solve weak agreement for every budget f. | Existence, impossibility and a two-node witness · [WeakCorrect](../DistributedAlgorithms/WeakByzantine.lean#L12) · [two_solves](../DistributedAlgorithms/WeakByzantine.lean#L118) · [not_strong](../DistributedAlgorithms/WeakByzantine.lean#L133) · [weak_population_iff](../DistributedAlgorithms/WeakPopulation.lean#L46) · [weak_graph_iff](../DistributedAlgorithms/WeakGraph.lean#L289) · [Lynch, class 5, weak agreement](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=28) |
| [§6.7 Worst-case decision time](#section-6-23) | For n ≥ f + 2 on complete synchronous ports, even survivor-only agreement, survivor termination and failure-free binary unanimity force some execution with at most f stops to have a permanent survivor still undecided at boundary f. The chain changes one crash delivery at a time. Replaying it for a solving unsigned Byzantine protocol gives an honest observer with no decision at any boundary 0 through f. FloodSet matches f + 1 for stopping. At n = 2, f = 1 a one-round protocol meets the survivor-only specification. A tight lower bound in the actual fault count and a bivalence proof are further questions. | Execution-chain lower bound and replay theorem · [round_chain](../DistributedAlgorithms/StoppingRounds.lean#L421) · [stopping_round_lower_bound](../DistributedAlgorithms/StoppingRounds.lean#L496) · [stopping_solves](../DistributedAlgorithms/StoppingReplay.lean#L137) · [byzantine_round_lower_bound](../DistributedAlgorithms/StoppingReplay.lean#L147) · [termination](../DistributedAlgorithms/StoppingAgreement.lean#L156) · [two_solves](../DistributedAlgorithms/StoppingRounds.lean#L594) · [Lynch, class 5, pp. 34–42](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf#page=34) |
| [§6.8 Where the proofs come from](#section-6-24) | The bibliographic notes distinguish the oral- and signed-message algorithms, the six-copy lower-bound proof and the textbook’s presentation of the multivalued reduction. Compare the candidate/plurality proof with the original alert reduction, or the lecture’s channel simulation with its concrete routed implementation here. | Bibliographic comparison · [Lamport, Shostak & Pease](https://lamport.azurewebsites.net/pubs/byz.pdf) · [Fischer, Lynch & Merritt](https://groups.csail.mit.edu/tds/papers/Lynch/FischerLynchMerritt-dc.pdf) · [Turpin & Coan](https://groups.csail.mit.edu/tds/papers/Coan/TurpinCoan-ipl84.pdf) |
| [§6.9 Exercises and errata](#section-6-25) | The inventory follows the 46 printed numbers and inserts the two errata questions after 6.5 and 6.13. Exercises 6.4 and 6.10 each check one finite execution on four processes, for FloodSet and labelled EIGStop respectively. Both use f = 2 and the same deliveries. The two survivors decide 0 at boundary 3. | Two finite traces and the author’s errata · [Two checked traces](#section-6-26) · [Trace comparison](../checks/stopping_exercise_reference.py) · [Second-printing errata, pp. 154–155](https://groups.csail.mit.edu/tds/errata-second-printing.ps.gz) |
| [§6.9 Early decision (Ex. 6.30)](#byzantine-early-decision) | Let d be the actual fault count, d ≤ f. For stopping with f < n, a receiver missing m peer packets in round r can decide when r ≥ m + 2 or r = f + 1. The early test certifies a prior clean round. Permanent survivors decide by min(d + 2, f + 1). All recorded decisions agree, including before a later crash. With n > 3f and a static Byzantine set, an honest receiver that sees at least n − f true flags in a three-round phase records a decision. Every honest receiver then sees more than f flags and retains the common proposal. One of the first d + 1 kings is honest. All honest processes decide by 3(d + 2) rounds with honest-unanimity validity. For d = 0 the bounds are min(2, f + 1) and 6. Processes continue sending after deciding. | Decision-time upper bounds · [early_stopping_consensus](../DistributedAlgorithms/EarlyStopping.lean#L322) · [unanimous_validity](../DistributedAlgorithms/EarlyStopping.lean#L250) · [event_aligns](../DistributedAlgorithms/ByzantineEarly.lean#L223) · [first_good_king](../DistributedAlgorithms/ByzantineEarly.lean#L57) · [early_decision](../DistributedAlgorithms/ByzantineEarly.lean#L397) · [validity](../DistributedAlgorithms/ByzantineEarly.lean#L392) · [Lynch, Ex. 6.30, p. 157](https://www.educate.elsevier.com/book/details/9781558603486) |

A deadline measures time to decision. Each traffic bound names what crosses a port and whose sends it counts.

<a id="stopping-consensus"></a>

## §§6.1, 6.2.1 · Why do f+1 rounds suffice for agreement?

Start with a crash halfway through a broadcast. Find the round that gives every survivor the same union, then follow that equality to the decision boundary.

#### live

A process can send at the start of its crash round. Only a process live at the following boundary takes that round’s local update.

[Lean source](../DistributedAlgorithms/StoppingConsensus.lean#L10)

```lean
def live {n : Nat} (stop : Schedule n) (t : Nat) (v : Fin n) : Bool :=
  match stop v with
  | none => true
  | some k => t ≤ k
```

#### emitted

A healthy sender emits to every other node. It can send to a subset in its crash round and emits nothing thereafter.

[Lean source](../DistributedAlgorithms/StoppingConsensus.lean#L15)

```lean
def emitted {n : Nat} (stop : Schedule n) (fragment : PartialSends n)
    (t : Nat) (u v : Fin n) : Bool :=
  u != v && match stop u with
    | none => true
    | some k => if t < k then true else if t = k then fragment t u v else false
```

#### run

Each node starts with its own input. A live receiver unions its old values with the arrivals and removes duplicates. A stopped receiver keeps its old state.

[Lean source](../DistributedAlgorithms/StoppingConsensus.lean#L31)

```lean
def run {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V) (stop : Schedule n)
    (fragment : PartialSends n) : Nat → Fin n → List V
  | 0 => fun v => [input v]
  | t + 1 => fun v =>
    let old := run input stop fragment t
    if live stop (t + 1) v then update (old v) (fun u => packet stop fragment t old u v)
    else old v
```

#### decideValue

A nonempty collection representing one distinct value selects that value. A collection containing conflicting values selects the designated default.

[Lean source](../DistributedAlgorithms/StoppingConsensus.lean#L39)

```lean
/-- Duplicates and order have no effect on the singleton/default rule. -/
def decideValue {V : Type} [DecidableEq V] (default : V) (values : List V) : V :=
  match values with
  | [] => default
  | v :: rest => if rest.all (· == v) then v else default
```

#### events

Each process that stops contributes one round index. Two processes that stop together contribute two entries.

[Lean source](../DistributedAlgorithms/StoppingBounds.lean#L5)

```lean
/-- One entry per distinct failed process. Simultaneous stops give repeated round numbers. -/
def events {n} (s : Schedule n) : List Nat := (List.finRange n).filterMap s
```

#### exists_clean_round

If a process stops in each of the first f+1 rounds, the list of at most f crash events must contain f+1 different round indices.

[Lean source](../DistributedAlgorithms/StoppingBounds.lean#L8)

```lean
theorem exists_clean_round {n} (s : Schedule n) (f : Nat) (bound : (events s).length ≤ f) :
    ∃ t < f+1, ∀ v, s v ≠ some t := by
  apply Classical.byContradiction; intro missing
  have subset : List.range (f+1) ⊆ events s := by
    intro t mem
    have ht := List.mem_range.mp mem
    by_cases event : ∃ v, s v = some t
    · obtain ⟨v,hv⟩ := event
      exact List.mem_filterMap.mpr ⟨v,List.mem_finRange v,hv⟩
    · exact False.elim (missing ⟨t,ht,fun v hv => event ⟨v,hv⟩⟩)
  have h := List.nodup_range.length_le_of_subset subset
  simp only [List.length_range] at h
  omega
```

#### exists_nonfaulty

With fewer than n allowed crashes, at least one process never stops.

[Lean source](../DistributedAlgorithms/StoppingBounds.lean#L22)

```lean
theorem exists_nonfaulty {n f} (s : Schedule n) (bound : (events s).length ≤ f) (lt : f < n) :
    ∃ v, s v = none := by
  apply Classical.byContradiction; intro missing
  have all (v : Fin n) : (s v).isSome = true := by
    cases hv : s v with
    | none => exact False.elim (missing ⟨v,hv⟩)
    | some => rfl
  have length (xs : List (Fin n)) : (xs.filterMap s).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (all u)
      simp [ht,ih]
  have total : (events s).length = n := by simpa [events] using length (List.finRange n)
  omega
```

#### clean_round_union

Each survivor retains its own values and receives the old sets of every other live sender. Its new set is the union of all sets live at the start.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L41)

```lean
/-- In a clean round a survivor sees the full union of sets held by the
processes alive at the start of that round. -/
theorem clean_round_union (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat)
    (clean : ∀ i, s i ≠ some t) (v : Fin n) (alive : live s (t+1) v = true) (a : V) :
    a ∈ run x s g (t+1) v ↔ ∃ u, live s t u = true ∧ a ∈ run x s g t u := by
  rw [received_iff _ _ _ _ _ alive]
  constructor
  · rintro (own | ⟨u,send,mem⟩)
    · exact ⟨v,live_before alive,own⟩
    · exact ⟨u,emitted_live send,mem⟩
  · rintro ⟨u,hu,mem⟩
    by_cases he : u=v
    · subst u; exact .inl mem
    · exact .inr ⟨u,emits_clean clean hu he,mem⟩
```

#### equal_stable

Once all live sets agree, a packet can carry only values its live receiver already has. Even partial deliveries cannot split those sets again.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L64)

```lean
theorem equal_stable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat)
    (agree : EqualLiveSets x s g t) : EqualLiveSets x s g (t+1) := by
  have unchanged (v : Fin n) (hv : live s (t+1) v = true) (a : V) :
      a ∈ run x s g (t+1) v ↔ a ∈ run x s g t v := by
    rw [received_iff _ _ _ _ _ hv]
    constructor
    · rintro (own | ⟨u,send,mem⟩)
      · exact own
      · exact (agree u v (emitted_live send) (live_before hv) a).mp mem
    · exact Or.inl
  intro u v hu hv a
  exact (unchanged u hu a).trans ((agree u v (live_before hu) (live_before hv) a).trans (unchanged v hv a).symm)
```

#### equalLiveSets_of_le

Start at a boundary where live processes agree by membership. Each further round applies the same one-step preservation theorem. A clean round is one way to establish the starting premise.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L77)

```lean
/-- Agreement by membership persists at every later boundary of the run. -/
theorem equalLiveSets_of_le (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (r r' : Nat) (later : r ≤ r') (agree : EqualLiveSets x s g r) : EqualLiveSets x s g r' := by
  induction later with
  | refl => exact agree
  | step _ ih => exact equal_stable x s g _ ih
```

#### exercise_6_3

Exercise 6.3 restricts the interval to r ≤ r′ ≤ f+1. The proof uses the starting agreement and the order of the boundaries. The cap selects the rounds of the printed algorithm.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L84)

```lean
/-- Exercise 6.3. Agreement persists through the inclusive FloodSet deadline. -/
theorem exercise_6_3 (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f r r' : Nat) (later : r ≤ r') (_within_deadline : r' ≤ f + 1)
    (agree : EqualLiveSets x s g r) : EqualLiveSets x s g r' :=
  equalLiveSets_of_le x s g r r' later agree
```

#### sets_at_deadline

Use the failure budget to find a clean round, then preserve extensional equality through the decision boundary.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L128)

```lean
/-- All boundary survivors hold the same set after f+1 completed rounds. -/
theorem sets_at_deadline (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f : Nat) (budget : (events s).length ≤ f) : EqualLiveSets x s g (f+1) := by
  obtain ⟨c,hc,clean⟩ := exists_clean_round s f budget
  exact equalLiveSets_of_le x s g (c+1) (f+1) hc (clean_agreement x s g c clean)
```

#### agreement

Any two processes that actually decided survived the same boundary and applied the choice rule to extensionally equal sets.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L134)

```lean
theorem agreement (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (d : V)
    (f : Nat) (budget : (events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : decision x s g d f u = some a) (dv : decision x s g d f v = some b) : a = b := by
  cases hu : live s (f+1) u <;> simp [decision,hu] at du
  cases hv : live s (f+1) v <;> simp [decision,hv] at dv
  exact du.symm.trans ((decideValue_ext d ((sets_at_deadline x s g f budget) u v hu hv)).trans dv)
```

#### unanimous_validity

A node retains its input and every learned value originates at some process. If all inputs are equal, every survivor chooses that value. With mixed inputs the default can be unproposed.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L141)

```lean
theorem unanimous_validity (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d val : V) (all : ∀ i, x i = val) (f : Nat) (v : Fin n) (alive : live s (f+1) v = true) :
    decision x s g d f v = some val := by
  have has := retains_input x s g (f+1) v
  rw [all v] at has
  have unique y (mem : y ∈ run x s g (f+1) v) : y = val := by
    obtain ⟨u,hu⟩ := learned_origin x s g (f+1) v y mem
    exact hu.symm.trans (all u)
  simp [decision,alive,singleton_choice d val _ has unique]
```

#### termination

A process that never crashes has a decision at the end of f+1 rounds, and every later observation returns it.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L156)

```lean
theorem termination (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (d : V) (f : Nat)
    (v : Fin n) (nonfaulty : s v = none) :
    ∃ val, ∀ t ≥ f+1, observe x s g d f t v = some val := by
  refine ⟨decideValue d (run x s g (f+1) v), fun t ht => ?_⟩
  simp [observe,decision,live,nonfaulty,ht]
```

#### messages_bound

Each sender can use at most n−1 distinct nonself ports per round. The first t rounds cost at most t·n·(n−1) transmissions, including sends to stopped destinations.

[Lean source](../DistributedAlgorithms/StoppingBounds.lean#L54)

```lean
theorem messages_bound {n} (s : Schedule n) (g : PartialSends n) (t : Nat) :
    messages s g t ≤ t * (n * (n-1)) := by
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    have slots := flat_bound (List.finRange n) (fun u => (List.finRange n).filter (emitted s g t u))
      (n-1) (count_neighbours s g t)
    simp only [List.length_finRange] at slots
    exact (Nat.succ_mul t _).symm ▸ Nat.add_le_add ih slots
```

#### stopping_consensus

At least one process decides under f<n. All nonfaulty processes and every other process that actually decided at the boundary share that value.

[Lean source](../DistributedAlgorithms/StoppingAgreement.lean#L173)

```lean
/-- Under f<n at least one process decides; all nonfaulty processes share
that decision, and every decision made at the boundary has the same value. -/
theorem stopping_consensus (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f : Nat) (budget : (events s).length ≤ f) (lt : f < n) :
    ∃ v val, s v = none ∧ decision x s g d f v = some val ∧
      (∀ w, s w = none → decision x s g d f w = some val) ∧
      (∀ w b, decision x s g d f w = some b → b = val) := by
  obtain ⟨v,hv⟩ := exists_nonfaulty s budget lt
  have emittedDecision (w : Fin n) (hw : s w = none) : ∃ val, decision x s g d f w = some val := by
    exact ⟨decideValue d (run x s g (f+1) w),by simp [decision,live,hw]⟩
  obtain ⟨val,h⟩ := emittedDecision v hv
  refine ⟨v,val,hv,h,?_,fun w b hb => agreement x s g d f budget w v b val hb h⟩
  intro w hw
  obtain ⟨b,hb⟩ := emittedDecision w hw
  exact hb.trans (congrArg some (agreement x s g d f budget w v b val hb h))
```

<a id="sparse-stopping"></a>

## §6.2.2 · Why does forwarding one conflicting value preserve the decision?

Follow a partial crash-round send through the first receipt of a conflict. Compare both decisions under the same failures, then count the ports actually carrying payloads.

#### firstDifferent

Scan the actual inbox in increasing sender-port order. If several values differ from the local input, select the first.

[Lean source](../DistributedAlgorithms/SparseStopping.lean#L12)

```lean
/-- First different payload in increasing sender-port order. -/
def firstDifferent {n : Nat} {V : Type} [DecidableEq V]
    (own : V) (inbox : Fin n → Option V) : Option V :=
  ((List.finRange n).filterMap inbox).find? (fun a => a != own)
```

#### install

On its first conflict the node records one differing value and the sending round in which it arrived. An installed witness is retained.

[Lean source](../DistributedAlgorithms/SparseStopping.lean#L17)

```lean
def install {n : Nat} {V : Type} [DecidableEq V] (own : V) (t : Nat)
    (state : State V) (inbox : Fin n → Option V) : State V :=
  match state.witness with
  | some _ => state
  | none => match firstDifferent own inbox with
    | none => state
    | some a => ⟨some a, some t⟩
```

#### localPayload

Broadcast the private input in round zero. Forward the selected witness only in the immediately following round after its first receipt, if that round precedes the deadline.

[Lean source](../DistributedAlgorithms/SparseStopping.lean#L25)

```lean
def localPayload {V : Type} (own : V) (deadline t : Nat) (state : State V) : Option V :=
  if t < deadline then
    if t = 0 then some own
    else if state.arrival.map (· + 1) = some t then state.witness else none
  else none
```

#### packet_crash_round

If the sender stops in its witness round, the same per-port mask used by the basic protocol governs the partial send. There is no retry.

[Lean source](../DistributedAlgorithms/SparseStopping.lean#L92)

```lean
/-- Crash-round delivery is exactly the shared fragment gate on distinct ports. -/
theorem packet_crash_round {n : Nat} {V : Type} (s : Schedule n)
    (g : PartialSends n) (t : Nat) (ps : Fin n → Option V) (u v : Fin n)
    (h : s u = some t) (hne : u ≠ v) :
    packet s g t ps u v = if g t u v then ps u else none := by
  simp [packet, emitted, h, hne]
```

#### witness_origin

Every retained witness can be traced to its recorded installation round and a specific incoming packet.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L87)

```lean
/-- A witness remembered at time t came from one specific prior inbox and
has a recorded installation round; stale or fabricated witnesses cannot appear. -/
theorem witness_origin (t : Nat) (v : Fin n) (a : V) (stored : (SparseStopping.run x s g f t v).witness = some a) :
    ∃ h < t, ∃ u, (SparseStopping.run x s g f t v).arrival = some h ∧
      SparseStopping.packet s g h (payload x s g f h) u v = some a := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    cases old : (SparseStopping.run x s g f t v).witness with
    | some b =>
      have same := run_retains x s g f t v b old
      rw [same,old] at stored
      obtain rfl := Option.some.inj stored
      obtain ⟨h,lt,u,arrival,received⟩ := ih old
      exact ⟨h,by omega,u,same.symm ▸ arrival,received⟩
    | none =>
      by_cases alive : live s (t+1) v = true
      · rw [step_alive x s g f t v alive] at stored ⊢
        simp only [install,old] at stored ⊢
        cases choice : firstDifferent (x v) (inbox x s g f t v) with
        | none => simp [choice,old] at stored
        | some b =>
          simp only [choice,Option.some.injEq] at stored; subst b
          obtain ⟨u,_,got⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some choice)
          exact ⟨t,by omega,u,rfl,got⟩
      · have same : SparseStopping.run x s g f (t+1) v = SparseStopping.run x s g f t v := by
          simp [SparseStopping.run,alive]
        rw [same,old] at stored; contradiction
```

#### witness_in_full

A retained witness differs from the private input and belongs to the full protocol’s set at the same boundary and under the same failures.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L43)

```lean
theorem witness_in_full {t v a} (h : (SparseStopping.run x s g f t v).witness = some a) :
    a ≠ x v ∧ a ∈ StoppingConsensus.run x s g t v := by
  induction t generalizing v a with
  | zero => contradiction
  | succ t ih =>
    cases old : (SparseStopping.run x s g f t v).witness with
    | some b =>
      have he := run_retains x s g f t v b old
      change (SparseStopping.run x s g f (t+1) v).witness = some a at h
      rw [he,old] at h
      obtain rfl := Option.some.inj h
      have seen := ih old
      exact ⟨seen.1,retains _ _ _ _ _ _ seen.2⟩
    | none =>
      by_cases alive : live s (t+1) v = true
      · rw [step_alive x s g f t v alive] at h
        simp only [install,old] at h
        cases choice : firstDifferent (x v) (inbox x s g f t v) with
        | none => simp [choice,old] at h
        | some b =>
          simp only [choice,Option.some.injEq] at h
          subst b
          obtain ⟨u,_,got⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some choice)
          have mem : a ∈ StoppingConsensus.run x s g t u := by
            unfold inbox packet at got
            split at got
            · unfold payload localPayload at got
              split at got
              · split at got
                · exact Option.some.inj got ▸ retains_input x s g t u
                · split at got
                  · exact (ih got).2
                  · contradiction
              · contradiction
            · contradiction
          have send : emitted s g t u v = true := by
            cases hg : emitted s g t u v <;> simp_all [inbox,packet]
          exact ⟨firstDifferent_ne _ _ _ choice,(received_iff _ _ _ _ _ alive _).mpr (.inr ⟨u,send,mem⟩)⟩
      · change (SparseStopping.run x s g f (t+1) v).witness = some a at h
        have he : SparseStopping.run x s g f (t+1) v = SparseStopping.run x s g f t v := by simp [SparseStopping.run,alive]
        rw [he] at h
        rw [old] at h
        contradiction
```

#### pending_among_survivors

After round zero, if q has no witness, all surviving processes have its input. Any witness held by a survivor is still due to be sent in the current round.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L126)

```lean
/-- If q has seen no conflict, every other live process has q's input and any
witness it holds is still due to be sent in the current round. -/
theorem pending_among_survivors (t : Nat) (q : Fin n) (started : 0<t) (time : t ≤ f+1)
    (aliveQ : live s t q = true) (quiet : (SparseStopping.run x s g f t q).witness = none) :
    ∀ p, live s t p = true → x p = x q ∧
      ∀ a, (SparseStopping.run x s g f t p).witness = some a →
        (SparseStopping.run x s g f t p).arrival.map (·+1) = some t := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro p aliveP
    by_cases same : p=q
    · subst p; exact ⟨rfl,fun a ha => by rw [quiet] at ha; contradiction⟩
    cases t with
    | zero =>
      have own := own_delivery x s g f p q aliveP same
      exact ⟨receipt_not_different x s g f aliveQ quiet own,
        fun _ ha => newly_armed x s g f aliveP rfl ha⟩
    | succ t =>
      have prev := ih (by omega) (by omega) (was_alive s aliveQ)
        (inherited_none x s g f quiet) p (was_alive s aliveP)
      have old : (SparseStopping.run x s g f (t+1) p).witness = none := by
        cases h : (SparseStopping.run x s g f (t+1) p).witness with
        | none => rfl
        | some a =>
          have sent := witness_delivery x s g f (t+1) p q a aliveP same (by omega) (by omega) (prev.2 a h) h
          have equal := receipt_not_different x s g f aliveQ quiet sent
          exact False.elim ((witness_in_full x s g f h).1 (equal.trans prev.1.symm))
      exact ⟨prev.1,fun _ ha => newly_armed x s g f aliveP old ha⟩
```

#### quiet_only_own

When a survivor has no witness, every value in its corresponding full set equals its input. The induction includes senders that stop during the witness broadcast itself.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L156)

```lean
/-- A surviving receiver with no sparse witness cannot have a different value
in the full-set execution under the same port omissions. -/
theorem quiet_only_own (t : Nat) (q : Fin n) (time : t ≤ f+1) (alive : live s t q = true)
    (quiet : (SparseStopping.run x s g f t q).witness = none) :
    ∀ a ∈ StoppingConsensus.run x s g t q, a = x q := by
  induction t generalizing q with
  | zero => simp [StoppingConsensus.run]
  | succ t ih =>
    have oldQ := inherited_none x s g f quiet
    have stayed := ih q (by omega) (was_alive s alive) oldQ
    intro a ha
    rcases (received_iff _ _ _ _ _ alive _).mp ha with old | ⟨p,send,incoming⟩
    · exact stayed a old
    · have oldP := sending_alive s g send
      cases t with
      | zero =>
        have packet0 : inbox x s g f 0 q p = some (x p) := by
          rw [inbox,packet_eq_payload_of_emitted s g _ _ _ _ send,initial_payload]
        have original : a = x p := by simpa [StoppingConsensus.run] using incoming
        exact original.trans (receipt_not_different x s g f alive quiet packet0)
      | succ t =>
        have prev := pending_among_survivors x s g f _ q (by omega) (by omega)
          (was_alive s alive) oldQ p oldP
        cases hp : (SparseStopping.run x s g f (t+1) p).witness with
        | none => exact (ih p (by omega) oldP hp a incoming).trans prev.1
        | some w =>
          have got : inbox x s g f (t+1) q p = some w := by
            rw [inbox,packet_eq_payload_of_emitted s g _ _ _ _ send]
            simp only [payload,localPayload,show t+1 < f+1 by omega,ite_true,Nat.succ_ne_zero,ite_false]
            rw [prev.2 w hp]; simpa only [ite_true] using hp
          have eq := receipt_not_different x s g f alive quiet got
          exact False.elim ((witness_in_full x s g f hp).1 (eq.trans prev.1.symm))
```

#### learned

Start with the input. At every round when the process updates, append every nonempty packet it processes, including packets that arrive after the first conflict. Repeated entries represent the same value.

[Lean source](../DistributedAlgorithms/OptFloodSet.lean#L26)

```lean
/-- The semantic OW. Append all actual payloads on each updating transition,
including receipts after witness installation. Repetitions preserve membership.
The sparse machine computes its sends independently of this observer. -/
def learned : Nat → Fin n → List V
  | 0, v => [x v]
  | t+1, v =>
    let old := learned t v
    if live s (t+1) v then
      old ++ (List.finRange n).filterMap (fun u => packet s g t (payload x s g f t) u v)
    else old
```

#### diverse_iff_witness

A stored witness exists exactly when the process has learned two distinct values. A single stored witness can stand for a larger history.

[Lean source](../DistributedAlgorithms/OptFloodSet.lean#L103)

```lean
/-- A processed difference installs evidence. Conversely, the stored first
witness differs from the input and occurs in a processed inbox. -/
theorem diverse_iff_witness (t : Nat) (v : Fin n) :
    Diverse (learned x s g f t v) ↔ (run x s g f t v).witness.isSome = true := by
  constructor
  · rintro ⟨a, ma, b, mb, ne⟩
    have conflict (c : V) (mem : c ∈ learned x s g f t v) (diff : c ≠ x v) :
        (run x s g f t v).witness.isSome = true := by
      obtain ⟨r, lt, alive, u, got⟩ := ((mem_learned_iff x s g f t v c).mp mem).resolve_left diff
      exact processed_conflict x s g f lt alive got diff
    by_cases own : a = x v
    · exact conflict b mb (fun hb => ne (own.trans hb.symm))
    · exact conflict a ma own
  · intro h
    obtain ⟨w, stored⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨r, lt, alive, u, _, got⟩ := witness_processed x s g f t v w stored
    exact ⟨w, (mem_learned_iff ..).mpr (.inr ⟨r, lt, alive, u, got⟩),
      x v, (mem_learned_iff ..).mpr (.inl rfl), (witness_in_full x s g f stored).1⟩
```

#### lemma_6_5_full_delivery

When the receiver processes a full FloodSet packet, its updated set contains every value the sender knew before the send.

[Lean source](../DistributedAlgorithms/OptFloodSet.lean#L122)

```lean
/-- Lynch, Lemma 6.5. One delivered full send transfers the entire old W. -/
theorem lemma_6_5_full_delivery (t : Nat) (u v : Fin n) (_round : t < f+1)
    (sent : emitted s g t u v = true) (updates : live s (t+1) v = true) :
    StoppingConsensus.run x s g t u ⊆ StoppingConsensus.run x s g (t+1) v := by
  intro a mem
  exact (StoppingConsensus.received_iff x s g t v updates a).mpr (.inr ⟨u, sent, mem⟩)
```

#### lemma_6_6_sparse_propagation

An updating receiver learns a singleton sender’s value. If the sender already knows two distinct values, the receiver comes to know at least two. Both implications hold for a processed send and for a live sender whose protocol schedules silence.

[Lean source](../DistributedAlgorithms/OptFloodSet.lean#L153)

```lean
/-- Lynch, Lemma 6.6. The link condition covers an actual nonempty packet or
an active sender with no scheduled payload. A crash can omit a due payload,
in which case an empty port alone supplies neither premise. On the diagonal
the same conclusions always follow from retention in `mem_step`. -/
theorem lemma_6_6_sparse_propagation (t : Nat) (u v : Fin n) (round : t < f+1)
    (updates : live s (t+1) v = true)
    (link : (∃ a, packet s g t (payload x s g f t) u v = some a) ∨
      (live s t u = true ∧ payload x s g f t u = none)) :
    (Singleton (learned x s g f t u) → learned x s g f t u ⊆ learned x s g f (t+1) v) ∧
    (Diverse (learned x s g f t u) → Diverse (learned x s g f (t+1) v)) := by
  -- In the first round the actual packet carries x u. In later rounds a
  -- sender active at t already broadcast x u to v on the first transition.
  have own : x u ∈ learned x s g f (t+1) v := by
    apply (mem_learned_iff ..).mpr
    by_cases same : u = v
    · exact .inl (congrArg x same)
    refine .inr ⟨0, Nat.zero_lt_succ _, live_earlier (by omega) updates, u, ?_⟩
    cases t with
    | zero =>
      rcases link with ⟨a, got⟩ | ⟨_, silent⟩
      · simp only [initial_payload, packet, (packet_source x s g f got).1, ite_true]
      · rw [initial_payload] at silent
        contradiction
    | succ t =>
      refine own_delivery x s g f u v ?_ same
      apply live_earlier (show 1 ≤ t+1 by omega)
      rcases link with ⟨a, got⟩ | ⟨alive, _⟩
      · cases hs : s u with
        | none => simp [live, hs]
        | some k =>
          by_cases past : k < t+1
          · rw [packet_after_crash s g _ _ _ _ _ hs past] at got
            contradiction
          · simp [live, hs, Nat.le_of_not_gt past]
      · exact alive
  constructor
  · intro single a mem
    have eq : a = x u := singleton_members_equal single mem ((mem_learned_iff ..).mpr (.inl rfl))
    exact eq.symm ▸ own
  · intro many
    obtain ⟨w, stored⟩ := Option.isSome_iff_exists.mp ((diverse_iff_witness ..).mp many)
    have positive : t ≠ 0 := by
      rintro rfl
      contradiction
    rcases link with ⟨a, got⟩ | ⟨active, silent⟩
    · rcases (packet_source x s g f got).2 with ⟨first, _⟩ | witness
      · exact False.elim (positive first)
      · exact ⟨a, (mem_step ..).mpr (.inr ⟨updates, u, got⟩),
          x u, own, (witness_in_full x s g f witness).1⟩
    · apply (diverse_iff_witness ..).mpr
      cases old : (run x s g f t v).witness with
      | some b =>
        rw [run_retains x s g f t v b old, old]
        rfl
      | none =>
        have pending := pending_among_survivors x s g f t v (Nat.pos_of_ne_zero positive)
          (Nat.le_of_lt round) (live_earlier (Nat.le_succ _) updates) old u active
        simp [payload, localPayload, round, positive, pending.2 w stored, stored] at silent
```

#### lemma_6_7_learned_subset_full

Use the same inputs, stopping times and partial sends. At every boundary through f+1 the optimized set is contained in the full set. If the full set has only one distinct value, both sets have exactly the same members.

[Lean source](../DistributedAlgorithms/OptFloodSet.lean#L212)

```lean
/-- Lynch, Lemma 6.7. Inclusion uses every processed payload, including
unselected receipts. At singleton W the two membership predicates coincide. -/
theorem lemma_6_7_learned_subset_full (t : Nat) (v : Fin n) (time : t ≤ f+1) :
    learned x s g f t v ⊆ StoppingConsensus.run x s g t v ∧
    (Singleton (StoppingConsensus.run x s g t v) →
      ∀ a, a ∈ learned x s g f t v ↔ a ∈ StoppingConsensus.run x s g t v) := by
  have sub : learned x s g f t v ⊆ StoppingConsensus.run x s g t v := by
    induction t with
    | zero => exact List.Subset.refl _
    | succ t ih =>
      intro a mem
      rcases (mem_step ..).mp mem with old | ⟨alive, u, got⟩
      · exact StoppingConsensus.retains x s g t v a (ih (by omega) old)
      · obtain ⟨sent, source⟩ := packet_source x s g f got
        apply lemma_6_5_full_delivery x s g f t u v (by omega) sent alive
        rcases source with ⟨_, rfl⟩ | stored
        · exact StoppingConsensus.retains_input x s g t u
        · exact (witness_in_full x s g f stored).2
  refine ⟨sub, fun single a => ⟨fun mem => sub mem, fun mem => ?_⟩⟩
  have eq := singleton_members_equal single mem (StoppingConsensus.retains_input x s g t v)
  exact (mem_learned_iff ..).mpr (.inl eq)
```

#### diverse_of_full

When full flooding has collected two distinct values, the optimized process has also learned two. The statement applies at each boundary through the deadline, including a process whose state froze earlier.

[Lean source](../DistributedAlgorithms/OptFloodSet.lean#L234)

```lean
/-- Main-text Lemma 6.8 (distinct from Exercise 6.8 on p. 154). Full diversity
implies OW diversity through the deadline, also at a frozen process. -/
theorem diverse_of_full (t : Nat) (v : Fin n) (time : t ≤ f+1)
    (many : Diverse (StoppingConsensus.run x s g t v)) : Diverse (learned x s g f t v) := by
  induction t with
  | zero => exact many
  | succ t ih =>
    cases alive : live s (t+1) v with
    | false =>
      rw [StoppingConsensus.stopped_state_frozen x s g t v alive] at many
      simpa only [learned, alive, Bool.false_eq_true, ite_false] using ih (by omega) many
    | true =>
      apply (diverse_iff_witness ..).mpr
      cases stored : (run x s g f (t+1) v).witness with
      | some w => rfl
      | none =>
        obtain ⟨a, ma, b, mb, ne⟩ := many
        have only := quiet_only_own x s g f (t+1) v time alive stored
        exact False.elim (ne ((only a ma).trans (only b mb).symm))
```

#### choice_matches_full

At each surviving boundary through the deadline a singleton full set gives the same value in both machines. Conflicting values give the same default.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L202)

```lean
/-- Every survivor, at every boundary through the deadline, would make the
same choice as the full-set protocol on exactly the same crash pattern. -/
theorem choice_matches_full (d : V) (t : Nat) (v : Fin n) (time : t ≤ f+1) (alive : live s t v = true) :
    (if (SparseStopping.run x s g f t v).witness.isSome then d else x v) =
      decideValue d (StoppingConsensus.run x s g t v) := by
  have mem := retains_input x s g t v
  cases old : (SparseStopping.run x s g f t v).witness with
  | none =>
    have only := quiet_only_own x s g f t v time alive old
    have eq (a : V) : a ∈ StoppingConsensus.run x s g t v ↔ a ∈ [x v] := by
      simpa only [List.mem_singleton] using
        (show a ∈ StoppingConsensus.run x s g t v ↔ a=x v from ⟨only a,fun h => h.symm ▸ mem⟩)
    rw [decideValue_ext d eq]; simp [decideValue]
  | some w =>
    have pair := witness_in_full x s g f old
    simp [choose_conflict d _ w (x v) pair.2 mem pair.1]
```

#### decision_matches_full

Fix inputs, stop times and crash-round partial sends. Each process has exactly the same optional decision at f+1 in both executions, including no decision after a prior crash.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L219)

```lean
theorem decision_matches_full (d : V) (v : Fin n) :
    SparseStopping.decision x s g d f v = StoppingConsensus.decision x s g d f v := by
  cases alive : live s (f+1) v <;> simp only [SparseStopping.decision,StoppingConsensus.decision,alive,
    Bool.false_eq_true,ite_false,ite_true,Option.some.injEq]
  exact choice_matches_full x s g f d _ v (Nat.le_refl _) alive
```

#### observation_matches_full

On their common round index both algorithms expose the same optional decision before, at and after the deadline.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L245)

```lean
theorem observation_matches_full (d : V) (t : Nat) (v : Fin n) :
    observe x s g f d t v = StoppingConsensus.observe x s g d f t v := by
  simp only [observe,StoppingConsensus.observe,decision_matches_full]
```

#### unique_rebroadcast

If the same sender offers a payload in two positive rounds, the round indices coincide. The retained value and its installation time never change.

[Lean source](../DistributedAlgorithms/SparseTraffic.lean#L25)

```lean
/-- Two positive rounds offering a payload must be the same witness-send round. -/
theorem unique_rebroadcast (r t : Nat) (v : Fin n) (a b : V) (pr : r ≠ 0) (pt : t ≠ 0)
    (hr : payload x s g f r v = some a) (ht : payload x s g f t v = some b) : r = t := by
  obtain ⟨ar,wr⟩ := positive_payload x s g f pr hr
  obtain ⟨at',wt⟩ := positive_payload x s g f pt ht
  rcases Nat.le_total r t with le | le
  · rw [state_after_witness x s g f le wr,ar] at at'
    exact Option.some.inj at'
  · rw [state_after_witness x s g f le wt,at'] at ar
    exact (Option.some.inj ar).symm
```

#### sender_cost

The initial send and the one possible witness send each occupy at most n−1 directed ports. A partial crash-round broadcast is charged only for real payloads.

[Lean source](../DistributedAlgorithms/SparseTraffic.lean#L59)

```lean
/-- A sender can occupy at most n−1 ports in its initial round and at most n−1
in its unique positive witness-send round, including when it crashes mid-send. -/
theorem sender_cost (u : Fin n) (T : Nat) : senderCount x s g f u T ≤ 2*(n-1) := by
  let tag := ((SparseStopping.run x s g f T u).arrival.map (·+1)).getD 0
  have support (t : Nat) (lt : t<T) (positive : t ≠ 0) (other : t ≠ tag) :
      row x s g f t u = 0 := by
    apply empty_row
    cases hp : payload x s g f t u with
    | none => rfl
    | some a =>
      obtain ⟨arr,wit⟩ := positive_payload x s g f positive hp
      exact False.elim (other (by simp [tag,state_after_witness x s g f (Nat.le_of_lt lt) wit,arr]))
  have limit (t : Nat) (le : t ≤ T) : senderCount x s g f u t ≤
      (if 0<t then n-1 else 0) + (if tag<t then n-1 else 0) := by
    induction t with
    | zero => simp [senderCount]
    | succ t ih =>
      have before := ih (by omega)
      have per := row_bound x s g f t u
      simp only [senderCount]
      by_cases initial : t=0
      · subst t; simp [senderCount]; omega
      · have start : 0<t := Nat.pos_of_ne_zero initial
        by_cases now : t=tag
        · have notYet : ¬ tag<t := by omega
          have due : tag<t+1 := by omega
          simp only [start,Nat.zero_lt_succ,notYet,due,ite_true,ite_false,Nat.add_zero] at before ⊢
          omega
        · have zero := support t (by omega) initial now
          have same : (tag < t+1) = (tag<t) := propext (by omega)
          simpa only [zero,Nat.add_zero,same,start,Nat.zero_lt_succ,ite_true] using before
  have h := limit T (Nat.le_refl _)
  split at h <;> split at h <;> omega
```

#### messages_bound

Summing over senders bounds every finite prefix by 2n(n−1) messages, including packets emitted to stopped destinations.

[Lean source](../DistributedAlgorithms/SparseTraffic.lean#L107)

```lean
theorem messages_bound (t : Nat) : SparseStopping.messages x s g f t ≤ 2*n*(n-1) := by
  rw [count_all]
  have bounded (xs : List (Fin n)) :
      (xs.map (fun u => senderCount x s g f u t)).sum ≤ xs.length*(2*(n-1)) := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (sender_cost x s g f u t) ih
  simpa [Nat.mul_left_comm,Nat.mul_assoc] using bounded (List.finRange n)
```

#### agreement

Transport the two actual decisions through the same-pattern equivalence, then apply the established full-set agreement theorem.

[Lean source](../DistributedAlgorithms/SparseCorrespondence.lean#L225)

```lean
theorem agreement (d : V) (budget : (events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : SparseStopping.decision x s g d f u = some a) (dv : SparseStopping.decision x s g d f v = some b) : a=b := by
  rw [decision_matches_full] at du dv
  exact StoppingConsensus.agreement x s g d f budget u v a b du dv
```

<a id="stopping-eig"></a>

## §6.2.3 · How can the same decision survive a missing direct report?

Trace an indirect report after a partial crash-round send, compare the tree with full-set flooding, then count bundles and the entries they carry.

#### treeRun

Each sender bundles the previous layer’s labels that omit its name. A survivor installs packets it receives and copies its own branch locally.

[Lean source](../DistributedAlgorithms/StoppingTree.lean#L43)

```lean
def treeRun {n : Nat} {V : Type} (input : Fin n → V) (s : Schedule n)
    (g : PartialSends n) (f : Nat) : Nat → Fin n → Tree n V
  | 0 => fun q path => if path = [] then some (input q) else none
  | h+1 => fun q =>
    let old := treeRun input s g f h
    if h < f+1 ∧ live s (h+1) q = true then
      treeUpdate q (old q) (fun p => treePacket s g h p q (old p)) h
    else old q
```

#### level_nodup

A level enumerates each position once. Distinct labels can carry the same input value.

[Lean source](../DistributedAlgorithms/StoppingTreeLookup.lean#L139)

```lean
/-- Distinct report positions are enumerated once, even if their payloads coincide. -/
theorem level_nodup (n h : Nat) : (paths n h).Nodup := by
  induction h with
  | zero => simp [paths]
  | succ h ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro l _
      apply List.Pairwise.filterMap _ _ (List.nodup_finRange n)
      intro p q ne a ha b hb eq
      split at ha <;> first | contradiction | skip
      split at hb <;> first | contradiction | skip
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      exact ne (List.append_singleton_inj.mp eq).2
    · apply List.Pairwise.imp _ ih
      intro l r ne a ha b hb eq
      obtain ⟨p,_,ap⟩ := List.mem_filterMap.mp ha
      obtain ⟨q,_,bq⟩ := List.mem_filterMap.mp hb
      split at ap <;> first | contradiction | skip
      split at bq <;> first | contradiction | skip
      obtain rfl := Option.some.inj ap
      obtain rfl := Option.some.inj bq
      exact ne (List.append_singleton_inj.mp eq).1
```

#### lookup_received

Append sender p to the label. An admissible update at a surviving receiver reads the previous slot through a real transmission or a local copy.

[Lean source](../DistributedAlgorithms/StoppingTreeLookup.lean#L81)

```lean
/-- A new label reads exactly the gated packet or live local copy. Otherwise the old slot is retained. -/
theorem lookup_received (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f h : Nat) (q p : Fin n) (l : List (Fin n)) :
    treeRun x s g f (h+1) q (l++[p]) =
    if h < f+1 ∧ live s (h+1) q = true ∧ (p=q ∨ emitted s g h p q = true)
        ∧ l ∈ paths n h ∧ p ∉ l then treeRun x s g f h p l
    else treeRun x s g f h q (l++[p]) := by
  by_cases H : h < f+1 ∧ live s (h+1) q = true
  · simp only [treeRun,H.1,H.2,true_and,↓reduceIte,update_layer]
  · have disabled : ¬(h < f+1 ∧ live s (h+1) q = true ∧ (p=q ∨ emitted s g h p q = true)
        ∧ l ∈ paths n h ∧ p ∉ l) := fun a => H ⟨a.1,a.2.1⟩
    simp [treeRun,H,disabled]
```

#### lookup_root

At every boundary the empty label reads the observer’s original input.

[Lean source](../DistributedAlgorithms/StoppingTreeLookup.lean#L164)

```lean
theorem lookup_root (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f t : Nat) (q : Fin n) :
    treeRun x s g f t q [] = some (x q) := by
  induction t with
  | zero => simp [treeRun]
  | succ h ih =>
    simp only [treeRun]
    split
    · unfold treeUpdate
      apply List.foldlRecOn (motive := fun tr : Tree n V => tr [] = some (x q)) _ _ ih
      intro acc ok p _
      have keep (src : Tree n V) : install p (bundle h p src) acc [] = some (x q) := by
        simpa [ok] using bundle_effect p h src acc [] none (by simp)
      by_cases self : p=q
      · simpa [self] using keep (treeRun x s g f h q)
      · by_cases sent : emitted s g h p q = true
        · simpa [self,treePacket,sent] using keep (treeRun x s g f h p)
        · simpa [self,treePacket,sent,install] using ok
    · exact ih
```

#### lookup_retained

After its level is installed, a label keeps the same raw slot at each later boundary.

[Lean source](../DistributedAlgorithms/StoppingTreeLookup.lean#L183)

```lean
/-- Once its level has been installed a labelled slot never changes. -/
theorem lookup_retained (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f h : Nat) (q : Fin n) (l : List (Fin n)) (old : l.length ≤ h) :
    treeRun x s g f (h+1) q l = treeRun x s g f h q l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
  · simp [lookup_root]
  · simp only [List.concat_eq_append] at *
    rw [lookup_received]
    split
    · rename_i hit
      have := path_length hit.2.2.2.1
      simp at old
      omega
    · rfl
```

#### final_child_eq

A distinct-name child at the deadline reads the parent at the sender if the receiver updated and obtained that report. A self-report is a local copy.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L39)

```lean
/-- Final child and parent slots at their respective owners. A self-copy uses
the local parent. A peer copy uses the actual emission in the parent's round. -/
theorem final_child_eq (i j : Fin n) (l : List (Fin n))
    (due : l.length < f+1) (simple : (l ++ [j]).Nodup) :
    treeRun x s g f (f+1) i (l ++ [j]) =
      if live s (l.length+1) i = true ∧ (j = i ∨ emitted s g l.length j i = true)
      then treeRun x s g f (f+1) j l else none := by
  obtain ⟨parent, _, disjoint⟩ := List.nodup_append.mp simple
  have level := path_mem_iff.mpr (And.intro rfl parent)
  have fresh : j ∉ l := fun mem => disjoint j mem j (by simp) rfl
  have depth : (l ++ [j]).length = l.length+1 := by simp
  have unwritten : treeRun x s g f l.length i (l ++ [j]) = none := by
    cases slot : treeRun x s g f l.length i (l ++ [j]) with
    | none => rfl
    | some a =>
      have bound := (report_history x s g f l.length i _ a slot).2.2
      omega
  calc
    _ = treeRun x s g f (l.length+1) i (l ++ [j]) := by
      simpa only [depth] using lookup_at_depth x s g f (f+1) i (l ++ [j]) (by omega)
    _ = _ := by
      rw [lookup_received, lookup_at_depth x s g f (f+1) j l (Nat.le_of_lt due)]
      simp only [due, level, fresh, unwritten, not_false_eq_true, and_true, true_and]
```

#### lemma_6_11_child_some

A child with value v points to a parent with that same final value at its sender, including a sender that stopped partway through the send round.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L63)

```lean
/-- Lemma 6.11(2). The sender may stop during the very send that supplied this child. -/
theorem lemma_6_11_child_some {i j : Fin n} {l : List (Fin n)} {a : V}
    (seen : treeRun x s g f (f+1) i (l ++ [j]) = some a) :
    treeRun x s g f (f+1) j l = some a := by
  obtain ⟨_, level, bound⟩ := report_history x s g f (f+1) i _ a seen
  simp only [List.length_append, List.length_singleton] at bound
  rw [final_child_eq x s g f i j l (by omega) (path_simple level)] at seen
  split at seen
  · exact seen
  · contradiction
```

#### lemma_6_11_child_none_iff

Once the receiver processes that level, the child reads empty exactly when the parent is empty or the transmission from a distinct sender is missing.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L74)

```lean
/-- Lemma 6.11(3) for a raw slot. A receiver that processed the layer has an
empty child exactly when the final parent is empty or the peer send was missed. -/
theorem lemma_6_11_child_none_iff (i j : Fin n) (l : List (Fin n))
    (due : l.length < f+1) (simple : (l ++ [j]).Nodup)
    (processed : live s (l.length+1) i = true) :
    treeRun x s g f (f+1) i (l ++ [j]) = none ↔
      treeRun x s g f (f+1) j l = none ∨ (j ≠ i ∧ emitted s g l.length j i = false) := by
  rw [final_child_eq x s g f i j l due simple]
  by_cases self : j = i <;> cases emitted s g l.length j i <;> simp [processed, self]
```

#### finalDecoration

The local clock and the label depth tell whether the receiver executed the assignment. At an assigned slot the observer reads the value actually stored in the tree.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L84)

```lean
/-- Observe the actual final slot of a distinct-name label whose assignment
boundary was reached locally. Outer `none` means unwritten, `some none` an
assigned null, and `some (some a)` an assigned value. The root has depth zero. -/
def finalDecoration (i : Fin n) (l : List (Fin n)) : Option (Option V) :=
  if l.length ≤ f+1 ∧ l.Nodup ∧ live s l.length i = true then
    some (treeRun x s g f (f+1) i l)
  else none
```

#### lemma_6_11_assigned_null

When a receiver wrote null at a child, the parent was empty or a peer omitted its send. A process can stop after writing the slot.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L92)

```lean
/-- An explicit null in the sense of the printed assignment entails the
empty-parent or missed-peer alternative, including when the receiver later stops. -/
theorem lemma_6_11_assigned_null {i j : Fin n} {l : List (Fin n)}
    (assigned : finalDecoration x s g f i (l ++ [j]) = some none) :
    treeRun x s g f (f+1) j l = none ∨ (j ≠ i ∧ emitted s g l.length j i = false) := by
  unfold finalDecoration at assigned
  split at assigned
  · rename_i written
    obtain ⟨due, simple, processed⟩ := written
    simp only [List.length_append, List.length_singleton] at due processed
    exact (lemma_6_11_child_none_iff x s g f i j l due simple processed).mp (Option.some.inj assigned)
  · contradiction
```

#### lemma_6_11_null_parent_or_missed

When a child is assigned null, either its parent was assigned null or the peer omitted its send. For a local copy only the parent alternative is possible.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L105)

```lean
/-- Lemma 6.11(3) for assigned decorations. An explicit null child has an
explicit null parent at the sender, or the peer send was missed. -/
theorem lemma_6_11_null_parent_or_missed {i j : Fin n} {l : List (Fin n)}
    (assigned : finalDecoration x s g f i (l ++ [j]) = some none) :
    finalDecoration x s g f j l = some none ∨ (j ≠ i ∧ emitted s g l.length j i = false) := by
  have raw := lemma_6_11_assigned_null x s g f assigned
  unfold finalDecoration at assigned ⊢
  split at assigned
  · rename_i written
    obtain ⟨bound, simple, processed⟩ := written
    simp only [List.length_append, List.length_singleton] at bound processed
    by_cases alive : live s l.length j = true
    · have parent : l.length ≤ f+1 ∧ l.Nodup ∧ live s l.length j = true :=
        ⟨by omega, (List.nodup_append.mp simple).1, alive⟩
      simpa only [ite_eq_left parent, Option.some.injEq] using raw
    · cases crash : s j with
      | none => simp [live, crash] at alive
      | some k =>
        have past : k < l.length := by simpa [live, crash] using alive
        refine .inr ⟨?_, silent_after_crash s g j i k l.length crash past⟩
        rintro rfl
        simp [live, crash] at processed
        omega
  · contradiction
```

#### lemma_6_12_prefix

For any prefix ending in j of a populated path, its preceding label holds the same value at j. This also covers prefixes several relays away.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L130)

```lean
/-- Lemma 6.12(1). At every prefix ending in `j`, read the preceding label
in `j`'s own final tree. The suffix may contain any number of further relays. -/
theorem lemma_6_12_prefix {i j : Fin n} {l y : List (Fin n)} {a : V}
    (pre : (l ++ [j]).IsPrefix y) (seen : treeRun x s g f (f+1) i y = some a) :
    treeRun x s g f (f+1) j l = some a := by
  obtain ⟨suffix, rfl⟩ := pre
  induction suffix generalizing l j with
  | nil => exact lemma_6_11_child_some x s g f (by simpa using seen)
  | cons p rest ih =>
    have atRelay := ih (l := l ++ [j]) (j := p) (by simpa [List.append_assoc] using seen)
    exact lemma_6_11_child_some x s g f atRelay
```

#### lemma_6_12_origin

The first name on a populated path supplies the initial value. The empty path belongs to the observer.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L142)

```lean
/-- Lemma 6.12(2). The first name supplies the input. For the empty label
the input belongs to the observing process itself. -/
theorem lemma_6_12_origin {i : Fin n} {y : List (Fin n)} {a : V}
    (seen : treeRun x s g f (f+1) i y = some a) : x (y.head?.getD i) = a :=
  (report_history x s g f (f+1) i y a seen).1.origin
```

#### lemma_6_12_omits_observer

If i occurs on a populated label at i, stop just before its occurrence. The corresponding prefix in i’s tree already holds the same value.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L148)

```lean
/-- Lemma 6.12(3). Each populated slot has a witness for the same value in
the same tree whose label omits the observer. -/
theorem lemma_6_12_omits_observer {i : Fin n} {y : List (Fin n)} {a : V}
    (seen : treeRun x s g f (f+1) i y = some a) :
    ∃ l, i ∉ l ∧ treeRun x s g f (f+1) i l = some a := by
  by_cases inside : i ∈ y
  · obtain ⟨l, rest, rfl⟩ := List.append_of_mem inside
    have simple := path_simple (report_history x s g f (f+1) i _ a seen).2.1
    have disjoint := (List.nodup_append.mp simple).2.2
    exact ⟨l, fun mem => disjoint i mem i (by simp) rfl,
      lemma_6_12_prefix x s g f ⟨rest, by simp⟩ seen⟩
  · exact ⟨y, inside, seen⟩
```

#### report_history

Follow any populated slot back one level at a time. Each step is a real send to a surviving receiver or a surviving local copy.

[Lean source](../DistributedAlgorithms/StoppingTreeAgreement.lean#L21)

```lean
/-- A nonempty slot has the corresponding first input and the real, time-indexed history. -/
theorem report_history (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f t : Nat)
    (q : Fin n) (l : List (Fin n)) (a : V) (seen : treeRun x s g f t q l = some a) :
    Report x s g a q l ∧ l ∈ paths n l.length ∧ l.length ≤ t := by
  induction t generalizing q l with
  | zero =>
    cases l with
    | nil => exact ⟨.root q (by simpa [treeRun] using seen),by simp [paths],by simp⟩
    | cons b u => simp [treeRun] at seen
  | succ h ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
    · exact ⟨.root q (Option.some.inj ((lookup_root x s g f _ q).symm.trans seen)),
        by simp [paths],by simp⟩
    · simp only [List.concat_eq_append] at *
      rw [lookup_received] at seen
      split at seen
      · rename_i hit
        obtain ⟨_,alive,gate,mem,fresh⟩ := hit
        have len := path_length mem
        obtain ⟨hist,_,_⟩ := ih _ _ seen
        exact ⟨.extend hist fresh (len ▸ alive) (len ▸ gate),by simpa [len] using path_extend mem fresh,
          by simp [len]⟩
      · obtain ⟨hist,mem,le⟩ := ih _ _ seen
        exact ⟨hist,mem,by omega⟩
```

#### first_route

Trace the first discovery of a value backwards in full-set flooding. First-arrival times strictly decrease, so the senders on this path are distinct.

[Lean source](../DistributedAlgorithms/StoppingFirstRoute.lean#L59)

```lean
/-- A first arrival has a simple consecutive route with strictly earlier first arrivals. -/
theorem first_route (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (a : V) (t : Nat) (q : Fin n) (alive : live s t q = true) (fresh : FirstAt x s g a t q) :
    ∃ path, Route x s g a t q path ∧ path.length = t ∧ path.Nodup ∧ q ∉ path ∧
      ∀ p ∈ path, ∃ d < t, FirstAt x s g a d p := by
  induction t generalizing q with
  | zero =>
    have own : x q = a := by simpa [run, eq_comm] using fresh.1
    exact ⟨[],.start q own,rfl,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨p,sent,lp,fp⟩ := first_source x s g a t q alive fresh
    obtain ⟨path,route,length,nd,notIn,older⟩ := ih p lp fp
    have hist (v) (hv : v ∈ path++[p]) : ∃ d < t+1, FirstAt x s g a d v := by
      rcases List.mem_append.mp hv with old | last
      · obtain ⟨d,lt,fd⟩ := older v old
        exact ⟨d,by omega,fd⟩
      · obtain rfl : v=p := by simpa using last
        exact ⟨t,by omega,fp⟩
    refine ⟨path++[p], .step route sent alive notIn,by simp [length],?_,?_,hist⟩
    · exact List.nodup_append.mpr ⟨nd,by simp,by
        intro u hu v hv eq
        have h : v = p := by simpa using hv
        exact notIn ((eq.trans h) ▸ hu)⟩
    · intro h
      obtain ⟨d,lt,fd⟩ := hist q h
      exact fresh.2 d lt fd.1
```

#### route_in_tree

Induct over the actual first-arrival route under the same crash schedule and per-port mask to find its report in the receiving tree.

[Lean source](../DistributedAlgorithms/StoppingTreeAgreement.lean#L46)

```lean
/-- A first-arrival certificate in the full-set execution materializes in this actual tree. -/
theorem route_in_tree [DecidableEq V] {x : Fin n → V} {s : Schedule n} {g : PartialSends n}
    {a : V} {t q l} (route : Route x s g a t q l) (f : Nat) (time : t ≤ f+1) :
    l ∈ paths n t ∧ treeRun x s g f t q l = some a := by
  induction route with
  | start p own => exact ⟨by simp [paths],by simp [treeRun,own]⟩
  | @step h p q l _ sent alive fresh ih =>
    obtain ⟨mem,seen⟩ := ih (by omega)
    exact ⟨path_extend mem fresh,by rw [lookup_received]; simp [show h<f+1 by omega,alive,sent,mem,fresh,seen]⟩
```

#### learned_values_match_full

Read populated slots across all retained levels. Up to and including the deadline, each process knows exactly the values it knows in full-set flooding.

[Lean source](../DistributedAlgorithms/StoppingTreeAgreement.lean#L98)

```lean
theorem learned_values_match_full [DecidableEq V] (x : Fin n → V) (s : Schedule n)
    (g : PartialSends n) (f t : Nat) (q : Fin n) (a : V) (time : t ≤ f+1) :
    a ∈ learnedValues x s g f t q ↔ a ∈ run x s g t q := by
  simp only [learnedValues,List.mem_filterMap,List.mem_flatMap,List.mem_range,Nat.min_eq_left time]
  constructor
  · rintro ⟨l,_,seen⟩
    obtain ⟨hist,_,le⟩ := report_history _ _ _ _ _ _ _ _ seen
    have member := report_in_full hist
    have persist (u) (later : l.length ≤ u) : a ∈ run x s g u q := by
      induction later with
      | refl => exact member
      | step _ ih => exact retains _ _ _ _ _ _ ih
    exact persist t le
  · intro mem
    obtain ⟨l,hl,le,seen⟩ := tree_of_full _ _ _ _ _ _ _ time mem
    exact ⟨l,⟨l.length,by omega,hl⟩,seen⟩
```

#### lemma_6_13_learned_values_agree

With at most f crashes, each value occurs at one process live after f+1 rounds exactly when it occurs at any other process live then.

[Lean source](../DistributedAlgorithms/StoppingTreeLabels.lean#L161)

```lean
/-- Lemma 6.13. Any two processes that reach the deadline have the same W
by membership, even if one of them is scheduled to stop later. -/
theorem lemma_6_13_learned_values_agree [DecidableEq V] (budget : (events s).length ≤ f)
    (i j : Fin n) (hi : live s (f+1) i = true) (hj : live s (f+1) j = true) (a : V) :
    a ∈ learnedValues x s g f (f+1) i ↔ a ∈ learnedValues x s g f (f+1) j := by
  rw [learned_values_match_full x s g f _ i a (Nat.le_refl _),
    learned_values_match_full x s g f _ j a (Nat.le_refl _)]
  exact sets_at_deadline x s g f budget i j hi hj a
```

#### decision_matches_full

At the deadline a survivor chooses the unique learned value or the default. The result agrees with full-set flooding, including the absence of a decision for stopped processes.

[Lean source](../DistributedAlgorithms/StoppingTreeAgreement.lean#L119)

```lean
theorem decision_matches_full [DecidableEq V] (x : Fin n → V) (s : Schedule n)
    (g : PartialSends n) (d : V) (f : Nat) (q : Fin n) :
    treeDecision x s g d f q = decision x s g d f q := by
  simp only [treeDecision,decision]
  congr 2
  exact decideValue_ext d (fun a => learned_values_match_full _ _ _ _ _ _ a (by omega))
```

#### agreement

With at most f scheduled crashes, any two decisions returned by the tree protocol have the same value.

[Lean source](../DistributedAlgorithms/StoppingTreeAgreement.lean#L126)

```lean
theorem agreement [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f : Nat) (budget : (events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : treeDecision x s g d f u = some a) (dv : treeDecision x s g d f v = some b) : a = b := by
  rw [decision_matches_full] at du dv
  exact StoppingConsensus.agreement _ _ _ _ _ budget _ _ _ _ du dv
```

#### termination

A process that never stops can observe its decision from boundary f+1 onward.

[Lean source](../DistributedAlgorithms/StoppingTreeAgreement.lean#L146)

```lean
theorem termination [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f : Nat) (q : Fin n) (never : s q = none) :
    ∃ a, ∀ t ≥ f+1, treeObserve x s g d f t q = some a := by
  simpa only [observation_matches_full] using StoppingConsensus.termination x s g d f q never
```

#### unanimous_validity

When everyone starts with v, every process live at the deadline returns v.

[Lean source](../DistributedAlgorithms/StoppingTreeAgreement.lean#L132)

```lean
theorem unanimous_validity [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d a : V) (all : ∀ i, x i = a) (f : Nat) (q : Fin n) (alive : live s (f+1) q = true) :
    treeDecision x s g d f q = some a := by
  rw [decision_matches_full]
  exact StoppingConsensus.unanimous_validity _ _ _ _ _ all _ _ alive
```

#### packetMessages_bound

Count occupied directed ports, including sends to stopped receivers. Through boundary t there are at most min(t,f+1)n(n−1) physical bundles.

[Lean source](../DistributedAlgorithms/StoppingTreeTraffic.lean#L41)

```lean
theorem packetMessages_bound {n : Nat} {V : Type} (input : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f t : Nat) :
    packetMessages input s g f t ≤ min t (f+1) * (n * (n-1)) := by
  rw [packetMessages_eq_bundleMessages]
  exact bundle_messages_bound s g f t
```

#### bundle_length_le_pow

In zero-based round h, one physical bundle holds at most (n−1)^h labelled entries, including explicit missing values.

[Lean source](../DistributedAlgorithms/StoppingTreeTraffic.lean#L106)

```lean
/-- Every concrete bundle has at most `(n-1)^h` entries, including bottom entries. -/
theorem bundle_length_le_pow {n : Nat} {V : Type} (h : Nat) (p : Fin n) (tree : Tree n V) :
    (bundle h p tree).length ≤ (n-1)^h := by
  rw [bundle_length]
  induction h with
  | zero => simp [paths]
  | succ h ih =>
    have step := filtered_flat_bound p (paths n h)
    change ((paths n (h+1)).filter fun a => p ∉ a).length ≤ _
    change (((paths n h).flatMap extensions).filter fun a => p ∉ a).length ≤ _
    exact Nat.le_trans step (by simpa [Nat.pow_succ] using Nat.mul_le_mul_right (n-1) ih)
```

#### update

Append the child of the chosen local offer and the children of delivered peer reports. When the cache is empty, scan the peer ports in order and retain the first report that differs from the root.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L58)

```lean
def update (own : V) (v : Fin n) (t : Nat) (st : State n V)
    (self : Option (Report n V)) (inbox : Fin n → Option (Report n V)) : State n V :=
  let peers := children inbox
  let slots := st.slots ++ (self.map (·.child v)).toList ++ peers
  let first := match st.first with
    | some w => some w
    | none => (peers.find? (fun r => r.value != own)).map (t, ·)
  ⟨slots, first⟩
```

#### first_conflict

The first differing peer report fixes both the value and its exact child label. Two peers can forward the same value on different paths.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L178)

```lean
/-- Changes to the cache can only select an actual child from this round's peer inbox. -/
theorem first_conflict (t : Nat) (v : Fin n) (alive : live s (t+1) v = true)
    (old : (run x s g f t v).first = none) :
    (run x s g f (t+1) v).first =
      ((children (fun u => packet x s g f t u v)).find? (fun r => r.value != x v)).map (t, ·) := by
  rw [run_step x s g f t v alive]
  simp [update, old]
```

#### offered_parent

The transmitted value is present at the advertised parent slot. Its label has one identifier per completed round, excludes the sender, and has length at most f.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L440)

```lean
/-- A broadcast at a live pre-state reads the claimed parent at level t.
The appended sender is admissible. The transmitted parent has at most f names. -/
theorem offered_parent {t u r} (sent : offer x s g f t u = some r) :
    lookup (run x s g f t u) r.label = some r.value ∧
    r.label ∈ paths n t ∧ u ∉ r.label ∧ r.label.length = t ∧ t ≤ f := by
  unfold offer at sent
  split at sent
  · have hist := payload_history x s g f sent
    exact ⟨(lookup_iff ..).mpr (payload_mem x s g f sent), hist.level, hist.fresh,
      path_length hist.level, (payload_cases x s g f sent).1⟩
  · contradiction
```

#### packet_projects

Under identical inputs, stop times and crash fragments, erasing the label on an actual peer packet gives exactly the OptFloodSet packet at that port.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L158)

```lean
theorem packet_projects (t : Nat) (u v : Fin n) :
    (packet x s g f t u v).map Report.value =
      SparseStopping.packet s g t (SparseStopping.payload x s g f t) u v := by
  simp only [packet, map_packet, payload_projects]
```

#### values_match_learned

Membership among the decorated values agrees with the OptFloodSet learned set, including the root and conflicting values received after the first witness.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L262)

```lean
/-- Erasing the whole tree by value membership gives the semantic OW, even
after the first witness and at a process that has frozen. -/
theorem values_match_learned (t : Nat) (v : Fin n) (a : V) :
    a ∈ values (run x s g f t v) ↔ a ∈ OptFloodSet.learned x s g f t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hl : live s (t+1) v with
    | false => simpa only [frozen x s g f t v hl, OptFloodSet.learned, hl, Bool.false_eq_true,
        ite_false] using ih
    | true =>
      rw [run_step x s g f t v hl]
      simp only [values, update, List.map_append, List.mem_append, children_map, inbox,
        packet_projects, OptFloodSet.learned, hl, ite_true]
      change (_ ∨ _) ∨ _ ↔ _ ∨ _
      constructor
      · rintro ((old | self) | peer)
        · exact .inl (ih.mp old)
        · obtain ⟨e, mem, rfl⟩ := List.mem_map.mp self
          obtain ⟨r, ps, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
          exact .inl (ih.mp (List.mem_map.mpr ⟨r, payload_mem x s g f ps, rfl⟩))
        · exact .inr peer
      · rintro (old | peer)
        · exact .inl (.inl (ih.mpr old))
        · exact .inr peer
```

#### offer_on_first_conflict

A positive-round offer occurs at a live sender exactly when its tree first acquired a value different from its input at the preceding update and the deadline permits another send.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L561)

```lean
/-- Through the send horizon, a process makes its one later offer exactly
when this update first changed the value set from singleton to diverse. -/
theorem offer_on_first_conflict (t : Nat) (u : Fin n) :
    (offer x s g f (t+1) u).isSome = true ↔ live s (t+1) u = true ∧ t+1 ≤ f ∧
      (∀ a ∈ values (run x s g f t u), a = x u) ∧
      (∃ a ∈ values (run x s g f (t+1) u), a ≠ x u) := by
  rw [← quiet_iff]
  have conflict : (∃ a ∈ values (run x s g f (t+1) u), a ≠ x u) ↔
      (run x s g f (t+1) u).first ≠ none := by
    change _ ↔ ¬ (run x s g f (t+1) u).first = none
    rw [quiet_iff]
    simp
  rw [conflict, Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, sent⟩
    obtain ⟨alive, time, stored⟩ := (offer_relay_iff ..).mp sent
    refine ⟨alive, time, ?_, by simp [stored]⟩
    rcases cache_cases x s g f stored with old | ⟨quiet, _⟩
    · have impossible := (cache_history x s g f old).level
      have len := path_length impossible
      have bound := (slot_history x s g f (cached_mem x s g f old)).1
      omega
    · exact quiet
  · rintro ⟨alive, time, quiet, installed⟩
    obtain ⟨⟨k, r⟩, stored⟩ := Option.ne_none_iff_exists'.mp installed
    rcases cache_cases x s g f stored with old | ⟨_, _, eq, _⟩
    · rw [quiet] at old; contradiction
    · exact ⟨r, (offer_relay_iff ..).mpr ⟨alive, time, eq ▸ stored⟩⟩
```

#### decision_matches_sparse

Deciding from actual decorated values gives exactly the decision made by OptFloodSet at the same process, including the absent decision of a process stopped before the deadline.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L624)

```lean
theorem decision_matches_sparse (d : V) (v : Fin n) :
    decision x s g f d v = SparseStopping.decision x s g d f v := by
  simp only [decision, SparseStopping.decision, choice_projects]
```

#### agreement

If at most f processes stop and two processes decide at the deadline, their decision values agree. The trees themselves can have different labelled slots.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L635)

```lean
theorem agreement (d : V) (budget : (StoppingConsensus.events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : decision x s g f d u = some a) (dv : decision x s g f d v = some b) : a = b := by
  rw [decision_matches_sparse] at du dv
  exact SparseStopping.agreement x s g f d budget u v a b du dv
```

#### unanimous_validity

If every process starts with the same value, each process live at the decision boundary decides that value.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L640)

```lean
theorem unanimous_validity (d val : V) (all : ∀ v, x v = val) (v : Fin n)
    (alive : live s (f+1) v = true) : decision x s g f d v = some val := by
  rw [decision_matches_sparse]
  exact SparseStopping.unanimous_validity x s g f d val all v alive
```

#### termination

A process still live at f+1 has a decision observable from that boundary onward.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L645)

```lean
/-- A process reaching the deadline observes its one decision at every later
boundary, including if it subsequently stops. Earlier observations are empty. -/
theorem termination (d : V) (v : Fin n) (alive : live s (f+1) v = true) :
    ∃ a, ∀ t, observe x s g f d t v = if f+1 ≤ t then some a else none := by
  exact ⟨StoppingConsensus.decideValue d (values (run x s g f (f+1) v)),
    fun t => by simp [observe, decision, alive]⟩
```

#### offerRounds_bound

In every finite prefix, a process schedules at most two nonempty broadcasts while live. Its crash fragment can deliver one of those broadcasts to fewer peers.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L656)

```lean
theorem offerRounds_bound (T : Nat) (u : Fin n) : (offerRounds x s g f T u).length ≤ 2 := by
  let rounds := offerRounds x s g f T u
  have nd : rounds.Nodup := (List.nodup_range).filter _
  by_cases pos : ∃ t ∈ rounds, 0 < t
  · obtain ⟨h, mem, ph⟩ := pos
    have val {k} (hk : k ∈ rounds) : ∃ r, offer x s g f k u = some r :=
      Option.isSome_iff_exists.mp (List.mem_filter.mp hk).2
    have subset : rounds ⊆ [0, h] := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | pt
      · simp
      · obtain ⟨p, hp⟩ := val ht
        obtain ⟨q, hq⟩ := val mem
        simp [unique_rebroadcast x s g f pt ph hp hq]
    exact nd.length_le_of_subset subset
  · have subset : rounds ⊆ [0] := by
      intro t ht
      exact List.mem_singleton.mpr (Nat.eq_zero_of_not_pos (fun pt => pos ⟨t, ht, pt⟩))
    exact Nat.le_trans (nd.length_le_of_subset subset) (by decide)
```

#### messages_bound

Summing nonempty directed peer packets over any prefix gives at most 2n(n−1). A local copy adds no packet.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L714)

```lean
/-- Physical directed nonempty sends, including sends to a stopped receiver.
A local decoration costs zero peer packets. Parent labels contain at most f
process IDs by `offered_parent`. With fixed-width b-bit IDs the name sequence
in a parent of length t uses t*b bits. Framing and the value encoding are separate. -/
theorem messages_bound (T : Nat) : messages x s g f T ≤ 2*n*(n-1) := by
  rw [messages_match_sparse]
  exact SparseStopping.messages_bound x s g f T
```

#### lookup_child_iff

For a child ending in u, check the round determined by its parent depth. The receiver must have executed that update and received exactly that parent label and value from u, or used its own matching local offer.

[Lean source](../DistributedAlgorithms/OptEIGStop.lean#L498)

```lean
/-- Exact lookup for every nonroot slot, also after freezing. A missing or
unscheduled source leaves it null. The local source uses only the scheduled
offer. A delivered peer packet affects the slot only if the receiver updates. -/
theorem lookup_child_iff (T : Nat) (v u : Fin n) (l : List (Fin n)) (a : V) :
    lookup (run x s g f T v) (l ++ [u]) = some a ↔
    l.length < T ∧ live s (l.length+1) v = true ∧
      decorationSource x s g f l.length u v = some ⟨l, a⟩ := by
  induction T with
  | zero => simp [lookup, run]
  | succ t ih =>
    rw [child_step, ih]
    constructor
    · rintro (⟨lt, got⟩ | ⟨hl, src⟩)
      · exact ⟨Nat.lt_succ_of_lt lt, got⟩
      · have eq := source_depth x s g f src
        rw [eq]
        exact ⟨Nat.lt_succ_self _, hl, src⟩
    · rintro ⟨lt, got⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | now
      · exact .inl ⟨earlier, got⟩
      · exact .inr (now ▸ got)
```

<a id="authenticated-agreement"></a>

## §6.2.4 · How do signatures prevent last-round disagreement?

Trace a delayed chain through its first honest signing round, then compare the thresholds for designated-sender broadcast and multi-input consensus.

#### accept

In round k the chain must have exactly k distinct signers, begin with the designated origin, and match the session and origin. A separate verifier checks signatures.

[Lean source](../DistributedAlgorithms/AuthenticatedBroadcast.lean#L20)

```lean
/-- Syntactic and timing checks after signature verification. -/
def accept {n : Nat} {V : Type} (session : Nat) (origin : Fin n)
    (round : Nat) (c : Certificate n V) : Bool :=
  c.session == session && c.origin == origin && c.signers.length == round &&
    wellFormed c
```

#### run

The honest origin signs its own input in round one. Each honest relay appends its name to every freshly accepted chain omitting that relay, broadcasts it and simulates receipt locally.

[Lean source](../DistributedAlgorithms/AuthenticatedBroadcast.lean#L79)

```lean
/-- Boundary states. A correct sender's entire outbox is delivered to every
    recipient, including itself as local simulation; arbitrary traffic is
    separate. Verification and the timing check are applied at reception. -/
def run {n : Nat} {V : Type} [DecidableEq V] (e : Execution n V) :
    Nat → Fin n → Local n V
  | 0 => fun _ => ⟨[], []⟩
  | k + 1 => fun receiver =>
    let old := run e k
    let arrival := (List.finRange n).flatMap fun sender =>
      (if e.good sender && k + 1 ≤ e.f + 1 then phaseOut e.session e.origin e.input (k + 1)
          sender (old sender).accepted else []) ++ faultyInbox e (k + 1) sender receiver
    let accepted := received e.verify e.session e.origin (k + 1) arrival
    ⟨accepted, remember (old receiver).values accepted⟩
```

#### Authentic

On a verified in-instance chain from a faulty port, every honest signature must match a prefix actually issued by that signer by then, including session, origin, value and order. Correct signing also requires honest outputs to verify.

[Lean source](../DistributedAlgorithms/AuthenticatedBroadcast.lean#L102)

```lean
/-- Ideal authenticity, stated only in terms of exact computed output records.
    This is an execution restriction, not a theorem or an axiom. Each honest
    occurrence of a signer must have emitted that precise prefix by reception. -/
def Authentic {n : Nat} {V : Type} [DecidableEq V] (e : Execution n V) : Prop :=
  ∀ k port receiver c, c ∈ faultyInbox e k port receiver → e.verify c = true → wellFormed c = true →
    c.session = e.session → c.origin = e.origin →
    ∀ j signer, 0 < j → j ≤ c.signers.length → c.signers[j - 1]? = some signer →
      e.good signer = true →
      ∃ t, t ≤ k ∧ { c with signers := c.signers.take j } ∈ sent e t signer
```

#### catch_up

An honest signer already broadcast the prefix in its signing round. A chain of entirely faulty signers has length at most f, leaving one round for the honest observer to forward it.

[Lean source](../DistributedAlgorithms/AuthenticatedAgreement.lean#L87)

```lean
/-- A real receipt reaches all honest nodes by the deadline, either through an
    honest signed prefix or through the observing node’s next broadcast. -/
theorem catch_up (e : Execution n V) (auth : Authentic e) (keys : HonestOutputsVerify e)
    (budget : (faulty e).length ≤ e.f) (k : Nat) (q r : Fin n) (good : e.good q=true)
    (c : Certificate n V) (seen : c ∈ (run e (k+1) q).accepted) (time : k+1≤e.f+1) :
    c.value ∈ (run e (e.f+1) r).values := by
  obtain ⟨⟨p,port⟩,verified,valid⟩ := (accepted_iff _ _ _ _).mp seen
  obtain ⟨session,origin,length,_,distinct⟩ := (form_iff _ _ _).mp valid
  rcases port with localSend | byz
  · exact persists_to _ _ _ _ _ time (broadcast_reaches _ keys _ _ _ _ localSend)
  · by_cases signed : ∃ u ∈ c.signers, e.good u=true
    · obtain ⟨u,member,honest⟩ := signed
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp member
      have idx : c.signers[i]?=some u := (List.getElem?_eq_getElem hi).trans (congrArg some eq)
      have formed : wellFormed c = true := by simp only [accept,Bool.and_eq_true] at valid; exact valid.2
      obtain ⟨j,le,issued⟩ := auth _ _ _ _ byz verified formed session origin (i+1) u (by omega) (by omega) (by simpa using idx) honest
      exact persists_to _ _ _ _ _ (Nat.le_trans le time) (broadcast_reaches e keys j u r {c with signers := c.signers.take (i+1)} issued)
    · have fresh : q ∉ c.signers := fun h => signed ⟨q,h,good⟩
      have next : k+2 ≤ e.f+1 := by
        apply Classical.byContradiction
        intro h
        exact signed (has_good e c distinct (by omega))
      have issued : relay q c ∈ sent e (k+2) q := by
        simp [sent,good,next,phaseOut,outbox]
        exact ⟨c,⟨seen,fresh⟩,rfl⟩
      exact persists_to _ _ _ _ _ next (broadcast_reaches e keys (k+2) q r (relay q c) issued)
```

#### sets_agree

A faulty origin may equivocate. By the end of round f+1 all honest receivers have extensionally equal value sets, including the empty and conflicting cases.

[Lean source](../DistributedAlgorithms/AuthenticatedAgreement.lean#L114)

```lean
/-- At the deadline honest observers have identical sets of accepted values. -/
theorem sets_agree (e : Execution n V) (auth : Authentic e) (keys : HonestOutputsVerify e)
    (budget : (faulty e).length ≤ e.f) (q r : Fin n) (hq : e.good q=true) (hr : e.good r=true)
    (v : V) : v ∈ (run e (e.f+1) q).values ↔ v ∈ (run e (e.f+1) r).values := by
  have sound (p u : Fin n) (good : e.good p=true) (k : Nat) (time : k≤e.f+1)
      (m : v ∈ (run e k p).values) : v ∈ (run e (e.f+1) u).values := by
    induction k with
    | zero => simp [run] at m
    | succ k ih =>
      rcases (remember_iff _ _ _ _).mp m with retained | ⟨c,seen,rfl⟩
      · exact ih (by omega) retained
      · exact catch_up _ auth keys budget k p u good c seen time
  exact ⟨sound q r hq _ (by omega),sound r q hr _ (by omega)⟩
```

#### honest_origin

The first broadcast delivers the origin’s input. Tracing a verified chain to its first signature shows that it cannot introduce another value from that honest origin.

[Lean source](../DistributedAlgorithms/AuthenticatedAgreement.lean#L171)

```lean
theorem honest_origin (e : Execution n V) (auth : Authentic e) (keys : HonestOutputsVerify e)
    (honest : e.good e.origin=true) (d : V) (q : Fin n) : decision e d q = e.input e.origin := by
  have initialSend : initial e.session e.origin (e.input e.origin) ∈ sent e 1 e.origin := by
    simp [sent,honest,phaseOut]
  have delivered := broadcast_reaches _ keys 1 e.origin q _ initialSend
  have has := persists_to e 1 (e.f+1) q (e.input e.origin) (by omega) delivered
  have unique (k : Nat) (v : V) (mem : v ∈ (run e k q).values) : v=e.input e.origin := by
    induction k with
    | zero => simp [run] at mem
    | succ k ih =>
      rcases (remember_iff _ _ _ _).mp mem with earlier | ⟨c,seen,rfl⟩
      · exact ih earlier
      · exact origin_reports _ auth honest _ _ _ seen
  have ext (v : V) : v ∈ (run e (e.f+1) q).values ↔ v ∈ [e.input e.origin] := by
    simpa only [List.mem_singleton] using (show _ ↔ v=e.input e.origin from ⟨unique _ v,fun eq => eq ▸ has⟩)
  exact (StoppingConsensus.decideValue_ext d ext).trans (by simp [StoppingConsensus.decideValue])
```

#### observations_agree

Origins share the session, input assignment, faulty identities and round budget. The resulting vectors at honest receivers agree coordinate by coordinate.

[Lean source](../DistributedAlgorithms/AuthenticatedConsensus.lean#L83)

```lean
theorem observations_agree {n : Nat} {V : Type} [DecidableEq V]
    (c : Configuration n V) (auth : ∀ i, Authentic (instanceFor c i))
    (keys : ∀ i, HonestOutputsVerify (instanceFor c i))
    (budget : (faultyOrigins c).length ≤ c.f) (fallback : V) (q r : Fin n)
    (hq : c.good q = true) (hr : c.good r = true) :
    observations c fallback q = observations c fallback r := by
  funext i
  exact AuthenticatedBroadcast.decision_agrees (instanceFor c i) (auth i) (keys i)
    budget fallback q r hq hr
```

#### honest_unanimity

When n>2f and all honest inputs equal v, at least n−f origin coordinates equal v. Strict-majority selection returns v. At n=2f the vector can tie.

[Lean source](../DistributedAlgorithms/AuthenticatedConsensus.lean#L101)

```lean
theorem honest_unanimity {n : Nat} {V : Type} [DecidableEq V]
    (c : Configuration n V) (auth : ∀ i, Authentic (instanceFor c i))
    (keys : ∀ i, HonestOutputsVerify (instanceFor c i))
    (budget : (faultyOrigins c).length ≤ c.f) (size : 2 * c.f < n)
    (v fallback : V) (q : Fin n) (inputs : ∀ i, c.good i = true → c.input i = v) :
    decision c fallback q = v := by
  have observed : ∀ i, c.good i = true → observations c fallback q i = v := by
    intro i hi
    exact (AuthenticatedBroadcast.honest_origin (instanceFor c i) (auth i) (keys i) hi fallback q).trans (inputs i hi)
  have hm := count_mono
    (fun i => decide (¬ decide (observations c fallback q i = v) = true))
    (fun i => !(c.good i)) (List.finRange n) (by
      intro i _ hi
      simp only [decide_eq_true_eq] at hi
      cases hg : c.good i with
      | false => simp
      | true => exact False.elim (hi (by simp [observed i hg])))
  have hp := List.length_eq_countP_add_countP
    (fun i => decide (observations c fallback q i = v)) (l := List.finRange n)
  simp only [List.length_finRange] at hp
  have hb : (List.finRange n).countP (fun i => !(c.good i)) ≤ c.f := by
    simpa [faultyOrigins, List.countP_eq_length_filter] using budget
  apply select_of_majority
  unfold count
  omega
```

#### stock

An honest process starts with one credential. A faulty process may hold several or none. The verifier admits source values from the union of these stocks in this run.

[Lean source](../DistributedAlgorithms/SourceSignedEIGModel.lean#L64)

```lean
def stock (e : Execution n V) (p : Fin n) :=
  if e.good p then [e.input p] else e.faultyStock p
```

#### localOut

The first send authenticates the input. Later the ordinary algorithm signs every fresh path from the preceding layer. The optimized algorithm can select the first conflicting decoration and extend its exact path.

[Lean source](../DistributedAlgorithms/SourceSignedEIGModel.lean#L107)

```lean
/-- Send index zero is round one. Only the preceding local state, input and
public run parameters are available to the signing algorithm. -/
def localOut (mode : Mode) (own : Credential V) (k : Nat) (p : Fin n) (s : Local n V) :=
  if k = 0 then [(⟨own, []⟩ : Report n V).sign p]
  else ((parents mode own.value s).filter fun c => p ∉ c.outerFirst).map (·.sign p)
```

#### valid

The verifier checks the run, the source value, the round, the sending port, distinct signers and every honest signed prefix against records actually issued.

[Lean source](../DistributedAlgorithms/SourceSignedEIGModel.lean#L122)

```lean
/-- Every receiver uses the same verifier, including on self delivery. An old
signature still verifies in a later enclosing path. Timing applies to the
outer message, whose last signer must equal the authenticated physical port. -/
def valid (e : Execution n V) (log : Log n V) (round : Nat) (port : Fin n)
    (c : Report n V) : Bool :=
  decide (c.source.domain = e.domain ∧ c.source.value ∈ supply e ∧
    c.outerFirst.length = round ∧ c.outerFirst.head? = some port ∧
    c.outerFirst.Nodup ∧ signatures e log c.source c.outerFirst = true)
```

#### exact_prefix_emitted

Select any honest signer in a newly received path. That process issued the exact prefix, including the source credential, by this boundary.

[Lean source](../DistributedAlgorithms/SourceSignedEIGDelivery.lean#L264)

```lean
/-- Any honest signer inside a received path emitted exactly the indicated
prefix (including the source credential) no later than this reception. -/
theorem exact_prefix_emitted (k : Nat) (q p : Fin n) {c : Report n V}
    (seen : c ∈ (localState m e (k+1) q).layer) (good : e.good p = true)
    (outer inner : List (Fin n)) (path : c.outerFirst = outer ++ p :: inner) :
    ∃ t ≤ k+1, (⟨c.source, p :: inner⟩ : Report n V) ∈ sent m e t p := by
  obtain ⟨u, ok⟩ := layer_valid m e k q seen
  have signed := ((valid_iff e _ _ _ _).mp ok).2.2.2.2.2
  rw [path] at signed
  exact (logged_iff m e _ _ _).mp (signature_suffix e _ _ _ _ _ good signed)
```

#### optimized_relay_once

After its input broadcast, an honest optimized sender can issue at most one signed report. A second path carrying its own value leaves that opportunity available.

[Lean source](../DistributedAlgorithms/SourceSignedEIG.lean#L102)

```lean
/-- Two optimized sends after the root must be the same record in the same
round. A same-value arrival can never consume the optional send. -/
theorem optimized_relay_once (i j : Nat) (p : Fin n) {c d : Report n V}
    (hc : c ∈ sent .optimized e (i+2) p) (hd : d ∈ sent .optimized e (j+2) p) :
    i = j ∧ c = d := by
  have ordered {u v : Nat} {x y : Report n V} (hx : x ∈ sent .optimized e (u+2) p)
      (hy : y ∈ sent .optimized e (v+2) p) : ¬ u < v := by
    intro lt
    obtain ⟨_, a, found, _, _⟩ := optimized_relay_choice e u p hx
    have kept := slot_retained .optimized e p (by omega : u+1 ≤ v)
      (List.mem_append_right _ (List.mem_of_find?_eq_some found))
    have unspent := (optimized_relay_choice e v p hy).1
    rw [older_succ] at unspent
    exact List.any_eq_false.mp unspent a kept (List.find?_some found)
  have ij := ordered hc hd
  have ji := ordered hd hc
  obtain rfl : i = j := by omega
  obtain ⟨_, a, fa, _, rfl⟩ := optimized_relay_choice e i p hc
  obtain ⟨_, b, fb, _, rfl⟩ := optimized_relay_choice e i p hd
  rw [Option.some.inj (fa.symm.trans fb)]
  exact ⟨rfl, rfl⟩
```

#### conflict_spreads

An accepted chain containing an honest signer has an honest broadcast behind it. A chain consisting only of faulty signers has length at most f, leaving a round for the first honest observer to relay a conflict.

[Lean source](../DistributedAlgorithms/SourceSignedEIG.lean#L132)

```lean
/-- Once an honest observer retains a value different from its own input, all
honest observers retain some such value by the deadline. The particular first
conflict forwarded by another observer may differ. -/
theorem conflict_spreads (admitted : Admissible e) (q : Fin n) (good : e.good q = true)
    (k : Nat) (due : k ≤ e.f+1) (seen : Conflict (e.input q) (localState m e k q)) (r : Fin n) :
    Conflict (e.input q) (localState m e (e.f+1) r) := by
  induction k with
  | zero => simp [Conflict, local_zero, Local.slots, root] at seen
  | succ k ih =>
    by_cases earlier : Conflict (e.input q) (localState m e k q)
    · exact ih (by omega) earlier
    have old (b : Report n V) (mem : b ∈ (localState m e (k+1) q).older) :
        b.source.value = e.input q := by
      rw [older_succ] at mem
      exact Classical.byContradiction fun other => earlier ⟨b, mem, other⟩
    obtain ⟨c, recent, other, found⟩ := first_choice _ _ old seen
    by_cases signed : ∃ p ∈ c.outerFirst, e.good p = true
    · obtain ⟨p, hp, honest⟩ := signed
      obtain ⟨outer, inner, path⟩ := List.append_of_mem hp
      obtain ⟨t, le, issued⟩ := exact_prefix_emitted m e k q p recent honest outer inner path
      exact ⟨_, broadcast_retained m e issued (Nat.le_trans le due) r, other⟩
    · obtain ⟨p, verified⟩ := layer_valid m e k q recent
      obtain ⟨_, _, depth, _, simple, _⟩ := (valid_iff e _ _ _ _).mp verified
      have bound := faulty_path_bound e admitted.1 _ simple signed
      have room : k+1 ≤ e.f := depth ▸ bound
      have fresh : q ∉ c.outerFirst := fun mem => signed ⟨q, mem, good⟩
      have issued := selected_relay m e k q good room fresh old found
      exact ⟨_, broadcast_retained m e issued (by omega) r, other⟩
```

#### agreement

Different honest roots reach all honest observers in round one. With a common root, either all honest observers keep only that value or all see a conflict by the deadline. Both algorithms therefore agree under f < n and at most f Byzantine participants.

[Lean source](../DistributedAlgorithms/SourceSignedEIG.lean#L213)

```lean
/-- Honest agreement at f+1, for either labelled algorithm and every admitted
traffic function. There is no majority hypothesis. -/
theorem agreement (admitted : Admissible e) (q r : Fin n)
    (hq : e.good q = true) (hr : e.good r = true) : decision m e q = decision m e r := by
  by_cases common : ∀ p, e.good p = true → e.input p = e.input q
  · rcases common_root_cases m e admitted _ common with uniform | diverse
    · exact (choose_uniform _ _ _ (value_received m e q q hq) (uniform q hq)).trans
        (choose_uniform _ _ _ (value_received m e q r hq) (uniform r hr)).symm
    · exact (choose_conflict _ _ _ (diverse q hq).1 (diverse q hq).2).trans
        (choose_conflict _ _ _ (diverse r hr).1 (diverse r hr).2).symm
  · obtain ⟨p, hp, other⟩ : ∃ p, e.good p = true ∧ e.input p ≠ e.input q := by
      apply Classical.byContradiction
      intro none
      exact common fun p hp => Classical.byContradiction fun neq => none ⟨p, hp, neq⟩
    have disagree (u : Fin n) : decision m e u = e.default :=
      choose_conflict _ _ _ (value_received m e q u hq) ⟨_, root_at_deadline m e p u hp, other⟩
    exact (disagree q).trans (disagree r).symm
```

#### singleton_validity

If every participant initially holds exactly the same single source value, every honest observer decides it. This includes the stocks of faulty participants and allows a different default.

[Lean source](../DistributedAlgorithms/SourceSignedEIG.lean#L261)

```lean
/-- If every initial stock is exactly the same singleton by membership, each
honest decision is that value. Repetition of a credential is immaterial. -/
theorem singleton_validity (v : V) (all : ∀ p w, w ∈ stock e p ↔ w = v)
    (q : Fin n) (good : e.good q = true) : decision m e q = v := by
  have own := (all q (e.input q)).mp (by simp [stock, good])
  apply choose_uniform
  · exact own ▸ value_received m e q q good
  · intro c mem
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp (slot_supplied m e q good _ mem)
    exact (all p _).mp hp
```

#### observe_before

An honest process has no decision observation before the end of round f+1.

[Lean source](../DistributedAlgorithms/SourceSignedEIG.lean#L272)

```lean
theorem observe_before (q : Fin n) (good : e.good q = true) (t : Nat) (early : t < e.f+1) : observe m e q t = none := by
  simp [observe, good, Nat.not_le_of_lt early]
```

#### observe_from

From the end of round f+1 onward each honest observation reports the same local deadline decision.

[Lean source](../DistributedAlgorithms/SourceSignedEIG.lean#L275)

```lean
theorem observe_from (q : Fin n) (good : e.good q = true) (t : Nat) (due : e.f+1 ≤ t) :
    observe m e q t = some (decision m e q) := by simp [observe, good, due]
```

#### lateRelease

With three faulty processes among five, a selective release in round three reaches one honest observer. In round four the other honest observer can follow its signed relay.

[Lean source](../DistributedAlgorithms/SourceSignedEIGExamples.lean#L68)

```lean
/-- Three of five processes are faulty. A second path for 7 in round two
leaves the optimized send available. Only 3 sees 9 in round three. Process 4
first sees 9 at the deadline. The two all-faulty paths tie in value, and
the first path in port 2's bundle supplies the selected child. -/
def lateRelease : Execution 5 Nat where
  domain := 16
  f := 3
  default := 0
  good := fun p => 3 ≤ p.val
  input := fun _ => 7
  faultyStock := fun p => if p = 0 then [7, 9] else []
  traffic := fun round p q =>
    if round = 1 ∧ p = 0 ∧ q = 3 then [some (record 7 [0])]
    else if round = 2 ∧ p = 1 ∧ q = 3 then [some (record 7 [0, 1])]
    else if round = 3 ∧ p = 2 ∧ q = 3 then [some (record 9 [1, 0, 2]), some (record 9 [0, 1, 2])]
    else []
```

<a id="two-round-views"></a>

## §6.3.1 · Which executions look identical after two rounds?

Three named processes first broadcast their inputs and then relay what the remaining peer said. Compare the complete observations of a and c across three executions and allow each identity its own deterministic decision rule.

| Observer | Executions | Input | Direct from peer 1 | Direct from peer 2 | Via peer 1 | Via peer 2 |
| --- | --- | --- | --- | --- | --- | --- |
| a | ones / splitWorld | 1 | 1 | 0 | 0 | 0 |
| c | zeros / splitWorld | 0 | 1 | 0 | 1 | 1 |

Peer order is b, c for a and a, b for c. Each relay reports what the other peer told it. Honest-input unanimity forces output 1 on the first row and 0 on the second. Both rows occur in splitWorld.

#### indistinguishable_a

The all-one and split executions give a the same complete view.

[Lean source](../DistributedAlgorithms/TwoRoundViews.lean#L31)

```lean
theorem indistinguishable_a : view ones a = view splitWorld a := by decide
```

#### indistinguishable_c

The all-zero and split executions give c the same complete view.

[Lean source](../DistributedAlgorithms/TwoRoundViews.lean#L32)

```lean
theorem indistinguishable_c : view zeros c = view splitWorld c := by decide
```

#### no_decision_rules

Unanimity constrains the rules of a and c to opposite results in the split execution.

[Lean source](../DistributedAlgorithms/TwoRoundViews.lean#L33)

```lean
/-- Impossibility for the fixed two-round reporting scheme and arbitrary final rules. -/
theorem no_decision_rules (rule : Party → View → Bool)
    (validity : ∀ w : World, ∀ val, (∀ p, p≠w.faulty → w.input p=val) →
      ∀ p, p≠w.faulty → rule p (view w p)=val)
    (agree : ∀ w : World, ∀ p q, p≠w.faulty → q≠w.faulty →
      rule p (view w p)=rule q (view w q)) : False := by
  have one := validity ones true (by intro p; cases p <;> decide) a (by decide)
  have zero := validity zeros false (by intro p; cases p <;> decide) c (by decide)
  rw [indistinguishable_a] at one
  rw [indistinguishable_c] at zero
  have same := agree splitWorld a c (by decide) (by decide)
  simp_all
```

<a id="byzantine-eig"></a>

## §6.3.2 · How can different raw reports yield the same root decision?

Compare reports at two honest receivers, then trace a branch ending in an honest sender as strict-majority resolution moves from the leaves to the root.

#### normalizeSlot

Keep a single well-formed occurrence. Missing, malformed or duplicate occurrences produce the default value. The default still counts as a vote.

[Lean source](../DistributedAlgorithms/ByzantineTree.lean#L5)

```lean
/-- A slot is accepted only when exactly one well-formed occurrence was received.
Unexpected labels are ignored by selecting occurrences for the expected label first. -/
def normalizeSlot {V : Type} (occurrences : List (Option V)) : Option V :=
  match occurrences with
  | [some v] => some v
  | _ => none
```

#### honestWire_lookup

A port identifies its immediate sender. The honest sender forms a finite previous-layer bundle, and the receiver reads the requested slot from that bundle.

[Lean source](../DistributedAlgorithms/ByzantineTree.lean#L112)

```lean
theorem honestWire_lookup {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → V) (l : List (Fin n)) :
    parseHonest p l (honestWire h p tree) =
      if l.length = h ∧ l.Nodup ∧ p ∉ l then [some (tree l)] else [] := by
  simp only [parseHonest, honestWire, ↓reduceIte, honestBundle_lookup]
  by_cases H : l.length = h ∧ l.Nodup ∧ p ∉ l <;> simp [H]
```

#### history_fresh

Only the new level is installed this round. Faulty reports may vary by receiver. A good port and its local self-copy report the sender’s actual previous entry.

[Lean source](../DistributedAlgorithms/ByzantineTree.lean#L143)

```lean
/-- An admissible new entry is installed from its identified port. -/
theorem history_fresh {n : Nat} {V : Type} (e : Execution n V)
    (t : Nat) (q p : Fin n) (l : List (Fin n))
    (len : l.length = t) (nd : l.Nodup) (fresh : p ∉ l) :
    history e (t+1) q (l ++ [p]) =
      if e.good p then history e t p l
      else (normalizeSlot (e.faultyWire t q p l)).getD e.fallback := by
  by_cases self : p = q
  · subst q
    simp [history, len, List.nodup_append, nd, honestWire_lookup, fresh, normalizeSlot]
  · simp [history, len, List.nodup_append, nd, self, honestWire_lookup, fresh, normalizeSlot]
```

#### eligible_honest_majority

A distinct-name path of depth d has n−d eligible children. At a nonleaf d≤f, so n>3f gives n−d>2f, of whom at most f are faulty.

[Lean source](../DistributedAlgorithms/ByzantineTree.lean#L33)

```lean
theorem eligible_honest_majority {n f : Nat} (path : List (Fin n))
    (good : Fin n → Bool) (nd : path.Nodup) (depth : path.length ≤ f)
    (size : 3*f<n) (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f) :
    (eligible path).length < 2*((eligible path).filter good).length := by
  have le := eligible_size path nd
  have count := partition (eligible path) good
  have sub : ((eligible path).filter fun p => !(good p)) ⊆
      (List.finRange n).filter (fun p => !(good p)) := by
    intro a m
    exact List.mem_filter.mpr ⟨List.mem_finRange a,(List.mem_filter.mp m).2⟩
  have unique : ((eligible path).filter fun p => !(good p)).Nodup := ((List.nodup_finRange n).filter _).filter _
  have bound := unique.length_le_of_subset sub
  omega
```

#### resolve

Leaves keep their raw values. Internal nodes count one vote per eligible child identity and choose a strict majority when it exists, or the default otherwise.

[Lean source](../DistributedAlgorithms/ByzantineTree.lean#L172)

```lean
/-- Resolve bottom up for the given remaining height; zero leaves raw data. -/
def resolve {n : Nat} {V : Type} [DecidableEq V]
    (raw : List (Fin n) → V) (fallback : V) : Nat → List (Fin n) → V
  | 0, path => raw path
  | h+1, path => vote path (fun p => resolve raw fallback h (path ++ [p])) fallback
```

#### honest_last

Induct on remaining height. A path ending with an honest sender has the same raw value at honest observers, and resolving its subtree preserves that value.

[Lean source](../DistributedAlgorithms/ByzantineAgreement.lean#L59)

```lean
/-- At the deadline, an honest last sender's reported value survives resolution. -/
theorem honest_last (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (h : Nat) (stem : List (Fin n)) (p q : Fin n)
    (nd : stem.Nodup) (fresh : p ∉ stem) (good : e.good p=true)
    (level : (stem++[p]).length + h = f+1) :
    resolve (history e (f+1) q) e.fallback h (stem++[p]) = history e stem.length p stem := by
  induction h generalizing stem p q with
  | zero =>
    simp only [resolve]
    rw [history_stable e (stem++[p]) q (stem.length+1) (f+1) (by simp) (by simp at level; omega)]
    exact honest_raw e _ _ _ _ rfl nd fresh good
  | succ h ih =>
    let l := stem++[p]
    have simple : l.Nodup := extend_nd nd fresh
    have depth : l.length ≤ f := by dsimp [l]; omega
    apply vote_honest e l _ _ simple depth size budget
    intro u mem yes
    have absent : u ∉ l := by simpa [eligible] using mem
    have next : (l++[u]).length + h = f+1 := by simpa [l,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using level
    rw [ih l u q simple absent yes next]
    simpa [l] using honest_raw e stem.length u p stem rfl nd fresh good
```

#### Covered

The current node is marked or every eligible child is covered; leaves must be marked.

[Lean source](../DistributedAlgorithms/ByzantineCover.lean#L4)

```lean
/-- A mark at the root or a cover in every eligible child. -/
def Covered (mark : List (Fin n) → Prop) : Nat → List (Fin n) → Prop
  | 0, l => mark l
  | h+1, l => mark l ∨ ∀ p ∈ eligible l, Covered mark h (l++[p])
```

#### vote_congr

Equal values at every eligible child produce equal votes.

[Lean source](../DistributedAlgorithms/ByzantineAgreement.lean#L89)

```lean
theorem vote_congr (l : List (Fin n)) (x y : Fin n → V) (d : V)
    (eq : ∀ p ∈ eligible l, x p=y p) : vote l x d = vote l y d := by
  let xs := eligible l
  let wins := fun (v : Fin n → V) p => decide (xs.length < 2* xs.countP (fun a => decide (v a=v p)))
  have same : xs.find? (wins x) = xs.find? (wins y) := by
    apply find_congr
    intro p m
    have counts : xs.countP (fun a => decide (x a=x p)) = xs.countP (fun a => decide (y a=y p)) :=
      List.countP_congr (fun a ha => by rw [eq a ha,eq p m])
    simp only [wins,counts]
  unfold vote
  change (match xs.find? (wins x) with | some p => x p | none => d) =
      (match xs.find? (wins y) with | some p => y p | none => d)
  rw [same]
  cases h : xs.find? (wins y) with
  | none => rfl
  | some p => exact eq p (List.mem_of_find?_eq_some h)
```

#### covered_iff_paths

Recursive cover is equivalent to a marked position on every admissible full extension, including the current node and leaves.

[Lean source](../DistributedAlgorithms/ByzantineCover.lean#L32)

```lean
theorem covered_iff_paths (mark : List (Fin n) → Prop) (h : Nat) (l : List (Fin n)) :
    Covered mark h l ↔ ∀ tail, tail.length=h → admissible l tail →
      ∃ u ∈ positions l tail, mark u := by
  induction h generalizing l with
  | zero => simp [Covered,positions,admissible]
  | succ h ih =>
    constructor
    · intro cover tail len valid
      cases tail with
      | nil => simp at len
      | cons p ps =>
        obtain ⟨eligibleP,rest⟩ := valid
        rcases cover with hit | below
        · exact ⟨l,by simp [positions],hit⟩
        · obtain ⟨u,m,hit⟩ := (ih _).mp (below _ eligibleP) ps (by simpa using len) rest
          exact ⟨u,List.mem_cons_of_mem _ m,hit⟩
    · intro all
      by_cases hit : mark l
      · exact Or.inl hit
      · apply Or.inr
        intro p m
        apply (ih _).mpr
        intro tail len adm
        obtain ⟨u,member,yes⟩ := all (p::tail) (by simp [len]) ⟨m,adm⟩
        rcases List.mem_cons.mp member with rfl | below
        · contradiction
        · exact ⟨u,below,yes⟩
```

#### subtree_cover_common

Compare the resolved values at each marked position at the correct remaining height; eligible-child congruence propagates equality to the root.

[Lean source](../DistributedAlgorithms/ByzantineCover.lean#L8)

```lean
theorem subtree_cover_common (x y : List (Fin n) → V) (d : V)
    (mark : List (Fin n) → Prop) (h : Nat) (l : List (Fin n))
    (cover : Covered mark h l)
    (common : ∀ k u, l.IsPrefix u → u.length+k=l.length+h → mark u → resolve x d k u = resolve y d k u) :
    resolve x d h l = resolve y d h l := by
  induction h generalizing l with
  | zero => exact common 0 l (List.prefix_refl _) rfl cover
  | succ h ih =>
    rcases cover with hit | below
    · exact common _ _ (List.prefix_refl _) rfl hit
    · apply vote_congr
      intro p mem
      apply ih (l++[p]) (below p mem)
      intro k u descendant level marked
      apply common k u ((List.prefix_append l [p]).trans descendant) _ marked
      simp [List.length_append] at level
      omega
```

#### honest_prefix_cover

A complete path has f+1 distinct senders. At least one is honest. The prefix ending there has a common resolved value.

[Lean source](../DistributedAlgorithms/ByzantineAgreement.lean#L107)

```lean
/-- Each full branch has a prefix whose final reporter is honest. -/
theorem honest_prefix_cover {f : Nat} (good : Fin n → Bool) (l : List (Fin n))
    (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (nd : l.Nodup) (len : l.length=f+1) :
    ∃ stem p tail, l=stem++p::tail ∧ good p=true := by
  by_cases has : ∃ p ∈ l, good p=true
  · obtain ⟨p,m,h⟩ := has
    obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp m
    exact ⟨u,p,v,eq,h⟩
  · have sub : l ⊆ (List.finRange n).filter (fun p => !(good p)) := by
      intro p m
      have bad : good p=false := by cases e : good p <;> simp_all
      simp [bad]
    have bound := nd.length_le_of_subset sub
    omega
```

#### honest_ended_cover

The fault budget gives every full admissible extension a nonempty honest-ended prefix.

[Lean source](../DistributedAlgorithms/ByzantineCover.lean#L85)

```lean
/-- The honest-ended positions cover the full tree by the fault budget. -/
theorem honest_ended_cover (good : Fin n → Bool) (f : Nat)
    (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f) :
    Covered (fun l => l.Nodup ∧ ∃ stem p, l = stem ++ [p] ∧ good p = true) (f+1) [] := by
  apply (covered_iff_paths _ _ _).mpr
  intro tail len adm
  have nd : tail.Nodup := by simpa using admissible_nodup [] tail (by simp) adm
  obtain ⟨stem,p,post,eq,hp⟩ := honest_prefix_cover good tail budget nd len
  have prefixNd : (stem ++ [p]).Nodup := by
    rw [eq] at nd
    exact (List.nodup_append.mp (by simpa [List.append_assoc] using nd)).1
  refine ⟨stem ++ [p], ?_, prefixNd, stem, p, rfl, hp⟩
  rw [eq]
  simpa [List.append_assoc] using position_append ([] : List (Fin n)) (stem ++ [p]) post
```

#### agreement_via_honest_cover

Specializing the general cover theorem to honest-ended positions yields common roots.

[Lean source](../DistributedAlgorithms/ByzantineCover.lean#L100)

```lean
/-- The earlier honest-ended argument is a specialization of arbitrary cover. -/
theorem agreement_via_honest_cover (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (q r : Fin n) : decision e f q = decision e f r := by
  unfold decision
  apply subtree_cover_common _ _ _ _ _ _ (honest_ended_cover e.good f budget)
  intro k u _ level marked
  obtain ⟨nd, stem, p, rfl, hp⟩ := marked
  have parts := List.nodup_append.mp nd
  have fresh : p ∉ stem := fun m => parts.2.2 p m p (by simp) rfl
  have lev : (stem ++ [p]).length + k = f+1 := by simpa using level
  rw [honest_last e f size budget k stem p q parts.1 fresh hp lev,
      honest_last e f size budget k stem p r parts.1 fresh hp lev]
```

#### agreement

At an all-faulty prefix, each child either ends in an honest sender or leaves a shorter distance to the leaves. Working back up gives equal root decisions at honest receivers.

[Lean source](../DistributedAlgorithms/ByzantineAgreement.lean#L155)

```lean
/-- Agreement of the computed root at honest observers. -/
theorem agreement (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (q r : Fin n) (_hq : e.good q=true) (_hr : e.good r=true) :
    decision e f q = decision e f r :=
  common e f size budget q r (f+1) [] (by simp) (by simp) (by simp)
```

#### honest_unanimity

If every honest input is v, the first-level branch for each honest sender resolves to v. These branches form a strict majority at the root.

[Lean source](../DistributedAlgorithms/ByzantineAgreement.lean#L162)

```lean
theorem honest_unanimity (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (v : V) (inputs : ∀ p, e.good p=true → e.input p=v) (q : Fin n) (_hq : e.good q=true) :
    decision e f q = v := by
  apply vote_honest e [] _ v (by simp) (by simp) size budget
  intro p _ hp
  have same := honest_last e f size budget f [] p q (by simp) (by simp) hp (by simp [Nat.add_comm])
  simpa [history,inputs p hp] using same
```

<a id="whole-bundle-eig"></a>

## §6.3.2 · What happens to a valid entry in a malformed bundle?

Check the entire level’s key list before installing any entry. Trace a missing decoration through an honest relay, then replace nulls by the default at the decision boundary.

#### parsePacket

A permutation of the complete key list is accepted; rejection differs from an accepted null before installation. The canonical representation contains exactly one key for each distinct-name path at that depth excluding the sender, in any order; payloads may be null. Omission, missing, extra, duplicate, or wrong-depth keys reject the whole packet. No other encoding is claimed.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L39)

```lean
/-- Canonical wire grammar: one entry for each distinct-name path of length `h`
    excluding `sender`, in any order; each payload may be null. Omission,
    duplicate, extra, missing, and wrong-depth keys reject the entire packet.
    Rejection remains distinct from a valid packet containing a null slot.
    Other wire encodings are not specified. -/
def parsePacket {n : Nat} {V : Type} (h : Nat) (sender : Fin n)
    (msg : Option (List (List (Fin n) × Option V))) : Option (List (List (Fin n) × Option V)) :=
  let expected := (StoppingTree.paths n h).filter (fun u => sender ∉ u)
  match msg with
  | none => none
  | some entries => if (entries.map Prod.fst).isPerm expected then some entries else none
```

#### whole_honest

An honest sender’s complete key list passes parsing and yields its local payload at each eligible position.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L62)

```lean
theorem whole_honest {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → Option V) (l : List (Fin n)) (ok : l.length=h ∧ l.Nodup ∧ p∉l) :
    wholeLookup h p (some (honestBundle h p tree)) l = tree l := by
  have keys : (honestBundle h p tree).map Prod.fst = (StoppingTree.paths n h).filter (fun u => p ∉ u) := by
    unfold honestBundle
    rw [List.map_map]
    exact List.map_id _
  have same (xs : List (List (Fin n))) : xs.isPerm xs = true := List.isPerm_iff.mpr (List.Perm.refl _)
  simp [wholeLookup,parsePacket,keys,same,honestBundle_lookup,ok]
```

#### wholeHistory

Self is a local copy; every remote packet is validated in full and may contain null payloads.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L72)

```lean
/-- Self is a local copy. Every remote transmission passes through whole-packet
    validation, including honest bundles. -/
def wholeHistory {n : Nat} {V : Type} (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) :
    Nat → Fin n → List (Fin n) → Option V
  | 0,q,l => if l=[] then some (x q) else none
  | h+1,q,l =>
    if l.length=h+1 ∧ l.Nodup then
      match l.getLast? with
      | none => none
      | some p =>
        if good p && p == q then wholeHistory x good wire h q l.dropLast
        else
          let msg := if good p then some (honestBundle h p (wholeHistory x good wire h p)) else wire h q p
          wholeLookup h p msg l.dropLast
    else wholeHistory x good wire h q l
```

#### whole_history_eq

Every real send passes through whole-packet parsing; induction matches the per-slot raw execution.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L89)

```lean
theorem whole_history_eq {n : Nat} {V : Type} (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V)))
    (t : Nat) (q : Fin n) (l : List (Fin n)) :
    wholeHistory x good wire t q l = history (rawExecution x good wire) t q l := by
  induction t generalizing q l with
  | zero => rfl
  | succ h ih =>
    by_cases active : l.length=h+1 ∧ l.Nodup
    · obtain ⟨len,nd⟩ := active
      rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
      · simp at len
      · simp only [List.concat_eq_append,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at *
        have a := List.nodup_append.mp nd
        have fresh : p∉u := fun m => a.2.2 p m p (by simp) rfl
        rw [history_fresh _ _ _ _ _ len a.1 fresh]
        cases gp : good p
        · simp [wholeHistory,nd,len,gp,rawExecution,normalizeSlot]
        · by_cases same : p = q
          · subst q
            simpa [wholeHistory,nd,len,gp,rawExecution] using ih p u
          · simpa [wholeHistory,nd,len,gp,same,rawExecution,whole_honest _ _ _ u ⟨len,a.1,fresh⟩] using ih p u
    · simpa only [wholeHistory,history,active,↓reduceIte] using ih q l
```

#### history_map

A possibly noninjective value map commutes with raw history, without asserting that it commutes with voting.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L17)

```lean
theorem history_map {n : Nat} {A B : Type} (g : A → B) (e : Execution n A)
    (t : Nat) (q : Fin n) (l : List (Fin n)) :
    history (mapExecution g e) t q l = g (history e t q l) := by
  induction t generalizing q l with
  | zero =>
    by_cases empty : l=[]
    · simp [empty,history,mapExecution]
    · simp [empty,history,mapExecution]
  | succ t ih =>
    by_cases active : l.length=t+1 ∧ l.Nodup
    · obtain ⟨len,nd⟩ := active
      rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
      · simp at len
      · simp only [List.concat_eq_append,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at *
        have parts := List.nodup_append.mp nd
        have fresh : p ∉ u := fun m => parts.2.2 p m p (by simp) rfl
        rw [history_fresh _ _ _ _ _ len parts.1 fresh,history_fresh _ _ _ _ _ len parts.1 fresh]
        cases hg : e.good p
        · simpa only [mapExecution,hg,Bool.false_eq_true,↓reduceIte] using slot_map g e.fallback (e.faultyWire t q p u)
        · simpa only [mapExecution,hg,↓reduceIte] using ih p u
    · simpa only [history,active,↓reduceIte] using ih q l
```

#### wholeDecision

Fill defaults in the actual whole-packet history, then resolve from leaves to root.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L112)

```lean
def wholeDecision {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) (q : Fin n) : V :=
  resolve (fun l => (wholeHistory x good wire (f+1) q l).getD d) d (f+1) []
```

#### whole_decision_alignment

Whole-history simulation and default mapping connect the actual decision to the existing one.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L116)

```lean
theorem whole_decision_alignment {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) (q : Fin n) :
    wholeDecision d f x good wire q = decision (mapExecution (fun a => a.getD d) (rawExecution x good wire)) f q := by
  unfold wholeDecision decision
  have eq := funext (history_map (fun a => a.getD d) (rawExecution x good wire) (f+1) q)
  simp only [whole_history_eq]
  rw [eq]
  rfl
```

#### whole_agreement

History simulation and default alignment reduce the claim to the existing agreement theorem.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L126)

```lean
theorem whole_agreement {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V)))
    (size : 3*f<n) (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (q r : Fin n) (_hq : good q=true) (_hr : good r=true) :
    wholeDecision d f x good wire q = wholeDecision d f x good wire r := by
  rw [whole_decision_alignment,whole_decision_alignment]
  exact agreement_via_honest_cover _ f size budget q r
```

#### whole_unanimity

The whole-packet decision preserves a unanimous honest input.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L135)

```lean
theorem whole_unanimity {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V)))
    (size : 3*f<n) (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (v : V) (inputs : ∀ p, good p=true → x p=v) (q : Fin n) (hq : good q=true) :
    wholeDecision d f x good wire q = v := by
  rw [whole_decision_alignment]
  exact honest_unanimity _ f size budget v inputs q hq
```

#### whole_termination

The decision is observable at f+1 and not earlier.

[Lean source](../DistributedAlgorithms/ByzantineWhole.lean#L149)

```lean
theorem whole_termination {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) (q : Fin n) :
    (∀ t < f+1, wholeObserve d f t x good wire q = none) ∧
    (∀ t ≥ f+1, wholeObserve d f t x good wire q = some (wholeDecision d f x good wire q)) := by
  exact ⟨fun _ h => by simp [wholeObserve,Nat.not_le_of_gt h], fun _ h => by simp [wholeObserve,h]⟩
```

<a id="turpin-coan"></a>

## §6.3.3 · Paper companion · How does binary agreement handle general values?

Follow the two exchanges in the 1984 paper. When honest alerts differ, trace each possible common bit to the resulting multivalued decision.

#### valueRow

For each identified port, an honest sender gives its own input. A faulty sender may omit or vary its report by receiver; the local slot always copies the local input.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L20)

```lean
def valueRow (e : Execution n V) (q p : Fin n) : V :=
  if p = q ∨ e.good p then e.input p else (e.valueWire q p).getD e.absent
```

#### perplexed

Compare twice the number of different first-round values with n−f, including the exact boundary.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L26)

```lean
def perplexed (e : Execution n V) (f : Nat) (q : Fin n) : Bool :=
  decide (2 * differences e q ≥ n - f)
```

#### flagRow

An honest sender’s flag is computed from its own row. A faulty flag may differ for every receiver; silence is false.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L29)

```lean
def flagRow (e : Execution n V) (f : Nat) (q p : Fin n) : Bool :=
  if p = q ∨ e.good p then perplexed e f p else e.flagWire q p
```

#### alert

A receiver raises its alert after seeing at least n−2f true flags.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L32)

```lean
def alert (e : Execution n V) (f : Nat) (q : Fin n) : Bool :=
  decide ((List.finRange n).countP (flagRow e f q) ≥ n - 2*f)
```

#### recovery

Filter the receiver’s own flag row by sender identity, then choose a strict majority of its retained values or the fallback.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L35)

```lean
/-- The ballot retains positions, so repeated values still count separately. -/
def recovery (e : Execution n V) (f : Nat) (q : Fin n) : V :=
  let voters := (List.finRange n).filter (fun p => !(flagRow e f q p))
  let count := fun v => voters.countP (fun p => decide (valueRow e q p = v))
  match voters.find? (fun p => decide (voters.length < 2 * count (valueRow e q p))) with
  | some p => valueRow e q p
  | none => e.fallback
```

#### local_content_support

Removing at most f faulty matches still leaves each content input with strict majority among actual honest inputs.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L121)

```lean
/-- The supplied support bound applies directly to a content local row. -/
theorem local_content_support (e : Execution n V) (f : Nat) (q : Fin n)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (content : perplexed e f q = false) :
    (List.finRange n).countP e.good <
      2 * (List.finRange n).countP (fun p => e.good p && decide (e.input p = e.input q)) := by
  have faithful : ∀ p, e.good p = true → valueRow e q p = e.input p := by
    intro p hp
    simp [valueRow, hp]
  apply content_support e.good e.input (valueRow e q) (e.input q) faithful budget
  exact Nat.not_le.mp (of_decide_eq_false content)
```

#### local_enough_content

A nonalert observer sees every honest perplexed flag; the count forces more than f honest content senders.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L133)

```lean
/-- A nonalert observer counts all honest senders' actual flags. -/
theorem local_enough_content (e : Execution n V) (f : Nat) (q : Fin n)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (nonalert : alert e f q = false) :
    f < (List.finRange n).countP (fun p => e.good p && !(perplexed e f p)) := by
  have faithful : ∀ p, e.good p = true → flagRow e f q p = perplexed e f p := by
    intro p hp
    simp [flagRow, hp]
  apply enough_content e.good (perplexed e f) (flagRow e f q) faithful budget
  exact Nat.not_le.mp (of_decide_eq_false nonalert)
```

#### content_inputs_equal

Two distinct values cannot both have strict majority among the same honest inputs.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L179)

```lean
/-- Two content observers cannot have different inputs: each has strict
support among the same actual honest inputs. -/
theorem content_inputs_equal (e : Execution n V) (f : Nat) (q r : Fin n)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (hq : perplexed e f q = false) (hr : perplexed e f r = false) :
    e.input q = e.input r := by
  apply Classical.byContradiction
  intro ne
  have sq := local_content_support e f q budget hq
  have sr := local_content_support e f r budget hr
  have disjoint := mono (List.finRange n)
    (fun p => e.good p && decide (e.input p = e.input r))
    (fun p => e.good p && !(decide (e.input p = e.input q))) (by
      intro p _ h
      simp at h ⊢
      exact ⟨h.1, by intro eq; apply ne; exact eq.symm.trans h.2⟩)
  have split := splitCount (List.finRange n) e.good (fun p => decide (e.input p = e.input q))
  omega
```

#### recovery_of_content

More than f honest content senders outvote at most f faulty senders in every receiver’s retained row.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L198)

```lean
/-- A common honest content value wins every observer's actual retained ballot. -/
theorem recovery_of_content (e : Execution n V) (f : Nat) (q : Fin n) (v : V)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (many : f < (List.finRange n).countP (fun p => e.good p && !(perplexed e f p)))
    (same : ∀ p, e.good p = true → perplexed e f p = false → e.input p = v) :
    recovery e f q = v := by
  let ids := List.finRange n
  let voters := ids.filter (fun p => !(flagRow e f q p))
  let votes := fun a => voters.countP (fun p => decide (valueRow e q p = a))
  have goodcount : voters.countP e.good = ids.countP (fun p => e.good p && !(perplexed e f p)) := by
    rw [List.countP_filter]
    apply List.countP_congr
    intro p _
    cases hp : e.good p <;> simp [flagRow, hp]
  have badcount : voters.countP (fun p => !(e.good p)) ≤ f := by
    rw [List.countP_filter]
    have h := mono ids (fun p => !(e.good p) && !(flagRow e f q p))
      (fun p => !(e.good p)) (by intro p _ hp; simp at hp ⊢; exact hp.1)
    exact Nat.le_trans h budget
  have goodvotes : voters.countP e.good ≤ votes v := by
    apply mono voters e.good (fun p => decide (valueRow e q p = v))
    intro p mem hp
    have flag : flagRow e f q p = false := by
      have := (List.mem_filter.mp mem).2
      simpa using this
    have content : perplexed e f p = false := by simpa [flagRow, hp] using flag
    simp [valueRow, hp, same p hp content]
  have partition := splitCount voters (fun _ => true) e.good
  simp only [Bool.true_and, List.countP_true] at partition
  change voters.countP e.good + voters.countP (fun p => !(e.good p)) = voters.length at partition
  change f < ids.countP (fun p => e.good p && !(perplexed e f p)) at many
  have majority : voters.length < 2 * votes v := by omega
  have occurs : ∃ p ∈ voters, valueRow e q p = v := by
    have pos : 0 < votes v := by omega
    simpa [votes, List.countP_pos_iff] using pos
  obtain ⟨p, mem, eq⟩ := occurs
  let wins := fun p => decide (voters.length < 2 * votes (valueRow e q p))
  have found : (voters.find? wins).isSome := List.find?_isSome.mpr ⟨p, mem, by simp [wins, eq, majority]⟩
  change (match voters.find? wins with | some p => valueRow e q p | none => e.fallback) = v
  cases h : voters.find? wins with
  | none => simp [h] at found
  | some p =>
    have win : voters.length < 2 * votes (valueRow e q p) := by simpa [wins] using List.find?_some h
    apply Classical.byContradiction
    intro ne
    have disjoint := mono voters (fun a => decide (valueRow e q a = valueRow e q p))
      (fun a => !(decide (valueRow e q a = v))) (by intro a _ yes; simp_all)
    have split := splitCount voters (fun _ => true) (fun a => decide (valueRow e q a = v))
    simp only [Bool.true_and, List.countP_true] at split
    dsimp [votes] at win majority
    omega
```

#### BinaryContract

The contract assumes only agreement and unanimous-honest bit validity for the output. The separate observation supplies a termination deadline.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L250)

```lean
/-- The binary contract says nothing about the multivalued recovery ballot. -/
structure BinaryContract (e : Execution n V) (f : Nat) (out : Fin n → Bool) : Prop where
  agreement : ∀ q r, e.good q = true → e.good r = true → out q = out r
  unanimous : ∀ b, (∀ q, e.good q = true → alert e f q = b) →
    ∀ q, e.good q = true → out q = b
```

#### agreement

If the common binary result is true everyone uses the fallback. If false, unanimous bit validity supplies a nonalert witness and local recovery selects the common content value.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L283)

```lean
/-- Agreement follows from the binary bit and each observer's own recovery row. -/
theorem agreement (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (q r : Fin n) (hq : e.good q = true) (hr : e.good r = true) :
    decision e f out q = decision e f out r := by
  have bits := contract.agreement q r hq hr
  cases bq : out q with
  | true => simp [decision, bq, ← bits]
  | false =>
    obtain ⟨w, _, hw⟩ := false_has_nonalert e f out contract q hq bq
    have many := local_enough_content e f w budget hw
    have pos : 0 < (List.finRange n).countP (fun p => e.good p && !(perplexed e f p)) := by omega
    obtain ⟨p, _, hp⟩ := List.countP_pos_iff.mp pos
    simp only [Bool.and_eq_true] at hp
    have cp : perplexed e f p = false := by simpa using hp.2
    have same : ∀ a, e.good a = true → perplexed e f a = false → e.input a = e.input p := by
      intro a _ ca
      exact content_inputs_equal e f a p budget ca cp
    have each : ∀ a, e.good a = true → out a = false → decision e f out a = e.input p := by
      intro a ha ba
      cases ca : perplexed e f a with
      | false => simp [decision, ba, ca, same a ha ca]
      | true => simp [decision, ba, ca, recovery_of_content e f a (e.input p) budget many same]
    exact (each q hq bq).trans (each r hr (by rw [← bits]; exact bq)).symm
```

#### honest_unanimity

Unanimous honest inputs imply no honest perplexity and no honest alert; binary validity then preserves the input, even if it equals the fallback.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L256)

```lean
/-- Unanimous honest inputs are preserved, including when the input is the fallback. -/
theorem honest_unanimity (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out) (size : 3*f < n)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (v : V) (same : ∀ p, e.good p = true → e.input p = v)
    (q : Fin n) (hq : e.good q = true) : decision e f out q = v := by
  have alerts : ∀ p, e.good p = true → alert e f p = false :=
    fun p hp => unanimous_nonalert e f v size budget same p hp
  have bit := contract.unanimous false alerts q hq
  have content := unanimous_content e f v size budget same q hq
  simp [decision, bit, content, same q hq]
```

#### eig_contract

The EIG execution receives computed alerts as Bool inputs and uses the same good-process set.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L309)

```lean
/-- The actual unsigned Bool EIG has exactly the wrapper's inputs and fault set. -/
theorem eig_contract (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f < n)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f) :
    BinaryContract e f (ByzantineTree.decision (eigExecution e f wire) f) := by
  have bound : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f := by
    simpa [List.countP_eq_length_filter] using budget
  constructor
  · intro q r hq hr
    exact ByzantineTree.agreement (eigExecution e f wire) f size bound q r hq hr
  · intro b same q hq
    exact ByzantineTree.honest_unanimity (eigExecution e f wire) f size bound b same q hq
```

#### eig_agreement

The concrete unsigned Bool EIG contract discharges the generic wrapper agreement theorem.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L323)

```lean
theorem eig_agreement (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f < n) (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (q r : Fin n) (hq : e.good q = true) (hr : e.good r = true) :
    eig_decision e f wire q = eig_decision e f wire r :=
  agreement e f _ (eig_contract e f wire size budget) budget q r hq hr
```

#### eig_termination

The two exchanges precede f+1 EIG rounds. The wrapper observation becomes available at f+3.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L373)

```lean
/-- EIG consumes f+1 rounds following the two local exchanges. -/
theorem eig_termination (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool)) (q : Fin n) :
    ∃ v, (∀ t < f+3, observe e f (ByzantineTree.decision (eigExecution e f wire) f) t q = none) ∧
      (∀ t ≥ f+3, observe e f (ByzantineTree.decision (eigExecution e f wire) f) t q = some v) :=
  termination e f _ q
```

#### eig_honest_unanimity

The concrete EIG wrapper preserves any unanimous honest value.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L330)

```lean
theorem eig_honest_unanimity (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f < n) (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f)
    (v : V) (same : ∀ p, e.good p = true → e.input p = v)
    (q : Fin n) (hq : e.good q = true) : eig_decision e f wire q = v :=
  honest_unanimity e f _ (eig_contract e f wire size budget) size budget v same q hq
```

#### termination_from_binary

If the binary instance terminates at R, the wrapper terminates after the two exchanges at R+2.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L343)

```lean
theorem termination_from_binary (e : Execution n V) (f R : Nat)
    (binaryObserve : Nat → Fin n → Option Bool) (q : Fin n) (b : Bool)
    (early : ∀ t < R, binaryObserve t q = none)
    (done : ∀ t ≥ R, binaryObserve t q = some b) :
    (∀ t < R+2, observeBinary e f binaryObserve t q = none) ∧
    (∀ t ≥ R+2, observeBinary e f binaryObserve t q = some (decision e f (fun _ => b) q)) := by
  constructor
  · intro t ht
    by_cases h : 2 ≤ t
    · have he : t-2 < R := by omega
      simp [observeBinary, h, early _ he]
    · simp [observeBinary, h]
  · intro t ht
    have h : 2 ≤ t := by omega
    have hd : R ≤ t-2 := by omega
    simp [observeBinary, h, done _ hd]
```

#### eig_observe_alignment

After the first two rounds, wrapper observations agree with the actual EIG observation.

[Lean source](../DistributedAlgorithms/TurpinCoan.lean#L360)

```lean
/-- Observing the wrapper two rounds later matches the actual EIG observation. -/
theorem eig_observe_alignment (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (t : Nat) (q : Fin n) :
    observe e f (ByzantineTree.decision (eigExecution e f wire) f) (t+2) q =
      (ByzantineTree.observe (eigExecution e f wire) f t q).map
        (fun b => decision e f (fun _ => b) q) := by
  have timing : (f+3 ≤ t+2) ↔ (f+1 ≤ t) := by omega
  by_cases h : f+1 ≤ t
  · simp [observe, ByzantineTree.observe, h, timing.mpr h, decision]
  · have h' : ¬ f+3 ≤ t+2 := fun ht => h (timing.mp ht)
    simp [observe, ByzantineTree.observe, h, h']
```

#### timed_composition

If this observer has no binary result before R and a stable result from R onward, its composed result becomes available at global boundary R+2.

[Lean source](../DistributedAlgorithms/TurpinCoanTiming.lean#L17)

```lean
theorem timed_composition (e : Execution n V) (f R : Nat)
    (obs : Nat → Fin n → Option Bool) (out : Fin n → Bool)
    (q : Fin n) (early : ∀ t < R, obs t q = none)
    (stable : ∀ t ≥ R, obs t q = some (out q)) :
    (∀ t < R + 2, timed_decision e f obs t q = none) ∧
    (∀ t ≥ R + 2, timed_decision e f obs t q = some (decision e f out q)) := by
  constructor
  · intro t ht
    by_cases h : t < 2
    · exact timed_before e f obs t q h
    · have h' : t - 2 < R := by omega
      simp [timed_decision, h, early _ h']
  · intro t ht
    have h : ¬ t < 2 := by omega
    have h' : R ≤ t - 2 := by omega
    simp [timed_decision, h, stable _ h', decision]
```

#### timed_eig

Read the actual binary EIG observation at local time t−2. After two preliminary exchanges and f+1 EIG rounds the result becomes available at f+3.

[Lean source](../DistributedAlgorithms/TurpinCoanTiming.lean#L34)

```lean
theorem timed_eig (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (q : Fin n) :
    (∀ t < f + 3, timed_decision e f (ByzantineTree.observe (eigExecution e f wire) f) t q = none) ∧
    (∀ t ≥ f + 3, timed_decision e f (ByzantineTree.observe (eigExecution e f wire) f) t q = some (eig_decision e f wire q)) := by
  have h := timed_composition e f (f+1) (ByzantineTree.observe (eigExecution e f wire) f)
    (ByzantineTree.decision (eigExecution e f wire) f) q
    (by intro t ht; simp [ByzantineTree.observe, Nat.not_le_of_gt ht])
    (by intro t ht; simp [ByzantineTree.observe, ht])
  simpa [eig_decision, Nat.add_assoc] using h
```

#### valueTraffic_exact

Count the occupied honest ports: each honest process sends its value to n−1 peers. Its own copy stays local.

[Lean source](../DistributedAlgorithms/TurpinCoanTiming.lean#L126)

```lean
theorem valueTraffic_exact (e : Execution n V) :
    valueTraffic e = (List.finRange n).countP e.good * (n - 1) := by
  apply sum_counts _ e.good (fun p q => (valuePacket e p q).isSome)
  intro p q
  by_cases h : p = q <;> cases hp : e.good p <;> simp [valuePacket, h, hp]
```

#### flagTraffic_exact

Only perplexed honest senders issue a notification to each of their n−1 peers. Silence contributes zero transmissions.

[Lean source](../DistributedAlgorithms/TurpinCoanTiming.lean#L132)

```lean
theorem flagTraffic_exact (e : Execution n V) (f : Nat) :
    flagTraffic e f = (List.finRange n).countP (fun p => e.good p && perplexed e f p) * (n - 1) := by
  apply sum_counts _ (fun p => e.good p && perplexed e f p)
    (fun p q => (flagPacket e f p q).isSome)
  intro p q
  by_cases h : p = q <;> cases hp : e.good p <;> cases hf : perplexed e f p <;>
    simp [flagPacket, h, hp, hf]
```

<a id="quorum-reduction"></a>

## §6.3.3 · Textbook reduction · How do candidates and plurality yield agreement?

Follow two value-capable rounds through honest candidates, binary votes and local plurality.

#### firstRow

Reports retain sender positions and normalize missing transport and explicit null.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L114)

```lean
def firstRow (e : Execution n V) (q p : Fin n) : Option V :=
  if p = q ∨ e.good p then some (e.input p) else (e.firstWire q p).getD none
```

#### candidate

A candidate requires at least n−f reports.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L123)

```lean
def candidate (e : Execution n V) (f : Nat) (q : Fin n) : Option V :=
  (candidates (firstRow e q)).find? (fun v => decide (n-f ≤ count (firstRow e q) v))
```

#### secondRow

Honest senders transmit their exact optional candidate.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L126)

```lean
def secondRow (e : Execution n V) (f : Nat) (q p : Fin n) : Option V :=
  if p = q ∨ e.good p then candidate e f p else (e.secondWire q p).getD none
```

#### vote

A quorum of a non-null value gives true.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L129)

```lean
def vote (e : Execution n V) (f : Nat) (q : Fin n) : Bool :=
  ((candidates (secondRow e f q)).find? (fun v => decide (n-f ≤ count (secondRow e f q) v))).isSome
```

#### plurality

A deterministic maximum counts non-null reports, including ties and non-majority cases.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L132)

```lean
def plurality (e : Execution n V) (f : Nat) (q : Fin n) : Option V :=
  mostAux (count (secondRow e f q)) (candidates (secondRow e f q))
```

#### decision

A true binary result selects the plurality, with fallback when absent.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L135)

```lean
def decision (e : Execution n V) (f : Nat) (out : Fin n → Bool) (q : Fin n) : V :=
  if out q then (plurality e f q).getD e.fallback else e.fallback
```

#### honest_core

A threshold report contains at least n−f−m honest senders.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L16)

```lean
theorem honest_core {n f : Nat} {V : Type} [DecidableEq V] (good : Fin n → Bool)
    (sent row : Fin n → Option V) (v : V)
    (faithful : ∀ i, good i=true → row i=sent i)
    (threshold : n-f ≤ (List.finRange n).countP (fun i => decide (row i=some v))) :
    n-f ≤ (List.finRange n).countP (fun i => good i && decide (sent i=some v)) +
      (List.finRange n).countP (fun i => !(good i)) := by
  have count (xs : List (Fin n)) :
      xs.countP (fun i => decide (row i=some v)) ≤
      xs.countP (fun i => good i && decide (sent i=some v)) + xs.countP (fun i => !(good i)) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases hg : good a
      · by_cases val : row a=some v <;> simp [hg,val] <;> omega
      · by_cases val : sent a=some v <;> simp [hg,val,faithful a hg] <;> omega
  exact Nat.le_trans threshold (count _)
```

#### most_spec

The selected value attains a maximum among the listed candidates.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L61)

```lean
theorem most_spec {V : Type} (score : V → Nat) (xs : List V) :
    match mostAux score xs with
    | none => xs=[]
    | some w => w ∈ xs ∧ ∀ a ∈ xs, score a ≤ score w := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mostAux]
    cases h : mostAux score xs with
    | none =>
      rw [h] at ih
      subst xs
      simp
    | some b =>
      rw [h] at ih
      obtain ⟨mem,largest⟩ := ih
      by_cases ha : score b ≤ score a
      · simp only [ha,↓reduceIte,List.mem_cons_self,true_and]
        intro v m
        rcases List.mem_cons.mp m with rfl | old
        · exact Nat.le_refl _
        · exact Nat.le_trans (largest _ old) ha
      · simp only [ha,↓reduceIte]
        refine ⟨by simp [mem],?_⟩
        intro v m
        rcases List.mem_cons.mp m with rfl | old
        · omega
        · exact largest _ old
```

#### unique_candidate

Any two non-null candidates are equal under n>3f.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L143)

```lean
theorem unique_candidate (e : Execution n V) (f : Nat)
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (q r : Fin n) (v w : V) (hq : candidate e f q = some v)
    (hr : candidate e f r = some w) : v = w := by
  apply thresholds_unique e.good (fun p => some (e.input p)) (firstRow e q) (firstRow e r) v w size budget
  · intro p hp; simp [firstRow, hp]
  · intro p hp; simp [firstRow, hp]
  · exact candidate_threshold e f q v hq
  · exact candidate_threshold e f r w hr
```

#### BinaryContract

Only binary agreement and honest unanimity on computed votes are assumed.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L153)

```lean
/-- The only assumptions on the binary run are agreement and honest unanimity
on the votes computed by this execution. -/
structure BinaryContract (e : Execution n V) (f : Nat) (out : Fin n → Bool) : Prop where
  agreement : ∀ q r, e.good q = true → e.good r = true → out q = out r
  unanimous : ∀ b, (∀ q, e.good q = true → vote e f q = b) →
    ∀ q, e.good q = true → out q = b
```

#### positive_has_voter

A positive result implies an honest positive voter.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L160)

```lean
theorem positive_has_voter (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out) (q : Fin n) (hq : e.good q = true)
    (positive : out q = true) : ∃ p, e.good p = true ∧ vote e f p = true := by
  apply Classical.byContradiction
  intro no
  have all : ∀ p, e.good p = true → vote e f p = false := by
    intro p hp
    cases hv : vote e f p with
    | false => rfl
    | true => exact False.elim (no ⟨p, hp, hv⟩)
  have h := contract.unanimous false all q hq
  simp [positive] at h
```

#### plurality_of_true_voter

A positive voter supplies a strictly winning value at every observer.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L182)

```lean
theorem plurality_of_true_voter (e : Execution n V) (f : Nat)
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (p q : Fin n) (_hp : e.good p = true) (hv : vote e f p = true) :
    ∃ v, plurality e f q = some v ∧ ∀ r, plurality e f r = some v := by
  obtain ⟨v, threshold⟩ := vote_threshold e f p hv
  let ids := List.finRange n
  have faithful : ∀ i, e.good i = true → secondRow e f p i = candidate e f i := by
    intro i hi; simp [secondRow, hi]
  have core := honest_core e.good (candidate e f) (secondRow e f p) v faithful threshold
  have lower : ∀ r, ids.countP (fun i => e.good i && decide (candidate e f i = some v)) ≤
      count (secondRow e f r) v := by
    intro r
    apply monotone
    intro i _ hi
    obtain ⟨hg, hc⟩ : e.good i = true ∧ candidate e f i = some v := by simpa using hi
    simp [secondRow, hg, hc]
  have others : ∀ r w, w ≠ v → count (secondRow e f r) w ≤ f := by
    intro r w ne
    apply Nat.le_trans _ budget
    apply monotone
    intro i _ hi
    cases hg : e.good i with
    | false => simp
    | true =>
      have hc : candidate e f i = some w := by simpa [secondRow, hg, count] using hi
      have pos : 0 < ids.countP (fun i => e.good i && decide (candidate e f i = some v)) := by
        change n-f ≤ ids.countP _ + ids.countP _ at core
        change ids.countP _ ≤ f at budget
        omega
      obtain ⟨j, _, hj⟩ := List.countP_pos_iff.mp pos
      obtain ⟨_, hjc⟩ : e.good j = true ∧ candidate e f j = some v := by simpa using hj
      have eq := unique_candidate e f size budget i j w v hc hjc
      exact False.elim (ne eq)
  have each : ∀ r, plurality e f r = some v := by
    intro r
    have lv := lower r
    have pos : 0 < count (secondRow e f r) v := by
      change n-f ≤ ids.countP _ + ids.countP _ at core
      change ids.countP _ ≤ f at budget
      omega
    have mem : v ∈ candidates (secondRow e f r) := by
      have ex := List.countP_pos_iff.mp pos
      obtain ⟨i, hi, he⟩ := ex
      have he' : secondRow e f r i = some v := by simpa using he
      simp only [candidates, List.mem_filterMap]
      exact ⟨i, hi, he'⟩
    apply most_unique
    · exact mem
    · intro w _ ne
      have ow := others r w ne
      change n-f ≤ ids.countP _ + ids.countP _ at core
      change ids.countP _ ≤ f at budget
      omega
  exact ⟨v, each q, each⟩
```

#### agreement

Both binary outcomes give equal honest decisions.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L237)

```lean
theorem agreement (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out) (size : 3*f<n)
    (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (q r : Fin n) (hq : e.good q = true) (hr : e.good r = true) :
    decision e f out q = decision e f out r := by
  have bits := contract.agreement q r hq hr
  cases bq : out q with
  | false => simp [decision, bq, ← bits]
  | true =>
    obtain ⟨p, hp, hv⟩ := positive_has_voter e f out contract q hq bq
    obtain ⟨v, hqv, all⟩ := plurality_of_true_voter e f size budget p q hp hv
    simp [decision, bq, ← bits, hqv, all r]
```

#### honest_unanimity

A unanimous honest input is preserved.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L346)

```lean
theorem honest_unanimity (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out) (size : 3*f<n)
    (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (v : V) (same : ∀ i, e.good i = true → e.input i = v)
    (q : Fin n) (hq : e.good q = true) : decision e f out q = v := by
  have both := unanimous_vote_plurality e f size budget v same
  have bit := contract.unanimous true (fun i hi => (both i hi).1) q hq
  simp [decision, bit, (both q hq).2]
```

#### eig_contract

Unsigned Bool EIG uses the same fault set and computed votes.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L363)

```lean
theorem eig_contract (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f < n)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f) :
    BinaryContract e f (ByzantineTree.decision (eigExecution e f wire) f) := by
  have bound : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f := by
    simpa [List.countP_eq_length_filter] using budget
  constructor
  · intro q r hq hr
    exact ByzantineTree.agreement (eigExecution e f wire) f size bound q r hq hr
  · intro b same q hq
    exact ByzantineTree.honest_unanimity (eigExecution e f wire) f size bound b same q hq
```

#### eig_agreement

The concrete EIG composition satisfies agreement.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L409)

```lean
theorem eig_agreement (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (q r : Fin n) (hq : e.good q = true) (hr : e.good r = true) :
    decision e f (ByzantineTree.decision (eigExecution e f wire) f) q =
      decision e f (ByzantineTree.decision (eigExecution e f wire) f) r :=
  agreement e f _ (eig_contract e f wire size budget) size budget q r hq hr
```

#### eig_honest_unanimity

The concrete EIG composition preserves unanimous inputs.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L417)

```lean
theorem eig_honest_unanimity (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (v : V) (same : ∀ i, e.good i = true → e.input i = v)
    (q : Fin n) (hq : e.good q = true) :
    decision e f (ByzantineTree.decision (eigExecution e f wire) f) q = v :=
  honest_unanimity e f _ (eig_contract e f wire size budget) size budget v same q hq
```

#### timed_composition

A binary observation after R rounds gives a decision after R+2.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L381)

```lean
theorem timed_composition (e : Execution n V) (f R : Nat)
    (obs : Nat → Fin n → Option Bool) (out : Fin n → Bool)
    (q : Fin n) (early : ∀ t < R, obs t q = none)
    (stable : ∀ t ≥ R, obs t q = some (out q)) :
    (∀ t < R + 2, timedDecision e f obs t q = none) ∧
    (∀ t ≥ R + 2, timedDecision e f obs t q = some (decision e f out q)) := by
  constructor
  · intro t ht
    by_cases h : t < 2
    · simp [timedDecision, h]
    · have h' : t - 2 < R := by omega
      simp [timedDecision, h, early _ h']
  · intro t ht
    have h : ¬ t < 2 := by omega
    have h' : R ≤ t - 2 := by omega
    simp [timedDecision, h, stable _ h', decision]
```

#### timed_eig

The actual EIG observation yields the exact f+3 deadline.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L398)

```lean
theorem timed_eig (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool)) (q : Fin n) :
    (∀ t < f + 3, timedDecision e f (ByzantineTree.observe (eigExecution e f wire) f) t q = none) ∧
    (∀ t ≥ f + 3, timedDecision e f (ByzantineTree.observe (eigExecution e f wire) f) t q =
      some (decision e f (ByzantineTree.decision (eigExecution e f wire) f) q)) := by
  have h := timed_composition e f (f+1) (ByzantineTree.observe (eigExecution e f wire) f)
    (ByzantineTree.decision (eigExecution e f wire) f) q
    (by intro t ht; simp [ByzantineTree.observe, Nat.not_le_of_gt ht])
    (by intro t ht; simp [ByzantineTree.observe, ht])
  simpa [Nat.add_assoc] using h
```

#### firstTraffic_bound

At most n(n−1) honest packets are sent.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L513)

```lean
theorem firstTraffic_bound (e : Execution n V) : firstTraffic e ≤ n * (n - 1) := by
  rw [firstTraffic_exact]
  apply Nat.mul_le_mul_right
  simpa using (List.countP_le_length (p := e.good) (l := List.finRange n))
```

#### secondTraffic_bound

Every honest sender transmits its optional candidate; the same packet bound holds.

[Lean source](../DistributedAlgorithms/QuorumReduction.lean#L518)

```lean
theorem secondTraffic_bound (e : Execution n V) (f : Nat) : secondTraffic e f ≤ n * (n - 1) := by
  rw [secondTraffic_exact]
  apply Nat.mul_le_mul_right
  simpa using (List.countP_le_length (p := e.good) (l := List.finRange n))
```

<a id="consistent-broadcast"></a>

## §6.3.4 · How do actual packets produce one-round relay?

Follow the designated port, persistent sender identities, three separate properties, and physical traffic.

#### gotInit

Designated origin port.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L28)

```lean
/-- At absolute round r examine only the designated origin port. -/
def gotInit (e : Execution n V) (q : Fin n) : Bool :=
  let tag := e.tag
  let inbox := if e.good tag.origin then (if e.initiated then [.init tag] else [])
               else e.faulty tag.round tag.origin q
  decide (.init tag ∈ inbox)
```

#### emit

Local emission.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L37)

```lean
/-- Offset 0 sends the first ECHO at absolute r+1. -/
def emit (e : Execution n V) (f offset : Nat) (s : State n) (p : Fin n) : Bool :=
  e.good p && !(s.echoed p) &&
    (if offset=0 then gotInit e p else decide (f+1 ≤ count (s.seen p)))
```

#### echoPort

Port packet.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L42)

```lean
def echoPort (e : Execution n V) (f offset : Nat) (s : State n) (p q : Fin n) : Bool :=
  let inbox := if e.good p then
      (if emit e f offset s p then [.echo e.tag] else [])
    else e.faulty (e.tag.round+offset+1) p q
  decide (.echo e.tag ∈ inbox)
```

#### step

State transition.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L48)

```lean
def step (e : Execution n V) (f offset : Nat) (s : State n) : State n :=
  let seen := fun q p => s.seen q p || echoPort e f offset s p q
  ⟨fun p => s.echoed p || emit e f offset s p,seen,
   fun q => s.accepted q || decide (n-f ≤ count (seen q))⟩
```

#### seen_iff_packet

The identity set records exactly the matching packets received on the corresponding sending port in eligible slots.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L368)

```lean
/-- Every remembered identity has a matching packet at its own port in an
    eligible slot, and every such packet is remembered. -/
theorem seen_iff_packet (e : Execution n V) (f k : Nat) (q p : Fin n) :
    (run e f k).seen q p = true ↔
      ∃ i < k, echoPort e f i (run e f i) p q = true := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    change ((run e f k).seen q p || echoPort e f k (run e f k) p q) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨k, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases h : i = k
      · right; simpa [h] using hp
      · left; exact ⟨i, by omega, hp⟩
```

#### correctness

An honest INIT causes every honest sender to emit in the first ECHO round; n−m senders suffice for the n−f threshold.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L136)

```lean
theorem correctness (e : Execution n V) (f : Nat) (budget : count (fun p => !(e.good p)) ≤ f)
    (goodOrigin : e.good e.tag.origin=true) (yes : e.initiated=true) (q : Fin n) :
    (run e f 1).accepted q=true := by
  apply accept_if_threshold _ _ 0
  apply honest_threshold _ _ budget
  intro p good
  rw [honest_echo_shared _ _ _ _ _ good]
  simp [run,step,emit,good,gotInit,goodOrigin,yes]
```

#### silent_honest

Induction over all time: f faulty identities cannot create the f+1 prior echoes needed to start an honest sender.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L145)

```lean
theorem silent_honest (e : Execution n V) (f : Nat) (budget : count (fun p => !(e.good p)) ≤ f)
    (goodOrigin : e.good e.tag.origin=true) (silent : e.initiated=false) (k : Nat) :
    ∀ p, e.good p=true → (run e f k).echoed p=false := by
  induction k with
  | zero => intro p _; rfl
  | succ k ih =>
    intro p good
    have low := cannot_bootstrap e.good ((run e f k).seen p) budget (fun u hu => by
      rw [honest_echo_shared _ _ _ _ _ hu,ih u hu])
    cases k with
    | zero => simp [run,step,emit,gotInit,goodOrigin,silent]
    | succ k =>
      change ((run e f (k+1)).echoed p || emit e f (k+1) (run e f (k+1)) p) = false
      simp [emit,good,ih p good,Nat.not_le_of_gt low]
```

#### unforgeability

With an honest silent origin, only faulty identities can be seen, so acceptance is impossible.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L160)

```lean
theorem unforgeability (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !(e.good p)) ≤ f) (goodOrigin : e.good e.tag.origin=true)
    (silent : e.initiated=false) (k : Nat) (q : Fin n) : (run e f k).accepted q=false := by
  cases ack : (run e f k).accepted q with
  | false => rfl
  | true =>
    have high := accepted_threshold _ _ _ _ ack
    have low := cannot_bootstrap e.good ((run e f k).seen q) budget (fun p (hp : e.good p=true) => by
      rw [honest_echo_shared e f k q p hp,silent_honest e f budget goodOrigin silent k p hp])
    omega
```

#### relay

An acceptance quorum contains at least f+1 honest senders; their actual echoes reach every receiver, causing all honest senders to echo by the next boundary.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L171)

```lean
theorem relay (e : Execution n V) (f k : Nat) (size : 3*f<n)
    (budget : count (fun p => !(e.good p)) ≤ f) (q : Fin n)
    (ack : (run e f k).accepted q=true) (other : Fin n) : (run e f (k+1)).accepted other=true := by
  cases k with
  | zero => simp [run] at ack
  | succ k =>
    have quorum := accepted_threshold _ _ _ _ ack
    apply accept_if_threshold
    apply honest_threshold _ _ budget
    intro p good
    rw [honest_echo_shared _ _ _ _ _ good]
    have threshold := relay_threshold e.good ((run e f (k+1)).seen q) ((run e f (k+1)).seen p)
      size budget quorum (by
        intro u gu
        rw [honest_echo_shared _ _ _ _ _ gu,honest_echo_shared _ _ _ _ _ gu]
        exact id)
    change ((run e f (k+1)).echoed p || emit e f (k+1) (run e f (k+1)) p)=true
    cases already : (run e f (k+1)).echoed p <;> simp [emit,already,good,threshold]
```

#### first_accept_unique

First acceptance is unique.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L262)

```lean
theorem first_accept_unique (e : Execution n V) (f i j : Nat) (q : Fin n)
    (lt : i<j) (first : firstAccept e f i q=true) : firstAccept e f j q=false := by
  have yes := (accepted_iff_first e f j q).mpr ⟨i,lt,first⟩
  simp [firstAccept,yes]
```

#### physical_echo_cost_bound

The finite sum counts actual honest emissions; each sender fires at most once and each emission has n−1 physical copies.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L363)

```lean
theorem physical_echo_cost_bound (e : Execution n V) (f k : Nat) :
    physicalEchoCost e f k ≤ count e.good * (n-1) := by
  rw [physical_echo_cost_eq]
  exact echo_cost_bound e f k
```

#### first_accept_iff

The previous boundary was unaccepted and the current boundary has echoes from at least n−f distinct sending ports. Duplicate packets occupy a single position.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L234)

```lean
theorem first_accept_iff (e : Execution n V) (f k : Nat) (q : Fin n) :
    firstAccept e f k q = true ↔ (run e f k).accepted q=false ∧ n-f ≤ count ((run e f (k+1)).seen q) := by
  constructor
  · intro first
    have both : (run e f k).accepted q = false ∧ (run e f (k+1)).accepted q = true := by
      simpa [firstAccept] using first
    exact ⟨both.1,accepted_threshold e f (k+1) q both.2⟩
  · rintro ⟨old,threshold⟩
    simp [firstAccept,old,accept_if_threshold _ _ _ _ threshold]
```

#### consistent_broadcast

A good initiator reaches all honest receivers on time, a silent good origin cannot be impersonated, and a first honest acceptance propagates by the following round.

[Lean source](../DistributedAlgorithms/ConsistentBroadcast.lean#L412)

```lean
theorem consistent_broadcast (e : Execution n V) (f : Nat) (_start : PositiveStart e)
    (size : 3*f<n) (budget : count (fun p => !e.good p) ≤ f) : Guarantees e f where
  validity hg yes q _ := correctness_by e f budget hg yes q
  authenticity hg silent t q _ := unforgeable_at e f size budget hg silent t q
  propagation t q _ h p _ := relay_by_next e f t size budget q h p
```

#### arbitrarily_late

Fix four processes, one fault and start round 1. For any d no process accepts through d+3. At d+4 process 2 accepts while process 1 is still waiting. All honest nodes have accepted by d+5.

[Lean source](../DistributedAlgorithms/DelayedBroadcast.lean#L52)

```lean
/-- Exercise 6.25. Regardless of the requested delay, a selective faulty
    origin can leave even the first acceptance until strictly after that delay. -/
theorem arbitrarily_late (d : Nat) :
    (∀ q : Fin 4, ∀ t ≤ d+3, acceptedBy (postponed d) 1 t q=false) ∧
    acceptedBy (postponed d) 1 (d+4) 2=true ∧
    acceptedBy (postponed d) 1 (d+4) 1=false ∧
    (∀ q : Fin 4, acceptedBy (postponed d) 1 (d+5) q=true) := by
  constructor
  · intro q t bound
    cases t with
    | zero => rfl
    | succ t =>
      change (if 1≤t+1 then (run (postponed d) 1 ((t+1)-1)).accepted q else false) = false
      simp only [Nat.le_add_left 1 t,Nat.add_sub_cancel,↓reduceIte]
      cases t with
      | zero => rfl
      | succ k =>
        by_cases past : k≤d
        · rw [still_waiting d k past]; rfl
        · have eq : k+1=d+2 := by omega
          rw [eq,release]
          exact (by decide : ∀ p : Fin 4, (run (postponed 0) 1 2).accepted p=false) q
  · have accepted : acceptedBy (postponed d) 1 (d+4) 2=true := by
      unfold acceptedBy
      change (if 1≤d+4 then (run (postponed d) 1 (d+4-1)).accepted 2 else false)=true
      simp only [show 1≤d+4 by omega,↓reduceIte,show d+4-1=d+3 by omega,after_release]
      decide
    have pending : acceptedBy (postponed d) 1 (d+4) 1=false := by
      change (if 1≤d+4 then (run (postponed d) 1 (d+4-1)).accepted 1 else false)=false
      simp only [show 1≤d+4 by omega,↓reduceIte,show d+4-1=d+3 by omega,after_release]
      decide
    exact ⟨accepted,pending,fun q => relay_by_next (postponed d) 1 (d+4) (by decide)
      (by decide : count (fun p : Fin 4 => !(p != 0)) ≤ 1) 2 accepted q⟩
```

#### wire_echoes_eq

Inspect each sending round and receiving port, excluding self-copies and faulty traffic. The total equals the number of honest nodes that have echoed times n−1.

[Lean source](../DistributedAlgorithms/ConsistentTraffic.lean#L38)

```lean
theorem wire_echoes_eq (e : Execution n V) (f k : Nat) :
    wireEchoes e f k = physicalEchoCost e f k := by
  unfold wireEchoes physicalEchoCost
  generalize List.finRange n = xs
  induction xs with
  | nil => simp
  | cons p xs ih => simp only [List.map_cons,List.sum_cons]; rw [ih,echo_copies_eq,Nat.add_mul]
```

#### wire_inits_eq

An honest origin initiating at the designated round occupies n−1 remote ports. The prefix count is zero before that release or when it never initiates.

[Lean source](../DistributedAlgorithms/ConsistentTraffic.lean#L50)

```lean
theorem wire_inits_eq (e : Execution n V) (t : Nat) : wireInits e t = initCost e t := by
  by_cases due : e.tag.round ≤ t <;> cases hg : e.good e.tag.origin <;> cases yes : e.initiated <;>
    simp [initCost,wireInits,due,hg,gotInit,yes,count] <;> exact peer_count _
```

<a id="polybyz"></a>

## §6.3.4 · Theorem 6.25 · How do PolyByz stages compose into a decision?

Derive stages from tagged broadcasts of the same positive payload, count distinct origins and latch at 2(f+1); then distinguish honest calls, per-tag copies and variable-length envelopes.

#### stages

Append stage s using only earlier entries. All tags carry the same positive Unit payload and designated round 2s+1; the presence bit ORs accepted tags by origin, so repeated stages from one origin do not add votes.

[Lean source](../DistributedAlgorithms/PolyByz.lean#L24)

```lean
def stages (w : Network n) (f : Nat) : Nat → List (StageEntry n)
  | 0 => []
  | s+1 =>
    let past := stages w f s
    past ++ [(s,activate w f s past)]
```

#### no_future

Appending later stages leaves observations at boundary 2s unchanged. Activation therefore uses the actual local past, without a circular all-round acceptance table.

[Lean source](../DistributedAlgorithms/PolyByz.lean#L65)

```lean
theorem no_future (w : Network n) (f s S : Nat) (q p : Fin n) (le : s≤S) :
    sourceAt w f S (2*s) q p = sourceAt w f s (2*s) q p := by
  apply Bool.eq_iff_iff.mpr
  rw [source_iff,source_iff]
  constructor
  · rintro ⟨i,_,yes⟩
    have := time_bound _ _ _ _ _ _ yes
    exact ⟨i,by omega,yes⟩
  · rintro ⟨i,lt,yes⟩; exact ⟨i,by omega,yes⟩
```

#### honest_at_most_once

A prior honest activation prevents every later activation through stage f. This bounds honest high-level calls, not all faulty-origin tags or their physical copies.

[Lean source](../DistributedAlgorithms/PolyByz.lean#L298)

```lean
/-- A correct origin can initiate in at most one stage. -/
theorem honest_at_most_once (w : Network n) (f i j : Nat) (p : Fin n)
    (good : w.good p=true) (lt : i<j) (within : j≤f)
    (sent : fired w f i p=true) : fired w f j p=false := by
  cases h : fired w f j p with
  | false => rfl
  | true =>
    have no := ((activation_rule w f j p good within).mp h).1 i lt
    simp_all
```

#### later_increases

A good process first sending at s>0 previously knew at least f+s origins excluding itself. Relay and its own broadcast give every observer at least f+s+1 origins by 2s+2.

[Lean source](../DistributedAlgorithms/PolyByz.lean#L162)

```lean
/-- One later honest activation adds a fresh source for everyone by its stage end. -/
theorem later_increases (w : Network n) (f s : Nat) (j : Fin n) (good : w.good j=true)
    (budget : count (fun p => !w.good p) ≤ f) (size : 3*f<n) (pos : 0<s) (time : s≤f)
    (yes : fired w f s j=true) (q : Fin n) : f+s+1≤count (known w f (2*s+2) q) := by
  obtain ⟨no,prior⟩ := (activation_rule w f s j good time).mp yes
  have lower : f+s ≤ count (known w f (2*s) j) := by simpa [show s≠0 by omega] using prior
  have share (p) (old : known w f (2*s) j p=true) : known w f (2*s+2) q p=true := by
    exact source_stable _ _ _ (2*s+1) _ q p (by omega) (source_relay _ _ _ _ j p q size budget old)
  have absent : known w f (2*s) j j=false := by
    cases h : known w f (2*s) j j with
    | false => rfl
    | true =>
      obtain ⟨i,_,started,m⟩ := actual_origin _ _ _ _ _ _ good size budget h
      have := no i (by omega)
      simp_all
  have fresh := good_delivery w f (f+1) s j q good budget (by omega) yes
  have := count_extra _ _ j share absent fresh
  omega
```

#### agreement

With n>3f and at most f static faulty identities, all honest decisions agree at D=2(f+1). The proof treats later activation and the absence of later activation separately, including f=0.

[Lean source](../DistributedAlgorithms/PolyByz.lean#L246)

```lean
theorem agreement (w : Network n) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (q r : Fin n)
    (_ : w.good q=true) (_ : w.good r=true) : decision w f q = decision w f r := by
  cases h : decision w f q <;> cases k : decision w f r <;> try rfl
  · have := propagate_one _ _ size budget r k q; simp_all
  · have := propagate_one _ _ size budget q h r; simp_all
```

#### honest_unanimity

Under the same size and fault assumptions, all honest inputs equal to v force decision v. Mixed inputs are covered by agreement; this theorem does not assert stronger mixed-input validity.

[Lean source](../DistributedAlgorithms/PolyByz.lean#L277)

```lean
theorem honest_unanimity (w : Network n) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (v : Bool) (all : ∀ p, w.good p=true → w.input p=v)
    (q : Fin n) (_ : w.good q=true) : decision w f q=v := by
  cases v with
  | true =>
    apply quorum_decides w f size budget q
    intro p gp
    have initial : fired w f 0 p=true := by simp [fired,activate,stages,gp,all p gp]
    exact source_stable _ _ _ 2 _ _ _ (by omega) (good_delivery w f _ 0 p q gp budget (by omega) initial)
  | false =>
    have never := silent_if_unanimous_zero w f size budget all
    have cap := cannot_bootstrap w.good (known w f (2*(f+1)) q) budget (by
      intro p gp
      cases hp : known w f (2*(f+1)) q p with
      | false => rfl
      | true =>
        obtain ⟨i,lt,_,yes⟩ := actual_origin _ _ _ _ _ _ gp size budget hp
        have := never i (by omega) p gp
        simp_all)
    simp [decision,show ¬2*f+1 ≤ count (known w f (2*(f+1)) q) by omega]
```

#### decisionAt

Before D there is no decision. At and after D, return the bit computed from at least 2f+1 distinct accepted origins at D; later observations cannot alter it.

[Lean source](../DistributedAlgorithms/PolyByz.lean#L313)

```lean
/-- The output is latched at the deadline, regardless of later arrivals. -/
def decisionAt (w : Network n) (f t : Nat) (q : Fin n) : Option Bool :=
  if t < 2*(f+1) then none else some (decision w f q)
```

#### traffic

Sum actual honest nonself INIT and ECHO copies over every origin/stage tag. Different tags sharing the same physical port in one round are charged separately here.

[Lean source](../DistributedAlgorithms/PolyByzTraffic.lean#L8)

```lean
/-- Physical copies on all real origin/stage instances through absolute time t. -/
def traffic (w : Network n) (f t : Nat) : Nat :=
  ((List.range (f+1)).map fun s =>
    ((List.finRange n).map fun p =>
      let e := instanceFor w (s, fired w f s) p
      wireInits e t + wireEchoes e f (t - (2*s+1))).sum).sum
```

#### silent_wire_echoes

With at most f faulty identities, an honest origin that did not activate cannot cause any honest ECHO for that tag, even with arbitrary faulty port lists.

[Lean source](../DistributedAlgorithms/PolyByzTraffic.lean#L15)

```lean
/-- A silent correct origin's instance never causes a correct ECHO. -/
theorem silent_wire_echoes (w : Network n) (f s t : Nat) (p : Fin n)
    (budget : count (fun q => !w.good q) ≤ f)
    (good : w.good p=true) (silent : fired w f s p=false) :
    wireEchoes (instanceFor w (s,fired w f s) p) f t = 0 := by
  rw [wire_echoes_eq,physical_echo_cost_eq]
  unfold echoCost count
  have empty : ∀ q, ((instanceFor w (s,fired w f s) p).good q &&
      (run (instanceFor w (s,fired w f s) p) f t).echoed q) = false := by
    intro q
    cases h : w.good q with
    | false => simp [instanceFor,h]
    | true =>
      have x := silent_honest (instanceFor w (s,fired w f s) p) f budget good silent t q h
      simp [instanceFor,h] at x ⊢
      exact x
  have eq : (fun q => (instanceFor w (s,fired w f s) p).good q &&
      (run (instanceFor w (s,fired w f s) p) f t).echoed q) = fun _ => false := by
    funext q; exact empty q
  rw [eq]
  simp
```

#### traffic_polynomial

Counting all n(f+1) instances gives (f+1)n[(n−1)+n(n−1)]. Under n>3f this is polynomial; repeated faulty tags prevent a uniform cubic individual-copy bound.

[Lean source](../DistributedAlgorithms/PolyByzTraffic.lean#L48)

```lean
/-- Conservative unconditional measured traffic bound, including every stage/tag. -/
theorem traffic_polynomial (w : Network n) (f t : Nat) :
    traffic w f t ≤ (f+1) * (n * ((n-1) + n*(n-1))) := by
  unfold traffic
  apply Nat.le_trans (sum_bounded _ _ (n * ((n-1) + n*(n-1))) ?_) (by simp)
  intro s _
  apply Nat.le_trans (sum_bounded _ _ ((n-1) + n*(n-1)) ?_) (by simp)
  intro p _
  let e := instanceFor w (s,fired w f s) p
  have init := init_cost_bound e t
  have echo := physical_echo_cost_bound e f (t-(2*s+1))
  have countle : count e.good ≤ n := by
    have h := good_count_eq e.good
    omega
  have mul := Nat.mul_le_mul_right (n-1) countle
  change wireInits e t + wireEchoes e f (t-(2*s+1)) ≤ _
  rw [wire_inits_eq,wire_echoes_eq]
  omega
```

#### trafficBearing

Count an origin/stage tag exactly when it has at least one honest nonself physical copy in the observed prefix. This differs from honest calls and from bundled envelopes.

[Lean source](../DistributedAlgorithms/PolyByzAccounting.lean#L12)

```lean
def trafficBearing (w : Network n) (f time : Nat) : Nat :=
  ((List.finRange n).map fun p =>
    (List.range (f+1)).countP (fun s => decide (0 < tagCost w f time s p))).sum
```

#### traffic_cubic_if_bearing

The premise is trafficBearing w f t≤n. It yields traffic≤n(n+1)(n−1); n>3f alone does not establish that premise.

[Lean source](../DistributedAlgorithms/PolyByzAccounting.lean#L169)

```lean
theorem traffic_cubic_if_bearing (w : Network n) (f t : Nat)
    (tags : trafficBearing w f t ≤ n) : traffic w f t ≤ n*((n+1)*(n-1)) := by
  have pop := good_count_eq w.good
  exact Nat.le_trans (traffic_by_bearing w f t)
    (Nat.mul_le_mul tags (Nat.mul_le_mul_right _ (by omega)))
```

#### honest_calls_bound

Sum actual activations of honest origins, including local-only broadcasts. At-most-once initiation bounds this sum by the honest population n−m.

[Lean source](../DistributedAlgorithms/PolyByzAccounting.lean#L127)

```lean
theorem honest_calls_bound (w : Network n) (f : Nat) : honestCalls w f ≤ count w.good := by
  have tally (xs : List (Fin n)) :
      (xs.map (fun p => if w.good p then (List.range (f+1)).countP (fun i => fired w f i p) else 0)).sum
      ≤ xs.countP w.good := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      cases gp : w.good p with
      | false => simpa [gp] using ih
      | true =>
        have once := at_most_one_stage w f p gp (fun i => fired w f i p) (fun _ h => h)
        simp [gp]; omega
  exact tally _
```

#### bearing_bound

At most (n−m)+m(f+1) tags carry honest traffic: at most one per honest origin, and up to f+1 per faulty origin. No faulty first-send rule is assumed.

[Lean source](../DistributedAlgorithms/PolyByzAccounting.lean#L141)

```lean
theorem bearing_bound (w : Network n) (f t : Nat) (budget : count (fun p => !w.good p)≤f) :
    trafficBearing w f t ≤ count w.good + count (fun p => !w.good p)*(f+1) := by
  have cap (p : Fin n) : (List.range (f+1)).countP (fun s => decide (0<tagCost w f t s p)) ≤
      if w.good p then 1 else f+1 := by
    cases h : w.good p with
    | true => exact bearing_per_honest w f t p h budget
    | false => simpa [h] using (List.countP_le_length (l:=List.range (f+1))
          (p:=fun s => decide (0<tagCost w f t s p)))
  have total (xs : List (Fin n)) : (xs.map (fun p => if w.good p then 1 else f+1)).sum =
      xs.countP w.good + xs.countP (fun p => !w.good p)*(f+1) := by
    induction xs with
    | nil => simp
    | cons p xs ih => cases h : w.good p <;> simp [h,ih,Nat.add_mul] <;> omega
  unfold trafficBearing
  exact Nat.le_trans (sum_mono (List.finRange n) _ _ (fun p _ => cap p)) (Nat.le_of_eq (total _))
```

#### traffic_by_faults

For m actual faults with m≤f, the bound on traffic is (n−m+m(f+1)) × (n−m+1) × (n−1). This counts separate copies before bundling.

[Lean source](../DistributedAlgorithms/PolyByzAccounting.lean#L157)

```lean
/-- The unconditional bound charges every faulty-origin stage separately. -/
theorem traffic_by_faults (w : Network n) (f t m : Nat)
    (faults : count (fun p => !w.good p)=m) (budget : m≤f) :
    traffic w f t ≤ ((n-m)+m*(f+1))*((n-m+1)*(n-1)) := by
  have enough : count (fun p => !w.good p)≤f := faults ▸ budget
  have tally := good_count_eq w.good
  have h : count w.good = n-m := by omega
  have le := bearing_bound w f t enough
  rw [h,faults] at le
  simpa [h] using Nat.le_trans (traffic_by_bearing w f t)
    (Nat.mul_le_mul_right ((count w.good+1)*(n-1)) le)
```

#### repeated_traffic

All honest inputs are zero; each faulty origin INITs at every odd stage. Honest ECHO copies total (f+1)m(n−m)(n−1). For n=7,f=m=2 this is 180, despite no honest high-level calls.

[Lean source](../DistributedAlgorithms/PolyByzRepetition.lean#L59)

```lean
/-- This formula counts separate physical copies for distinct tags. It makes
    no restriction on how many different stages a faulty origin may initiate. -/
theorem repeated_traffic (good : Fin n → Bool) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !good p)≤f) :
    traffic (repeatedOrigins good) f (2*(f+1)) =
      (f+1) * (count (fun p => !good p) * (count good * (n-1))) := by
  let B := count good*(n-1)
  have row (s : Nat) (hs : s≤f) (ids : List (Fin n)) :
      (ids.map (tagCost (repeatedOrigins good) f (2*(f+1)) s)).sum =
      ids.countP (fun p => !good p) * B := by
    induction ids with
    | nil => simp
    | cons p ids ih =>
      simp only [List.map_cons,List.sum_cons,ih,repeated_tag_cost good f s size budget hs p,List.countP_cons]
      cases gp : good p <;> simp [B,Nat.add_mul] <;> omega
  have cols (xs : List Nat) (valid : ∀ s ∈ xs, s≤f) :
      (xs.map (fun s => ((List.finRange n).map (tagCost (repeatedOrigins good) f (2*(f+1)) s)).sum)).sum =
      xs.length * (count (fun p => !good p)*B) := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length, row s (valid s (by simp))]
      rw [ih (fun t m => valid t (by simp [m]))]
      exact Nat.add_comm _ _
  change ((List.range (f+1)).map (fun s => ((List.finRange n).map (tagCost (repeatedOrigins good) f (2*(f+1)) s)).sum)).sum = _
  simpa only [List.length_range] using
    cols (List.range (f+1)) (fun i m => Nat.le_of_lt_succ (List.mem_range.mp m))
```

#### no_uniform_cubic

For any C and minimum population, construct n≥minimum with n>3f and exactly f faults whose separate-copy traffic exceeds Cn³. Thus the unconditional cubic question for this metric is settled negatively.

[Lean source](../DistributedAlgorithms/PolyByzRepetition.lean#L100)

```lean
/-- For separate physical copies per tag, no uniform cubic bound follows from
    n>3f alone. Both the population and the putative cubic coefficient can be
    prescribed lower bounds. All honest inputs in these executions are zero. -/
theorem no_uniform_cubic (C minimum : Nat) :
    ∃ (n f : Nat) (w : Network n), minimum ≤ n ∧ 3*f<n ∧
      count (fun p => !w.good p)=f ∧ (∀ p, w.input p=false) ∧
      C*n^3 < traffic w f (2*(f+1)) := by
  let f := 64*C+minimum+1
  let n := 3*f+1
  let good := fun p : Fin n => decide (f≤p.val)
  have hf : 0<f := by dsimp [f]; omega
  have size : 3*f<n := by simp [n]
  have m : count (fun p => !good p)=f := bad_prefix_size n f (by omega)
  have g : count good=n-f := by have := good_count_eq good; omega
  refine ⟨n,f,repeatedOrigins good,by dsimp [n,f]; omega,size,m,fun _ => rfl,?_⟩
  rw [repeated_traffic good f size (by omega),m,g]
  have small : n ≤ 4*f := by dsimp [n]; omega
  have enough : 64*C<f := by dsimp [f]; omega
  calc
    C*n^3 ≤ C*(4*f)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 3)
    _ = (64*C)*f^3 := by simp [Nat.mul_pow,Nat.mul_comm,Nat.mul_assoc]
    _ < f*f^3 := Nat.mul_lt_mul_of_pos_right enough (Nat.pow_pos hf)
    _ = f * (f * (f*f)) := by simp [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ (f+1)*(f*((n-f)*(n-1))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
```

#### tag_injective

Equality of tags forces both origins and stage indices to match, since the designated round is 2s+1. No tag is confused with a different real instance.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L19)

```lean
theorem tag_injective : Function.Injective (tagOf (n := n)) := by
  intro ⟨i,p⟩ ⟨j,q⟩ h
  have hp : p = q := congrArg Tag.origin h
  have hi : 2*i+1 = 2*j+1 := congrArg Tag.round h
  congr 1 <;> omega
```

#### reports

Enumerate every real stage/origin instance and concatenate its due INIT and emitted ECHO at the absolute clock. Keep the local self-copy; honest reports stop after D.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L25)

```lean
/-- Reports actually sent at the explicit absolute send clock.  Self copies are
    retained here; only the counting function excludes them. -/
def reports (w : Network n) (f r : Nat) (p _q : Fin n) : List (Packet n Unit) :=
  (instances n f).flatMap fun a =>
    let e := instanceFor w (a.1, fired w f a.1) a.2
    (if r = e.tag.round ∧ p = a.2 ∧ w.good p = true ∧ e.initiated = true
      then [.init e.tag] else []) ++
    (if e.tag.round < r ∧ r ≤ 2*(f+1) ∧ w.good p = true ∧
        emit e f (r-e.tag.round-1) (run e f (r-e.tag.round-1)) p = true
      then [.echo e.tag] else [])
```

#### port

Honest ports use the gathered reports. Faulty ports return their original packet list, without filtering invalid tags, reordering entries or discarding duplicates.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L36)

```lean
/-- A faulty sender's packet list is passed through unchanged. -/
def port (w : Network n) (f r : Nat) (p q : Fin n) : List (Packet n Unit) :=
  if w.good p then reports w f r p q else w.faulty r p q
```

#### init_sender_projection

At a valid tag’s designated clock, projection preserves its INIT at every physical sender/receiver port. Honest non-origins supply none; faulty lists remain arbitrary.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L98)

```lean
/-- Projection at every physical INIT sender port. An honest non-origin
    contributes no INIT for this tag; an arbitrary faulty sender's list is
    preserved. The protocol reads only the designated origin via `gotInit`. -/
theorem init_sender_projection (w : Network n) (f i : Nat) (o p q : Fin n)
    (hi : i < f+1) :
    project (.init (tagOf (i,o))) (port w f (2*i+1) p q) =
      project (.init (tagOf (i,o)))
        (if w.good p then
          (if p = o ∧ fired w f i o = true then [.init (tagOf (i,o))] else [])
         else w.faulty (2*i+1) p q) := by
  cases good : w.good p with
  | false => simp [port, good]
  | true =>
    simp only [project, port, good, ↓reduceIte, init_mem_reports]
    by_cases isOrigin : p = o <;> cases fired w f i o <;>
      simp [mem_instances, hi, tagOf, isOrigin]
```

#### init_projection

Reading the designated origin from the bundle equals gotInit of the original instance, for honest or faulty origins and every receiver, including self.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L115)

```lean
/-- INIT is read only at its designated clock and origin port, whether that
    origin is honest or faulty. No honesty assumption is imposed on the receiver. -/
theorem init_projection (w : Network n) (f i : Nat) (o q : Fin n) (hi : i < f+1) :
    project (.init (tagOf (i,o))) (port w f (2*i+1) o q) =
      gotInit (instanceFor w (i,fired w f i) o) q := by
  cases good : w.good o with
  | false => simp [project, port, good, gotInit, instanceFor, tagOf]
  | true =>
    simp only [project, port, good, ↓reduceIte, init_mem_reports]
    cases fire : fired w f i o <;>
      simp [mem_instances, hi, tagOf, gotInit, instanceFor, good, fire]
```

#### echo_projection

Through D, the ECHO projection at absolute round 2i+1+k+1 equals echoPort at relative offset k. This holds for every sender and receiver, without an honesty premise.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L127)

```lean
/-- Every admissible ECHO clock projects to the same per-tag port, for every
    physical sender and receiver, including faulty senders and local self-copy. -/
theorem echo_projection (w : Network n) (f i k : Nat) (o p q : Fin n)
    (hi : i < f+1) (due : 2*i+1+k+1 ≤ 2*(f+1)) :
    project (.echo (tagOf (i,o))) (port w f (2*i+1+k+1) p q) =
      echoPort (instanceFor w (i,fired w f i) o) f k
        (run (instanceFor w (i,fired w f i) o) f k) p q := by
  cases good : w.good p with
  | false => simp [project, port, good, echoPort, instanceFor, tagOf]
  | true =>
    have after : 2*i+1 < 2*i+1+k+1 := by omega
    have offset : 2*i+1+k+1-(2*i+1)-1 = k := by omega
    simp only [project, port, good, ↓reduceIte, echo_mem_reports]
    simp only [tagOf, offset]
    have honest : (instanceFor w (i,fired w f i) o).good p = true := good
    cases fire : emit (instanceFor w (i,fired w f i) o) f k
        (run (instanceFor w (i,fired w f i) o) f k) p <;>
      simp [mem_instances, hi, due, after, echoPort, honest, fire]
```

#### envelope_lossless

Decoding a nonempty envelope, or decoding absence as [], returns exactly the original port list. Packet order, duplicates and invalid faulty tags are preserved.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L154)

```lean
/-- Decoding a bundle loses no packet, order, or duplicate, even on faulty
    ports. Absence decodes to the original empty list. -/
theorem envelope_lossless (w : Network n) (f r : Nat) (p q : Fin n) :
    (envelope w f r p q).getD [] = port w f r p q := by
  unfold envelope
  cases port w f r p q <;> rfl
```

#### envelopeCount

Sum occupied honest nonself ports in rounds 1 through t. Empty lists and local self-copies cost zero. The definition contains no capped horizon or complexity bound.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L173)

```lean
/-- Direct measurement of rounds 1 through `t`, without a capped horizon or a
    complexity bound in the counter. Report multiplicity affects envelope
    length, not the number of envelopes at an occupied physical port. -/
def envelopeCount (w : Network n) (f : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => envelopeCount w f t + roundEnvelopes w f (t+1)
```

#### envelope_bound

At most one envelope occupies each ordered nonself port per round. Honest reports cease after D, so every horizon has this bound regardless of repeated faulty tags or envelope length.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L261)

```lean
/-- Unconditional honest nonself envelope bound, allowing arbitrary repeated
    faulty tags and arbitrary list sizes. No bit-complexity bound is asserted. -/
theorem envelope_bound (w : Network n) (f t : Nat) :
    envelopeCount w f t ≤ 2*(f+1)*n*(n-1) := by
  by_cases early : t ≤ 2*(f+1)
  · exact Nat.le_trans (envelope_bound_time w f t)
      (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (n*(n-1)) early)
  · rw [envelope_stable w f t (by omega)]
    simpa [Nat.mul_assoc] using envelope_bound_time w f (2*(f+1))
```

#### envelope_cubic

The concrete bundling convention gives envelopeCount≤n³ under n>3f, with no trafficBearing≤n premise. For n=1,f=0 only self-copy exists and the wire count is zero. No bit bound follows.

[Lean source](../DistributedAlgorithms/PolyByzBundles.lean#L271)

```lean
/-- The concrete bundling convention yields a cubic envelope count under n>3f,
    including the one-process, zero-fault case. It does not bound report bytes. -/
theorem envelope_cubic (w : Network n) (f t : Nat) (size : 3*f < n) :
    envelopeCount w f t ≤ n^3 := by
  have bound := envelope_bound w f t
  by_cases solo : n = 1
  · simp [solo] at bound ⊢
    omega
  · have rounds : 2*(f+1) ≤ n := by omega
    have cap := Nat.mul_le_mul (Nat.mul_le_mul_right n rounds) (Nat.sub_le n 1)
    exact Nat.le_trans bound (by simpa [Nat.pow_succ, Nat.mul_assoc] using cap)
```

#### fastStages_eq

Eager finite tables compute exactly the original recursively derived stages. Differential tests can evaluate the composition without replacing its activation rule.

[Lean source](../DistributedAlgorithms/PolyByzEvaluation.lean#L97)

```lean
@[simp] theorem fastStages_eq (w : Network n) (f s : Nat) : fastStages w f s = stages w f s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [fastStages, stages, ih]
    exact congrArg (fun x => stages w f s ++ [(s, x)]) (fastActivate_eq w f s (stages w f s))
```

#### fastTraffic_eq_traffic

The fast evaluator’s total equals the original per-port individual-copy traffic. It is not the bundled envelope metric.

[Lean source](../DistributedAlgorithms/PolyByzEvaluation.lean#L184)

```lean
theorem fastTraffic_eq_traffic (w : Network n) (f t : Nat) :
    fastTraffic w f t = traffic w f t := by
  rw [fastTraffic_eq_measured]
  simp [measuredTraffic, traffic, stages_as_range, List.map_map, Function.comp_def, instanceFor]
```

<a id="byzantine-population"></a>

## §6.4 · Lemma 6.26 / Theorem 6.27 · Why does unauthenticated agreement require enough processes?

Assume an arbitrary deterministic protocol tolerates the faults and eventually decides at every honest process. Three actual runs transfer opposite decisions, possibly at different times, into a single run. An operational block simulation then extends the obstruction to 2≤n≤3f.

| Honest clones | Faulty identity | Port into first honest clone | Port into second honest clone | Required of a purported consensus solution |
| --- | --- | --- | --- | --- |
| B0, C0 | A | A0 → B0 | A1 → C0 | Decide 0 |
| A1, B1 | C | C0 → A1 | C1 → B1 | Decide 1 |
| C0, A1 | B | B0 → C0 | B1 → A1 | C0 decides 0 at t0; A1 decides 1 at t1 |

Cycle order is A0—B0—C0—A1—B1—C1—A0. Each row is a normal three-process execution. Times t0 and t1 may differ; the final row violates agreement between honest decisions.

#### Protocol

State and message types are unrestricted. Methods may depend on identity and round; sending reads the sender’s own old state.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L10)

```lean
/-- Uniform, unrestricted state/message types; every method may distinguish
identities, and every post-initialization method sees the global round/boundary.
`none` is an omitted message or an absent decision. -/
structure Protocol (n : Nat) (S : Type u) (M : Type v) where
  init : Fin n → Bool → S
  send : Fin n → Fin n → Nat → S → Option M
  next : Fin n → Nat → S → (Fin n → Option M) → S
  decide : Fin n → Nat → S → Option Bool
```

#### Run

The honest set is static. Faulty senders may choose any message or omission independently for each recipient.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L23)

```lean
/-- The good mask is static. Faulty ports are an arbitrary external transcript;
no constraint is placed on a faulty process's input or decisions. -/
structure Run (n : Nat) (M : Type v) where
  input : Fin n → Bool
  good : Fin n → Bool
  faultyWire : Transcript n M
```

#### inbox

Self messages are computed locally. Other honest ports read the sender’s old state; faulty ports read the external transcript.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L35)

```lean
/-- Inbox arguments are receiver, then sender. Self messages always come from
the receiver's own old state, even for a faulty ghost. Other good ports use
the sender's old state; other faulty ports use the external transcript. -/
def inbox (P : Protocol n S M) (r : Run n M) (t : Nat) (s : Fin n → S)
    (q p : Fin n) : Option M :=
  if p = q then P.send q q t (s q)
  else if r.good p then P.send p q t (s p) else r.faultyWire t p q
```

#### state

Initialization uses each local input; each step advances from the actual inbox.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L43)

```lean
def state (P : Protocol n S M) (r : Run n M) : Nat → Fin n → S
  | 0, p => P.init p (r.input p)
  | t + 1, p => P.next p t (state P r t p) (inbox P r t (state P r t) p)
```

#### Correct

Each honest process eventually decides; unanimous honest inputs determine the value; any two actual honest decisions agree even at different times.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L74)

```lean
/-- Correctness constrains only good identities. Termination is eventual per
observer, with no common deadline. Validity constrains every actual decision;
agreement compares arbitrary, possibly different observation boundaries. -/
structure Correct (P : Protocol n S M) (r : Run n M) : Prop where
  termination : ∀ p, r.good p = true → ∃ t value, observe P r t p = some value
  validity : ∀ value, (∀ p, r.good p = true → r.input p = value) →
    ∀ p, r.good p = true → ∀ t decision,
      observe P r t p = some decision → decision = value
  agreement : ∀ p q, r.good p = true → r.good q = true →
    ∀ t₁ t₂ v₁ v₂, observe P r t₁ p = some v₁ →
      observe P r t₂ q = some v₂ → v₁ = v₂
```

#### Solves

Require all three consensus properties for every input, static fault mask within budget, and faulty-port transcript.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L86)

```lean
/-- Quantifies all Boolean inputs, static masks within budget, and arbitrary
per-recipient transcripts, including transcripts computed from another run. -/
def Solves (P : Protocol n S M) (f : Nat) : Prop :=
  ∀ r : Run n M, faultCount r ≤ f → Correct P r
```

#### neighbor

Each clone reads its own self port and the adjacent clones of the other two identities on the six-cycle.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L99)

```lean
/-- The self slot is local; each other nominal identity has exactly one
adjacent copy. The routing table (columns A,B,C) is
  A0: (A0,B0,C1)    B0: (A0,B0,C0)    C0: (A1,B0,C0)
  A1: (A1,B1,C0)    B1: (A1,B1,C1)    C1: (A0,B1,C1). -/
def neighbor (c : Fin 6) (p : Fin 3) : Fin 6 :=
  if p = nominal c then c
  else if p = nominal (previous c) then previous c else following c
```

#### cycleState

Run the original methods at A0, B0, C0, A1, B1, C1 with inputs 0, 0, 0, 1, 1, 1.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L118)

```lean
def cycleState (P : Protocol 3 S M) : Nat → Fin 6 → S
  | 0, c => P.init (nominal c) (cloneInput c)
  | t + 1, c => P.next (nominal c) t (cycleState P t c)
      (cycleInbox P t (cycleState P t) c)
```

#### local_neighbor_simulation

Induction derives state equality at every round from initial states, neighbors and actual faulty-port correspondence.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L126)

```lean
/-- Local-neighbor simulation in an actual three-process run. The hypotheses
specify only names, inputs, finite wiring, and the external faulty ports. No
state/decision equivalence is assumed. The proof inducts full good states
and compares inboxes one sender slot at a time. -/
theorem local_neighbor_simulation (P : Protocol 3 S M) (r : Run 3 M)
    (copy : Fin 3 → Fin 6)
    (names : ∀ p, r.good p = true → nominal (copy p) = p)
    (inputs : ∀ p, r.good p = true → r.input p = cloneInput (copy p))
    (neighbors : ∀ p q, r.good p = true → r.good q = true →
      neighbor (copy p) q = copy q)
    (ports : ∀ t p q, r.good p = true → r.good q = false →
      r.faultyWire t q p = P.send q p t (cycleState P t (neighbor (copy p) q))) :
    ∀ t p, r.good p = true → state P r t p = cycleState P t (copy p) := by
  intro t
  induction t with
  | zero =>
      intro p hp
      change P.init p (r.input p) = P.init (nominal (copy p)) (cloneInput (copy p))
      rw [names p hp, inputs p hp]
  | succ t ih =>
      intro p hp
      change P.next p t (state P r t p) (inbox P r t (state P r t) p) =
        P.next (nominal (copy p)) t (cycleState P t (copy p))
          (cycleInbox P t (cycleState P t) (copy p))
      rw [names p hp, ih p hp]
      congr 1
      funext q
      change inbox P r t (state P r t) p q =
        P.send q (nominal (copy p)) t (cycleState P t (neighbor (copy p) q))
      rw [names p hp]
      cases hq : r.good q with
      | true => rw [inbox_good P r t _ p q hq, ih q hq, neighbors p q hp hq]
      | false =>
          have hne : q ≠ p := by
            intro eq
            subst q
            simp [hp] at hq
          rw [inbox_faulty P r t _ p q hne hq]
          exact ports t p q hp hq
```

#### pairRun

Choose an adjacent honest pair; the third identity’s two ports replay the corresponding boundary clones’ sends.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L182)

```lean
/-- A normal execution with two good identities. Its external transcript is
computed exclusively from the independently unfolded cycle. On the relevant
faulty ports this replays:
  zero: A0→B0, A1→C0; one: C0→A1, C1→B1; seam: B0→C0, B1→A1. -/
def pairRun (P : Protocol 3 S M) (pair : Pair) : Run 3 M where
  input p := cloneInput (pairCopy pair p)
  good := pairGood pair
  faultyWire t p q := P.send p q t (cycleState P t (neighbor (pairCopy pair q) p))
```

#### pair_state

Instantiating the actual replay transcripts preserves each selected honest clone’s full state at every round.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L204)

```lean
theorem pair_state (P : Protocol 3 S M) (pair : Pair) (t : Nat) (p : Fin 3)
    (hp : pairGood pair p = true) :
    state P (pairRun P pair) t p = cycleState P t (pairCopy pair p) := by
  apply local_neighbor_simulation P (pairRun P pair) (pairCopy pair)
    (pair_names pair) (by intro p _; rfl) (pair_neighbors pair)
    (by intro t p q _ _; rfl) t p hp
```

#### pair_observe

State equality preserves both decision values and the boundaries at which they appear.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L211)

```lean
theorem pair_observe (P : Protocol 3 S M) (pair : Pair) (t : Nat) (p : Fin 3)
    (hp : pairGood pair p = true) :
    observe P (pairRun P pair) t p = cycleObserve P t (pairCopy pair p) := by
  unfold observe cycleObserve
  rw [pair_state P pair t p hp, pair_names pair p hp]
```

#### no_three_process_protocol

Lemma 6.26. Obtain termination witnesses from two unanimous-input runs and transfer their opposite decisions to one admissible run, contradicting cross-time agreement.

[Lean source](../DistributedAlgorithms/ByzantineLower.lean#L217)

```lean
/-- Lemma 6.26, for arbitrary uniform types and arbitrary identity/round-aware
deterministic methods. Termination and honest-input unanimity force opposite
cycle decisions at independently obtained times; the actual seam run preserves
both, contradicting cross-time agreement. No property of `Solves` is applied
to the six-copy cycle itself. -/
theorem no_three_process_protocol (P : Protocol 3 S M) : ¬ Solves P 1 := by
  intro solves
  have zero := solves (pairRun P .zero) (by simp)
  have one := solves (pairRun P .one) (by simp)
  have seam := solves (pairRun P .seam) (by simp)
  obtain ⟨t₀, v₀, h₀⟩ := zero.termination 2 (by rfl)
  obtain ⟨t₁, v₁, h₁⟩ := one.termination 0 (by rfl)
  have vzero : v₀ = false := zero.validity false
    (by change ∀ p, pairGood .zero p = true → cloneInput (pairCopy .zero p) = false; decide)
    2 (by rfl) t₀ v₀ h₀
  have vone : v₁ = true := one.validity true
    (by change ∀ p, pairGood .one p = true → cloneInput (pairCopy .one p) = true; decide)
    0 (by rfl) t₁ v₁ h₁
  have c₀ : cycleObserve P t₀ 2 = some false := by
    simpa [pair_observe P .zero t₀ 2 (by decide), pairCopy, vzero] using h₀
  have c₁ : cycleObserve P t₁ 3 = some true := by
    simpa [pair_observe P .one t₁ 0 (by decide), pairCopy, vone] using h₁
  have s₀ : observe P (pairRun P .seam) t₀ 2 = some false := by
    rw [pair_observe P .seam t₀ 2 (by decide)]
    exact c₀
  have s₁ : observe P (pairRun P .seam) t₁ 0 = some true := by
    rw [pair_observe P .seam t₁ 0 (by decide)]
    exact c₁
  exact Bool.false_ne_true (seam.agreement 2 0 (by rfl) (by rfl) t₀ t₁ false true s₀ s₁)
```

#### block

Assign identity p to block p mod 3 while retaining its original identity and program.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L13)

```lean
/-- Original identity `p` belongs to block `p mod 3`. -/
def block (p : Fin n) : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩
```

#### block_nonempty

For n≥3, original identities 0, 1 and 2 represent the three nonempty blocks.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L24)

```lean
theorem block_nonempty (hn : 3 ≤ n) (b : Fin 3) : ∃ p : Fin n, block p = b :=
  ⟨representative hn b, block_representative hn b⟩
```

#### block_size

From n≤3f, the within-block injection p↦p/3 proves that each block has at most f original processes.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L44)

```lean
theorem block_size (hf : n ≤ 3 * f) (b : Fin 3) : (blockMembers n b).length ≤ f := by
  have unique : (blockMembers n b).Nodup := (List.nodup_finRange n).filter _
  have mapped : ((blockMembers n b).map (blockIndex hf)).Nodup := by
    apply List.pairwise_map.mpr
    apply unique.imp_of_mem
    intro p q hp hq hne heq
    exact hne (blockIndex_injective hf p q
      ((mem_blockMembers p b).mp hp |>.trans ((mem_blockMembers q b).mp hq).symm) heq)
  have bound := mapped.length_le_of_subset
    (l₂ := List.finRange f) (by intro a _; exact List.mem_finRange a)
  simpa using bound
```

#### blockPacket

A block packs actual sends by original sender and receiver coordinates, leaving unowned entries empty.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L69)

```lean
/-- Foreign entries are masked; a good block sends only from its old owned
states. The recipient block gets the actual original recipient-specific ports. -/
def blockPacket (P : Protocol n S M) (b c : Fin 3) (t : Nat) (s : Fin n → S) :
    Matrix n M :=
  fun p q => if block p = b ∧ block q = c then P.send p q t (s p) else none
```

#### blockInbox

Compute intra-block messages locally; decode cross-block packets by original ports; an absent packet yields omitted messages.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L75)

```lean
/-- Intra-block traffic (including self) is computed locally. Cross-block
traffic is read only from the actual received packet at `(sender, receiver)`. -/
def blockInbox (P : Protocol n S M) (b : Fin 3) (t : Nat) (s : Fin n → S)
    (received : Fin 3 → Option (Matrix n M)) (q p : Fin n) : Option M :=
  if block p = b then P.send p q t (s p) else decode (received (block p)) p q
```

#### compile

Each simulator maintains its owned states, uses the original clock and methods, and observes a fixed representative’s decision.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L81)

```lean
/-- Only owned components affect the block's sends, updates and decision.
Foreign initial values are arbitrary; retaining them on update is convenient. -/
def compile (P : Protocol n S M) (hn : 3 ≤ n) :
    Protocol 3 (Fin n → S) (Matrix n M) where
  init _ bit p := P.init p bit
  send b c t s := some (blockPacket P b c t s)
  next b t s received p :=
    if block p = b then P.next p t (s p) (blockInbox P b t s received p) else s p
  decide b t s := P.decide (representative hn b) t (s (representative hn b))
```

#### liftRun

Lift block inputs and faults to original identities and decode every original faulty port from the actual matrix transcript.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L91)

```lean
/-- Lift an arbitrary reduced run. On a faulty peer port, decode the faulty
block's external packet to this receiver's block in this very round. No good
original inbox consults a faulty block's ghost state or its local self slot. -/
def liftRun (r : Run 3 (Matrix n M)) : Run n M where
  input p := r.input (block p)
  good p := r.good (block p)
  faultyWire t p q := decode (r.faultyWire t (block p) (block q)) p q
```

#### lift_faultCount

At most one faulty block, each of size at most f, gives at most f original faults.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L112)

```lean
theorem lift_faultCount (hf : n ≤ 3 * f) (r : Run 3 (Matrix n M))
    (budget : faultCount r ≤ 1) : faultCount (liftRun r) ≤ f := by
  obtain ⟨b, cover⟩ := faults_in_one_block r budget
  apply Nat.le_trans (m := (List.finRange n).countP (fun p => block p == b))
  · apply List.countP_mono_left
    intro p _ hp
    have bad : r.good (block p) = false := by simpa [liftRun] using hp
    simpa using cover (block p) bad
  · exact block_count_le hf b
```

#### block_inbox

Match self, intra-block, cross-honest-block and faulty-block messages separately.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L122)

```lean
/-- Equality of actual inboxes, split into self, another owned sender, a good
remote block, and a faulty remote block. The hypothesis compares only owned
good states. No consistency is required of any foreign state component. -/
theorem block_inbox (P : Protocol n S M) (hn : 3 ≤ n)
    (r : Run 3 (Matrix n M)) (t : Nat) (s : Fin n → S) (ss : Fin 3 → Fin n → S)
    (matched : ∀ p, r.good (block p) = true → s p = ss (block p) p)
    (q : Fin n) (hq : r.good (block q) = true) :
    inbox P (liftRun r) t s q =
      blockInbox P (block q) t (ss (block q))
        (inbox (compile P hn) r t ss (block q)) q := by
  funext p
  by_cases self : p = q
  · subst p
    rw [inbox_self]
    simp [blockInbox, matched q hq]
  · by_cases same : block p = block q
    · have hp : r.good (block p) = true := by rw [same]; exact hq
      rw [inbox_good P (liftRun r) t s q p hp]
      simp [blockInbox, same, matched p hp]
    · cases hp : r.good (block p) with
      | true =>
          rw [inbox_good P (liftRun r) t s q p hp]
          simp only [blockInbox, same, ↓reduceIte]
          rw [inbox_good (compile P hn) r t ss (block q) (block p) hp]
          simp [compile, decode, blockPacket, matched p hp]
      | false =>
          rw [inbox_faulty P (liftRun r) t s q p self hp]
          simp only [blockInbox, same, ↓reduceIte]
          rw [inbox_faulty (compile P hn) r t ss (block q) (block p) same hp]
          rfl
```

#### block_state

In every reduced run, each honest original state equals the corresponding component of its owning block at every round.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L153)

```lean
/-- Full original good states match their owning reduced components at every
round. This holds for every reduced run, even without a fault-budget bound. -/
theorem block_state (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M)) :
    ∀ t p, r.good (block p) = true →
      state P (liftRun r) t p = state (compile P hn) r t (block p) p := by
  intro t
  induction t with
  | zero => intro p _; rfl
  | succ t ih =>
      intro p hp
      rw [state_succ, state_succ]
      change P.next p t (state P (liftRun r) t p)
          (inbox P (liftRun r) t (state P (liftRun r) t) p) =
        if block p = block p then
          P.next p t (state (compile P hn) r t (block p) p)
            (blockInbox P (block p) t (state (compile P hn) r t (block p))
              (inbox (compile P hn) r t (state (compile P hn) r t) (block p)) p)
        else state (compile P hn) r t (block p) p
      rw [ite_eq_left rfl, ih p hp, block_inbox P hn r t _ _ ih p hp]
```

#### compile_correct

Representatives preserve individual termination witnesses, honest-input validity and agreement across different decision times.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L181)

```lean
/-- Correctness transfers through representatives, retaining each observer's
own termination witness and comparing arbitrary, possibly different times. -/
theorem compile_correct (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M))
    (h : Correct P (liftRun r)) : Correct (compile P hn) r where
  termination b hb := by
    have good : (liftRun r).good (representative hn b) = true := by simpa [liftRun] using hb
    obtain ⟨t, value, decision⟩ := h.termination (representative hn b) good
    exact ⟨t, value, (block_observe P hn r t b hb).symm.trans decision⟩
  validity value unanimous b hb t decision observed := by
    apply h.validity value (fun p hp => unanimous (block p) hp) (representative hn b)
      (by simpa [liftRun] using hb) t decision
    exact (block_observe P hn r t b hb).trans observed
  agreement b c hb hc t₁ t₂ v₁ v₂ first second := by
    apply h.agreement (representative hn b) (representative hn c)
      (by simpa [liftRun] using hb) (by simpa [liftRun] using hc) t₁ t₂ v₁ v₂
    · exact (block_observe P hn r t₁ b hb).trans first
    · exact (block_observe P hn r t₂ c hc).trans second
```

#### compile_solves

Combine actual-run simulation with the lifted fault budget to transfer any original consensus solution to the compiled protocol.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L199)

```lean
theorem compile_solves (P : Protocol n S M) (hn : 3 ≤ n) (hf : n ≤ 3 * f)
    (h : Solves P f) : Solves (compile P hn) 1 := by
  intro r budget
  exact compile_correct P hn r (h (liftRun r) (lift_faultCount hf r budget))
```

#### two_replay_state

Replay actual sends from a fault-free mixed-input run while making the other process faulty; the honest observer’s full state is preserved.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L232)

```lean
/-- The sole good observer has exactly its mixed-run state at all rounds.
The self slot is computed locally; the peer slot is the actual replay port. -/
theorem two_replay_state (P : Protocol 2 S M) (observer : Fin 2) (t : Nat) :
    state P (twoReplayRun P observer) t observer = state P twoMixedRun t observer := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [state_succ, state_succ, ih]
      congr 1
      funext p
      by_cases self : p = observer
      · subst p
        rw [inbox_self, inbox_self, ih]
      · have bad : (twoReplayRun P observer).good p = false := by
          simp [twoReplayRun, self]
        rw [inbox_faulty P (twoReplayRun P observer) t _ observer p self bad,
          inbox_good P twoMixedRun t _ observer p rfl]
        rfl
```

#### no_two_process_protocol

For f≥1, two singleton-honest runs force opposite decisions in the original fault-free run.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L283)

```lean
theorem no_two_process_protocol (P : Protocol 2 S M) (hf : 1 ≤ f) : ¬ Solves P f := by
  intro h
  exact no_two_process_protocol_one P (solves_mono P hf h)
```

#### no_population_protocol

Theorem 6.27. For 2≤n≤3f, no deterministic protocol meets the stated consensus requirements in this synchronous unauthenticated model.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L287)

```lean
/-- Theorem 6.27 for all populations at least two, including nonmultiples of
three and slack fault budgets. The one-process case is deliberately excluded. -/
theorem no_population_protocol (P : Protocol n S M) (hn : 2 ≤ n)
    (hf : n ≤ 3 * f) : ¬ Solves P f := by
  by_cases two : n = 2
  · subst n
    exact no_two_process_protocol P (by omega)
  · exact no_population_protocol_of_three_le P (by omega) hf
```

#### population_necessity

Under the explicit premise n≥2, general impossibility gives 3f<n as a necessary condition; the single-process case is separate.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L296)

```lean
theorem population_necessity (P : Protocol n S M) (hn : 2 ≤ n)
    (h : Solves P f) : 3 * f < n := by
  by_cases bound : n ≤ 3 * f
  · exact False.elim (no_population_protocol P hn bound h)
  · omega
```

<a id="byzantine-connectivity"></a>

## §6.5 · Necessary direction · Why must removing up to 2f vertices preserve connectivity?

Assume an arbitrary deterministic protocol tolerates f faults and eventually decides on the given undirected graph. Split a small cut into C and D and construct two reference copies. Each normal execution faults only one of those groups and stays within the f-fault budget.

| Receiving copy | A port | B port | C port | D port |
| --- | --- | --- | --- | --- |
| A0 | A0 | — | C0 | D1 |
| B0 | — | B0 | C0 | D0 |
| C0 | A0 | B0 | C0 | D0 |
| D0 | A1 | B0 | C0 | D0 |
| A1 | A1 | — | C1 | D0 |
| B1 | — | B1 | C1 | D1 |
| C1 | A1 | B1 | C1 | D1 |
| D1 | A0 | B1 | C1 | D1 |

Only A–B is absent in the four-node graph; C–D is retained. Each entry identifies the copy whose old state supplies that port’s send; — means no edge, and self messages stay local. The zero run retains A0, B0, C0; the one run retains A1, B1, C1; the mixed run retains A1, B0, D0. B0 and A1 contradict agreement at their individual decision times.

#### Symmetric

Edges agree in both directions; the protocol handles local self messages separately.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L17)

```lean
def Symmetric (E : Adjacency n) : Prop := ∀ p q, E p q = E q p
```

#### masked

Mask nonexistent peer edges at both sending and receiving, while preserving the original local self behavior.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L25)

```lean
def masked (E : Adjacency n) (P : Protocol n S M) : Protocol n S M where
  init := P.init
  send p q t s := if p = q ∨ E p q = true then P.send p q t s else none
  next q t s received := P.next q t s (maskInbox E q received)
  decide := P.decide
```

#### SolvesOn

Apply the same termination, honest-input validity and cross-time agreement requirements to the masked protocol.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L31)

```lean
def SolvesOn (E : Adjacency n) (P : Protocol n S M) (f : Nat) : Prop :=
  Solves (masked E P) f
```

#### masked_inbox

Prove that the wrapped local update receives exactly the messages from the permitted actual ports.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L43)

```lean
theorem masked_inbox (E : Adjacency n) (P : Protocol n S M) (r : Run n M)
    (t : Nat) (s : Fin n → S) (q : Fin n) :
    maskInbox E q (inbox (masked E P) r t s q) = networkInbox E P r t s q := by
  funext p
  by_cases self : p = q
  · subst p; simp [maskInbox, inbox, masked, networkInbox]
  · cases edge : E p q <;> cases good : r.good p <;>
      simp [maskInbox, inbox, masked, networkInbox, self, edge, good]
```

#### networkInbox_nonedge

Arbitrary faulty-port data cannot enter local state through a nonexistent nonself edge.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L56)

```lean
theorem networkInbox_nonedge (E : Adjacency n) (P : Protocol n S M)
    (r : Run n M) (t : Nat) (s : Fin n → S) (q p : Fin n)
    (self : p ≠ q) (edge : E p q = false) :
    networkInbox E P r t s q p = none := by simp [networkInbox, self, edge]
```

#### masked_nonedge_invariant

With identical inputs, honesty and faulty traffic on existing edges, changing nonedge data preserves every state at every round.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L69)

```lean
/-- Arbitrary changes to faulty transcripts on missing edges cannot affect
any state at any time, including the total recursion's faulty ghost states. -/
theorem masked_nonedge_invariant (E : Adjacency n) (P : Protocol n S M)
    (r r' : Run n M) (inputs : r.input = r'.input) (good : r.good = r'.good)
    (ports : ∀ t p q, E p q = true → r.faultyWire t p q = r'.faultyWire t p q) :
    ∀ t p, state (masked E P) r t p = state (masked E P) r' t p := by
  intro t
  induction t with
  | zero => intro p; simp [state, masked, inputs]
  | succ t ih =>
      intro q
      rw [masked_state_succ, masked_state_succ, ih q]
      congr 1
      funext p
      by_cases self : p = q
      · subst p; simp [networkInbox, ih]
      · cases edge : E p q with
        | false => simp [networkInbox, self, edge]
        | true => simp [networkInbox, self, edge, good, ih, ports t p q edge]
```

#### Partition

A and B are nonempty with no edge between them; C and D each have at most f vertices; every vertex has exactly one label.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L98)

```lean
structure Partition (E : Adjacency n) (label : Fin n → Role) (f : Nat) : Prop where
  A_nonempty : ∃ a, label a = .A
  B_nonempty : ∃ b, label b = .B
  no_AB : ∀ a b, label a = .A → label b = .B → E a b = false
  C_bound : roleCount label .C ≤ f
  D_bound : roleCount label .D ≤ f
```

#### sourceCopy

Only A–D ports cross to the opposite copy; every other existing port stays in the same copy.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L110)

```lean
def sourceCopy (label : Fin n → Role) (c : Bool) (q p : Fin n) : Bool :=
  if crosses (label q) (label p) then !c else c
```

#### referenceState

The two copies start with all-zero and all-one inputs and advance using original identities, clocks and old sender states.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L124)

```lean
def referenceState (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role) :
    Nat → Bool → Fin n → S
  | 0, c, p => P.init p c
  | t + 1, c, p => P.next p t (referenceState E P label t c p)
      (referenceInbox E P label t (referenceState E P label t) c p)
```

#### local_simulation

Round induction handles self messages, existing honest edges, missing edges and existing faulty edges.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L148)

```lean
/-- Compositional simulation: only existing honest edges require matching
source copies; only existing faulty edges constrain the external transcript.
The conclusion is derived by induction on complete honest local states. -/
theorem local_simulation (E : Adjacency n) (P : Protocol n S M)
    (label : Fin n → Role) (r : Run n M) (copy : Fin n → Bool)
    (inputs : ∀ p, r.good p = true → r.input p = copy p)
    (neighbors : ∀ q p, r.good q = true → r.good p = true → E p q = true →
      sourceCopy label (copy q) q p = copy p)
    (ports : ∀ t q p, r.good q = true → r.good p = false → E p q = true →
      r.faultyWire t p q =
        P.send p q t (referenceState E P label t (sourceCopy label (copy q) q p) p)) :
    ∀ t p, r.good p = true →
      state (masked E P) r t p = referenceState E P label t (copy p) p := by
  intro t
  induction t with
  | zero =>
      intro p hp
      change P.init p (r.input p) = P.init p (copy p)
      rw [inputs p hp]
  | succ t ih =>
      intro q hq
      rw [masked_state_succ]
      change P.next q t _ _ = P.next q t _ _
      rw [ih q hq]
      congr 1
      funext p
      by_cases self : p = q
      · subst p
        simp [networkInbox, referenceInbox, ih q hq]
      · cases edge : E p q with
        | false => simp [networkInbox, referenceInbox, self, edge]
        | true =>
            cases good : r.good p with
            | true =>
                simp [networkInbox, referenceInbox, self, edge, good,
                  neighbors q p hq good edge, ih p good]
            | false =>
                simp [networkInbox, referenceInbox, self, edge, good, ports t q p hq good edge]
```

#### projectionRun

The zero and one runs fault D; the mixed run faults C. Each faulty port replays the selected copy’s actual send for its recipient.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L200)

```lean
/-- Faulty ports replay the selected old reference state, separately for each
receiver. The reference computation is closed and independent of these runs. -/
def projectionRun (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role)
    (view : Projection) : Run n M where
  input := projectionCopy label view
  good := projectionGood label view
  faultyWire t p q := P.send p q t
    (referenceState E P label t (sourceCopy label (projectionCopy label view q) q p) p)
```

#### projection_sources

The absent A–B edges make the mixed run’s copy choices consistent on every actual honest edge.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L209)

```lean
theorem projection_sources (E : Adjacency n) (symmetric : Symmetric E)
    (label : Fin n → Role)
    (no_AB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (q p : Fin n)
    (hq : projectionGood label view q = true) (hp : projectionGood label view p = true)
    (edge : E p q = true) :
    sourceCopy label (projectionCopy label view q) q p = projectionCopy label view p := by
  have no_BA (a b : Fin n) (ha : label a = .A) (hb : label b = .B) : E b a = false :=
    (symmetric b a).trans (no_AB a b ha hb)
  cases view <;> cases lq : label q <;> cases lp : label p <;>
    simp_all [projectionGood, projectionCopy, sourceCopy, crosses]
```

#### projection_state

After instantiating the actual faulty replays, every honest state equals its selected reference copy at every round.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L221)

```lean
theorem projection_state (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (label : Fin n → Role)
    (no_AB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (t : Nat) (p : Fin n) (hp : projectionGood label view p = true) :
    state (masked E P) (projectionRun E P label view) t p =
      referenceState E P label t (projectionCopy label view p) p := by
  exact local_simulation E P label (projectionRun E P label view) (projectionCopy label view)
    (by intro _ _; rfl) (projection_sources E symmetric label no_AB view)
    (by intro _ _ _ _ _ _; rfl) t p hp
```

#### projection_observe

The same original program at matching states and clocks yields the same decision observation.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L231)

```lean
theorem projection_observe (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (label : Fin n → Role)
    (no_AB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (t : Nat) (p : Fin n) (hp : projectionGood label view p = true) :
    observe (masked E P) (projectionRun E P label view) t p =
      referenceObserve E P label t (projectionCopy label view p) p := by
  unfold observe referenceObserve
  change P.decide p t _ = P.decide p t _
  rw [projection_state E P symmetric label no_AB view t p hp]
```

#### projection_faultCount

Each run faults only C or only D, so its fault count is at most f.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L241)

```lean
theorem projection_faultCount (E : Adjacency n) (P : Protocol n S M)
    (label : Fin n → Role) (view : Projection) :
    faultCount (projectionRun E P label view) =
      roleCount label (if view = .seam then .C else .D) := by
  cases view <;> simp [faultCount, projectionRun, projectionGood, roleCount]
```

#### partition_obstruction

Termination and validity force opposite decisions in two runs; their individual witness times transfer to one mixed run and contradict agreement.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L247)

```lean
/-- The four-group obstruction, with no restriction on types, methods, group
sizes, or witness times. Only the three ordinary runs are assumed correct. -/
theorem partition_obstruction (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (label : Fin n → Role) (part : Partition E label f) :
    ¬ SolvesOn E P f := by
  intro solves
  have correct (view : Projection) : Correct (masked E P) (projectionRun E P label view) := by
    apply solves
    rw [projection_faultCount]
    cases view <;> simp only [reduceCtorEq, ↓reduceIte]
    · exact part.D_bound
    · exact part.D_bound
    · exact part.C_bound
  obtain ⟨a, ha⟩ := part.A_nonempty
  obtain ⟨b, hb⟩ := part.B_nonempty
  have goodA : projectionGood label .one a = true := by simp [projectionGood, ha]
  have goodB : projectionGood label .zero b = true := by simp [projectionGood, hb]
  obtain ⟨t₀, v₀, h₀⟩ := (correct .zero).termination b goodB
  obtain ⟨t₁, v₁, h₁⟩ := (correct .one).termination a goodA
  have vzero : v₀ = false := (correct .zero).validity false (by intro _ _; rfl)
    b goodB t₀ v₀ h₀
  have vone : v₁ = true := (correct .one).validity true (by intro _ _; rfl)
    a goodA t₁ v₁ h₁
  have refZero : referenceObserve E P label t₀ false b = some false := by
    simpa [projection_observe E P symmetric label part.no_AB .zero t₀ b goodB,
      projectionCopy, vzero] using h₀
  have refOne : referenceObserve E P label t₁ true a = some true := by
    simpa [projection_observe E P symmetric label part.no_AB .one t₁ a goodA,
      projectionCopy, vone] using h₁
  have seamA : projectionGood label .seam a = true := by simp [projectionGood, ha]
  have seamB : projectionGood label .seam b = true := by simp [projectionGood, hb]
  have seamZero : observe (masked E P) (projectionRun E P label .seam) t₀ b = some false := by
    rw [projection_observe E P symmetric label part.no_AB .seam t₀ b seamB]
    simpa [projectionCopy, hb] using refZero
  have seamOne : observe (masked E P) (projectionRun E P label .seam) t₁ a = some true := by
    rw [projection_observe E P symmetric label part.no_AB .seam t₁ a seamA]
    simpa [projectionCopy, ha] using refOne
  exact Bool.false_ne_true ((correct .seam).agreement b a seamB seamA
    t₀ t₁ false true seamZero seamOne)
```

#### cutC

Take the first f identities in the enumerated cut.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L292)

```lean
def cutC (cut : Fin n → Bool) (f : Nat) : List (Fin n) := (cutMembers cut).take f
```

#### cutD

The remaining identities form the other possible faulty group.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L293)

```lean
def cutD (cut : Fin n → Bool) (f : Nat) : List (Fin n) := (cutMembers cut).drop f
```

#### cut_split_disjoint

The duplicate-free cut enumeration ensures that prefix and suffix share no identity.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L304)

```lean
theorem cut_split_disjoint (cut : Fin n → Bool) (f : Nat) (p : Fin n)
    (hc : p ∈ cutC cut f) (hd : p ∈ cutD cut f) : False :=
  (cutMembers_nodup cut).rel_of_mem_take_of_mem_drop hc hd rfl
```

#### cutD_bound

A cut of size at most 2f has at most f identities left after its first f entries.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L311)

```lean
theorem cutD_bound (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f) :
    (cutD cut f).length ≤ f := by
  simp only [cutD, List.length_drop]
  unfold cutSize at budget
  omega
```

#### cutEdges

Retain the original vertex type while masking all edges incident to cut vertices.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L328)

```lean
/-- Both endpoints must survive. Local self ports are separate from graph
reachability; the seed constructor supplies a zero-hop walk at every survivor. -/
def cutEdges (E : Adjacency n) (cut : Fin n → Bool) : Adjacency n :=
  fun p q => !cut p && !cut q && E p q
```

#### Reachable

Reuse Chapter 2’s finite walks; the cut criterion explicitly requires both endpoints to survive.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L333)

```lean
def Reachable (E : Adjacency n) (cut : Fin n → Bool) (a b : Fin n) : Prop :=
  ∃ t, Synchronous.Walk (cutEdges E cut) (fun p => p == a) t b
```

#### walk_outside

Starting outside the cut, every reached vertex remains outside it.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L336)

```lean
theorem walk_outside (E : Adjacency n) (cut : Fin n → Bool) (a : Fin n)
    (ha : cut a = false) {t : Nat} {b : Fin n}
    (walk : Synchronous.Walk (cutEdges E cut) (fun p => p == a) t b) : cut b = false := by
  induction walk with
  | seed b hb =>
      have eq : b = a := by simpa using hb
      simpa [eq] using ha
  | wait _ ih => exact ih
  | hop _ edge _ =>
      simp only [cutEdges, Bool.and_eq_true] at edge
      simpa using edge.1.2
```

#### reachable_step

From a reachable node, a real edge to a surviving node extends the walk.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L356)

```lean
theorem reachable_step (E : Adjacency n) (cut : Fin n → Bool) (a : Fin n)
    (ha : cut a = false) {p q : Fin n} (hp : Reachable E cut a p)
    (hq : cut q = false) (edge : E p q = true) : Reachable E cut a q := by
  have outside := reachable_outside E cut a ha hp
  obtain ⟨t, walk⟩ := hp
  exact ⟨t + 1, Synchronous.Walk.hop walk (by simp [cutEdges, outside, hq, edge])⟩
```

#### cutLabel

The two cut parts form C and D; surviving vertices reachable from the chosen source form A, and the other survivors form B.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L363)

```lean
/-- Reachability is used classically only to choose an impossibility witness;
no decidability or finiteness condition is imposed on a protocol's types. -/
noncomputable def cutLabel (E : Adjacency n) (cut : Fin n → Bool) (f : Nat)
    (a p : Fin n) : Role := by
  classical
  exact if cut p then (if p ∈ cutC cut f then .C else .D)
    else if Reachable E cut a p then .A else .B
```

#### cut_partition

Two disconnected survivors yield nonempty separated A and B and the two required fault-budget bounds.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L407)

```lean
/-- Convert any disconnected remainder of a cut of size at most 2f into the
four groups. Prefix/suffix sizes handle both tight and slack cut budgets. -/
theorem cut_partition (E : Adjacency n) (cut : Fin n → Bool)
    (budget : cutSize cut ≤ 2 * f) (a b : Fin n) (ha : cut a = false) (hb : cut b = false)
    (apart : ¬ Reachable E cut a b) : Partition E (cutLabel E cut f a) f := by
  classical
  constructor
  · exact ⟨a, (cutLabel_A E cut f a a).mpr ⟨ha, reachable_self E cut a⟩⟩
  · exact ⟨b, (cutLabel_B E cut f a b).mpr ⟨hb, apart⟩⟩
  · intro p q hp hq
    obtain ⟨_, reachable⟩ := (cutLabel_A E cut f a p).mp hp
    obtain ⟨outside, unreachable⟩ := (cutLabel_B E cut f a q).mp hq
    cases edge : E p q with
    | false => rfl
    | true => exact False.elim (unreachable (reachable_step E cut a ha reachable outside edge))
  · exact Nat.le_trans (roleCount_le_list _ .C (cutC cut f)
      (fun p hp => (cutLabel_C E cut f a p).mp hp)) (cutC_bound cut f)
  · exact Nat.le_trans (roleCount_le_list _ .D (cutD cut f)
      (fun p hp => (cutLabel_D E cut f a p).mp hp)) (cutD_bound cut budget)
```

#### cut_obstruction

If a cut of at most 2f vertices separates two survivors, no deterministic protocol meets the consensus requirements on that undirected graph.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L427)

```lean
theorem cut_obstruction (E : Adjacency n) (P : Protocol n S M) (symmetric : Symmetric E)
    (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f)
    (a b : Fin n) (ha : cut a = false) (hb : cut b = false)
    (apart : ¬ Reachable E cut a b) : ¬ SolvesOn E P f :=
  partition_obstruction E P symmetric (cutLabel E cut f a)
    (cut_partition E cut budget a b ha hb apart)
```

#### RobustConnectivity

Require k+2≤n and a walk between every surviving pair after any removal of at most k vertices.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L434)

```lean
/-- The finite undirected vertex-cut convention: a population of at least
k+2, and walks between every ordered pair surviving every cut of size ≤ k.
The size condition ensures that an allowed cut leaves at least two vertices. -/
def RobustConnectivity (E : Adjacency n) (k : Nat) : Prop :=
  k + 2 ≤ n ∧ ∀ cut : Fin n → Bool, cutSize cut ≤ k →
    ∀ a b, cut a = false → cut b = false → Reachable E cut a b
```

#### population_necessity_on

Apply §6.4’s arbitrary-protocol lower bound to the masked protocol to obtain n>3f.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L441)

```lean
theorem population_necessity_on (E : Adjacency n) (P : Protocol n S M)
    (hn : 2 ≤ n) (solves : SolvesOn E P f) : 3 * f < n :=
  ByzantinePopulation.population_necessity (masked E P) hn solves
```

#### connectivity_necessity

For n≥2 on an undirected graph, solvability requires every removal of at most 2f vertices to leave at least two vertices and preserve connectivity.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L445)

```lean
theorem connectivity_necessity (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (hn : 2 ≤ n) (solves : SolvesOn E P f) :
    RobustConnectivity E (2 * f) := by
  have population := population_necessity_on E P hn solves
  constructor
  · by_cases zero : f = 0 <;> omega
  · intro cut budget a b ha hb
    classical
    by_cases reachable : Reachable E cut a b
    · exact reachable
    · exact False.elim (cut_obstruction E P symmetric cut budget a b ha hb reachable solves)
```

#### necessary_conditions

Derive both n>3f and the precisely defined vertex-cut criterion; this result is the necessary direction.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L457)

```lean
/-- Necessary conditions only. The n≥2 gate is essential: the one-identity
protocol deciding its own input is treated explicitly below. -/
theorem necessary_conditions (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (hn : 2 ≤ n) (solves : SolvesOn E P f) :
    3 * f < n ∧ RobustConnectivity E (2 * f) :=
  ⟨population_necessity_on E P hn solves, connectivity_necessity E P symmetric hn solves⟩
```

#### singleton_solvesOn

One process can decide its input; when it is faulty, these requirements have no honest observer to constrain.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L472)

```lean
theorem singleton_solvesOn (E : Adjacency 1) (f : Nat) : SolvesOn E singletonProtocol f := by
  intro r _
  have states (t : Nat) (p : Fin 1) : state (masked E singletonProtocol) r t p = r.input p := by
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  have observed (t : Nat) (p : Fin 1) :
      observe (masked E singletonProtocol) r t p = some (r.input p) := by
    change some (state (masked E singletonProtocol) r t p) = _
    rw [states]
  constructor
  · intro p _
    exact ⟨0, r.input p, observed 0 p⟩
  · intro value unanimous p hp t decision hd
    rw [observed] at hd
    exact (Option.some.inj hd).symm.trans (unanimous p hp)
  · intro p q _ _ t₀ t₁ v₀ v₁ h₀ h₁
    have eq : p = q := by apply Fin.ext; omega
    subst q
    rw [observed] at h₀ h₁
    exact (Option.some.inj h₀).symm.trans (Option.some.inj h₁)
```

#### singleton_not_robust

A singleton fails k+2≤n, demonstrating why the necessary-condition theorem retains n≥2.

[Lean source](../DistributedAlgorithms/ByzantineConnectivity.lean#L494)

```lean
theorem singleton_not_robust (E : Adjacency 1) (k : Nat) : ¬ RobustConnectivity E k := by
  intro h
  have := h.1
  omega
```

<a id="disjoint-path-transmission"></a>

## §6.5 · Transmission from path certificates · How does actual hop-by-hop forwarding yield reliable transmission?

Source 0 sends some 7 to destination 4 with f=1 along [0,4], [0,1,4] and [0,2,3,4]. Faulty vertex 2 injects 9 and 11 with the same tag toward vertex 3. Honest vertex 3 actually forwards the first value, 9; the other two routes preserve the input.

| Boundary | Route 0 slot | Route 1 slot | Route 2 slot | Honest reports this round | Cumulative reports | Decode of current slots |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | none | none | none | 0 | 0 | none |
| 1 | some 7 | none | none | 3 | 3 | none |
| 2 | some 7 | some 7 | none | 1 | 4 | some 7 |
| 3 | some 7 | some 7 | some 9 | 1 | 5 | some 7 |
| 4 | some 7 | some 7 | some 9 | 0 | 5 | some 7 |

The displayed decode is a calculation on current caches; the general reliability guarantee requires t≥n−1, round 4 here. Honest forwards of injected values are counted. Faulty senders’ own arbitrary traffic is outside the honest-report bound.

#### Config

The configuration supplies endpoints, static directed edges and 2f+1 raw path lists with independent indices.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L16)

```lean
structure Config (n f : Nat) where
  source : Fin n
  destination : Fin n
  edge : Fin n → Fin n → Bool
  paths : Route f → List (Fin n)
```

#### ValidRoute

The path has the specified endpoints, no repeated vertex and a real directed edge at every consecutive position.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L22)

```lean
/-- Specified endpoints, no repeated vertices, and every consecutive edge. -/
def ValidRoute (c : Config n f) (i : Route f) : Prop :=
  (c.paths i)[0]? = some c.source ∧
  (c.paths i)[(c.paths i).length - 1]? = some c.destination ∧
  (c.paths i).Nodup ∧
  ∀ k : Fin (c.paths i).length, ∀ q : Fin n,
    (c.paths i)[k.val + 1]? = some q → c.edge (c.paths i)[k.val] q = true
```

#### InternallyDisjoint

Different route indices may share only the two endpoints.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L32)

```lean
/-- Different indices may share endpoints, including identical direct paths. -/
def InternallyDisjoint (c : Config n f) : Prop :=
  ∀ i j, i ≠ j → ∀ v, v ∈ c.paths i → v ∈ c.paths j →
    v = c.source ∨ v = c.destination
```

#### InjectivePaths

This condition is reserved for the Menger certificate; the relay theorem also permits repeated direct paths with different indices.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L37)

```lean
/-- Optional extra condition for a future Menger bridge, unused by relay theorems. -/
def InjectivePaths (c : Config n f) : Prop :=
  ∀ i j, c.paths i = c.paths j → i = j
```

#### Environment

The honest set is static; faulty traffic is a complete list indexed by round, actual sender and recipient.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L62)

```lean
structure Environment (n : Nat) (M : Type u) where
  good : Fin n → Bool
  faulty : Nat → Fin n → Fin n → List (Packet M)
```

#### initial

Only source caches start with the input; all other caches start with none.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L80)

```lean
/-- The only use of the source input is initialization. -/
def initial (c : Config n f) (input : Option M) : State n f M :=
  fun v _ => if v = c.source then input else none
```

#### parse

Read the first payload with the requested numeric tag, return none on an empty match, and ignore unknown tags.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L75)

```lean
/-- First matching numeric tag wins; an empty match is logical absence. -/
def parse (tag : Nat) : List (Packet M) → Option M
  | [] => none
  | a :: rest => if a.tag = tag then some a.payload else parse tag rest
```

#### hop

Round r goes from path position r−1 to position r; round zero has no sends.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L84)

```lean
/-- Physical round zero is inactive. -/
def hop (c : Config n f) (r : Nat) (i : Route f) : Option (Fin n × Fin n) :=
  match r with
  | 0 => none
  | k + 1 => do
      let p ← (c.paths i)[k]?
      let q ← (c.paths i)[k + 1]?
      pure (p, q)
```

#### routeEvent

An honest predecessor generates the route’s report only on a real nonself edge and from a some value in its own old cache.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L93)

```lean
/-- Self events are filtered even for invalid raw routes. -/
def routeEvent (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) : Option (Event n f M) := do
  match hop c r i with
  | none => none
  | some (p, q) =>
    if p ≠ q ∧ c.edge p q = true ∧ e.good p = true then
      (old p i).map (fun m => ⟨p, q, i, m⟩)
    else none
```

#### events

Enumerate the reports actually generated this round by route index, retaining sender and receiver.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L103)

```lean
/-- Ordered actual honest reports, at most one report per route. -/
def events (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : List (Event n f M) :=
  (List.finRange (2 * f + 1)).filterMap (routeEvent c e r old)
```

#### port

Honest ports contain exactly their generated events; faulty ports keep arbitrary lists; missing edges and round zero are empty.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L116)

```lean
/-- An honest port is exactly its generated list; a bad port is its full
arbitrary list. Missing nonself edges are masked, and round zero is silent. -/
def port (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) : List (Packet M) :=
  if r = 0 then [] else
  if p ≠ q ∧ c.edge p q = true then
    if e.good p then honestPort c e r old p q else e.faulty r p q
  else []
```

#### step

Only the scheduled cache reads this round’s designated predecessor; an empty match writes none and other caches retain their values.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L125)

```lean
/-- Read only this round's designated predecessor; an empty match overwrites
with none. Unscheduled caches keep the previous round's value. -/
def step (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : State n f M := fun v i =>
  match hop c r i with
  | none => old v i
  | some (p, q) => if q = v then parse i.val (port c e r old p q) else old v i
```

#### run

Each step reads the previous round’s state; the source input is used only for initialization.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L133)

```lean
def run (c : Config n f) (e : Environment n M) (input : Option M) : Nat → State n f M
  | 0 => initial c input
  | t + 1 => step c e (t + 1) (run c e input t)
```

#### parse_honestPort

Prove from the actual report list that each index reads precisely its own generated event.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L269)

```lean
/-- Honest parsing singles out exactly the scheduled route's generated event.
Other route events cannot collide with its tag, even on the same port. -/
theorem parse_honestPort (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (i : Route f) :
    parse i.val (honestPort c e r old p q) =
      ((routeEvent c e r old i).bind (onPort p q)).map Packet.payload := by
  unfold honestPort events
  rw [List.filterMap_filterMap]
  apply (parse_indexed (fun j => (routeEvent c e r old j).bind (onPort p q)) ?_
    i (List.finRange (2 * f + 1)) (List.nodup_finRange _)).trans
  · simp
  · intro j a ha
    cases hh : routeEvent c e r old j with
    | none => simp [hh] at ha
    | some ev =>
      simp only [hh, Option.bind_some, onPort] at ha
      split at ha
      next =>
        cases ha
        exact congrArg Fin.val (routeEvent_spec c e r old j ev hh).1
      next => simp at ha
```

#### parse_honest_hop

On the scheduled real port, parsing yields the predecessor’s own old route slot, including none.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L291)

```lean
/-- A real honest scheduled hop copies its own old cache, including none. -/
theorem parse_honest_hop (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) (p q : Fin n)
    (hh : hop c r i = some (p, q)) (hne : p ≠ q)
    (edge : c.edge p q = true) (good : e.good p = true) :
    parse i.val (port c e r old p q) = old p i := by
  have hr := (hop_some c hh).1
  have hp : port c e r old p q = honestPort c e r old p q := by
    simp [port, Nat.ne_of_gt hr, hne, edge, good]
  rw [hp, parse_honestPort]
  cases hv : old p i <;> simp [routeEvent, hh, hne, edge, good, hv, onPort, Event.packet]
```

#### step_honest_hop

An honest predecessor on a valid route transfers its old value to the scheduled receiving position.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L312)

```lean
/-- Exact local update on a scheduled honest edge. -/
theorem step_honest_hop (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) (p q : Fin n)
    (valid : ValidRoute c i) (hh : hop c r i = some (p, q))
    (good : e.good p = true) : step c e r old q i = old p i := by
  have hg := valid_hop c valid hh
  simpa [step, hh] using parse_honest_hop c e r old i p q hh hg.1 hg.2 good
```

#### slot_persists

Vertex uniqueness ensures that later rounds never update this position again for the same route.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L332)

```lean
/-- Nodup means a cache is never scheduled again after its own position. -/
theorem slot_persists (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (simple : (c.paths i).Nodup) (k : Nat) (v : Fin n)
    (position : (c.paths i)[k]? = some v) (t : Nat) (later : k ≤ t) :
    run c e input t v i = run c e input k v i := by
  induction t with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ t ih =>
    by_cases eq : k = t + 1
    · rw [eq]
    · have lt : k ≤ t := by omega
      rw [run, step_unscheduled c e (t + 1) _ i v, ih lt]
      intro pos
      have := position_unique simple position pos
      omega
```

#### honest_path_position

On an all-honest valid route, position k holds the source input after round k.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L351)

```lean
/-- Induction over actual local relay steps, for arbitrary payload or absence. -/
theorem honest_path_position (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (valid : ValidRoute c i) (good : pathGood c e i = true)
    (k : Nat) (v : Fin n) (position : (c.paths i)[k]? = some v) :
    run c e input k v i = input := by
  induction k generalizing v with
  | zero =>
    have eq : v = c.source := Option.some.inj (position.symm.trans valid.1)
    simp [run, initial, eq]
  | succ k ih =>
    have bound : k < (c.paths i).length := by have := position_lt position; omega
    let p := (c.paths i)[k]'bound
    have hp : (c.paths i)[k]? = some p := List.getElem?_eq_getElem bound
    have hg : e.good p = true := (pathGood_iff c e i).mp good p (position_mem hp)
    rw [run, step_honest_hop c e (k + 1) _ i p v valid (hop_at c hp position) hg]
    exact ih p hp
```

#### honest_path_persistent

Combine hop correctness and slot persistence to retain the same value at every later time.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L368)

```lean
theorem honest_path_persistent (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (valid : ValidRoute c i) (good : pathGood c e i = true)
    (k : Nat) (v : Fin n) (position : (c.paths i)[k]? = some v)
    (t : Nat) (later : k ≤ t) : run c e input t v i = input := by
  rw [slot_persists c e input i valid.2.2.1 k v position t later]
  exact honest_path_position c e input i valid good k v position
```

#### hops_le

A duplicate-free path over Fin n contains at most n vertices and therefore at most n−1 hops.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L173)

```lean
theorem hops_le (c : Config n f) (i : Route f) (valid : ValidRoute c i) :
    (c.paths i).length - 1 ≤ n - 1 := Nat.sub_le_sub_right (length_le c i valid) 1
```

#### honest_path_delivery

At every t≥n−1, the destination slot of an honest valid route equals the source input.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L375)

```lean
/-- Every honest certified route has arrived by n−1 and stays delivered. -/
theorem honest_path_delivery (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (valid : ValidRoute c i) (good : pathGood c e i = true)
    (t : Nat) (deadline : n - 1 ≤ t) : run c e input t c.destination i = input :=
  honest_path_persistent c e input i valid good _ c.destination valid.2.1 t
    (Nat.le_trans (hops_le c i valid) deadline)
```

#### faultyWitness_internal

Honest endpoints ensure that the first faulty vertex on a faulty route is internal.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L403)

```lean
/-- Honest endpoints make every chosen faulty witness an internal vertex. -/
theorem faultyWitness_internal (c : Config n f) (e : Environment n M)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (i : Route f) (bad : pathGood c e i = false) :
    faultyWitness c e i ∈ c.paths i ∧ faultyWitness c e i ≠ c.source ∧
      faultyWitness c e i ≠ c.destination := by
  have spec := faultyWitness_spec c e i bad
  refine ⟨spec.1, ?_, ?_⟩ <;> intro eq <;> rw [eq] at spec <;> simp_all
```

#### faulty_paths_le

Interior disjointness makes the map from faulty routes to faulty vertices injective, bounding faulty routes by f.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L412)

```lean
/-- Inject the actual bad route indices into the actual faulty vertices.
No received-slot or good-path-count premise is assumed. -/
theorem faulty_paths_le (c : Config n f) (e : Environment n M)
    (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f) :
    count (fun i => !pathGood c e i) ≤ f := by
  let badRoutes := (List.finRange (2 * f + 1)).filter (fun i => !pathGood c e i)
  let badVertices := (List.finRange n).filter (fun v => !e.good v)
  have bad_of_mem (i : Route f) (hi : i ∈ badRoutes) : pathGood c e i = false := by
    simpa [badRoutes] using hi
  have unique : badRoutes.Nodup := (List.nodup_finRange _).filter _
  have mapped : (badRoutes.map (faultyWitness c e)).Nodup := by
    apply List.pairwise_map.mpr
    apply unique.imp_of_mem
    intro i j hi hj ne eq
    have wi := faultyWitness_internal c e hs hd i (bad_of_mem i hi)
    have wj := faultyWitness_internal c e hs hd j (bad_of_mem j hj)
    have shared := disjoint i j ne (faultyWitness c e i) wi.1 (eq ▸ wj.1)
    exact shared.elim wi.2.1 wi.2.2
  have subset : badRoutes.map (faultyWitness c e) ⊆ badVertices := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have spec := faultyWitness_spec c e i (bad_of_mem i hi)
    simp [badVertices, spec.2]
  have bound := mapped.length_le_of_subset subset
  have cap : badRoutes.length ≤ badVertices.length := by simpa using bound
  have cap' : count (fun i => !pathGood c e i) ≤ count (fun v => !e.good v) := by
    simpa [count, badRoutes, badVertices, List.countP_eq_length_filter] using cap
  exact Nat.le_trans cap' budget
```

#### decode

Read only f and the 2f+1 destination Option values, finding a value occurring at least f+1 times; none participates in the count.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L143)

```lean
/-- Only f and destination slots enter the decoder, including none as a value. -/
def decode [DecidableEq M] (f : Nat) (slots : Route f → Option M) : Option M :=
  match (List.finRange (2 * f + 1)).find? (fun i => decide (f + 1 ≤ votes slots (slots i))) with
  | none => none
  | some i => slots i
```

#### threshold_unique

Two distinct values cannot each occur at least f+1 times among 2f+1 slots.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L446)

```lean
/-- Two different Option values cannot both have a strict majority. -/
theorem threshold_unique (slots : Route f → Option M) (a b : Option M)
    (ha : f + 1 ≤ votes slots a) (hb : f + 1 ≤ votes slots b) : a = b := by
  by_cases eq : a = b
  · exact eq
  · have bound (ids : List (Route f)) :
        ids.countP (fun i => decide (slots i = a)) +
        ids.countP (fun i => decide (slots i = b)) ≤ ids.length := by
      induction ids with
      | nil => simp
      | cons i ids ih =>
        by_cases hia : slots i = a <;> by_cases hib : slots i = b <;>
          simp_all <;> omega
    have total := bound (List.finRange (2 * f + 1))
    simp only [List.length_finRange] at total
    change votes slots a + votes slots b ≤ 2 * f + 1 at total
    omega
```

#### decode_of_threshold

Once a value reaches the threshold, candidate search and uniqueness force the decoder to return it.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L464)

```lean
/-- Any threshold value is returned, including a threshold of absent values. -/
theorem decode_of_threshold (slots : Route f → Option M) (value : Option M)
    (threshold : f + 1 ≤ votes slots value) : decode f slots = value := by
  unfold decode
  cases found : (List.finRange (2 * f + 1)).find?
      (fun i => decide (f + 1 ≤ votes slots (slots i))) with
  | none =>
    have no := List.find?_eq_none.mp found
    have pos : 0 < (List.finRange (2 * f + 1)).countP
        (fun i => decide (slots i = value)) := by
      change 0 < votes slots value
      omega
    obtain ⟨i, hi, hit⟩ := List.countP_pos_iff.mp pos
    have eq : slots i = value := by simpa using hit
    have := no i hi
    simp [eq, threshold] at this
  | some i =>
    have yes : f + 1 ≤ votes slots (slots i) := by
      simpa using List.find?_some found
    exact threshold_unique slots (slots i) value yes threshold
```

#### delivery_threshold

The faulty-route bound and actual path delivery yield at least f+1 destination slots containing the source input.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L485)

```lean
/-- The node budget supplies f+1 delivered witnesses, rather than assuming them. -/
theorem delivery_threshold (c : Config n f) (e : Environment n M) (input : Option M)
    (valid : Valid c) (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f)
    (t : Nat) (deadline : n - 1 ≤ t) :
    f + 1 ≤ votes (run c e input t c.destination) input := by
  have bad := faulty_paths_le c e disjoint hs hd budget
  have majority := honest_threshold (pathGood c e)
    (fun i => decide (run c e input t c.destination i = input)) bad
    (by intro i hi; simpa using honest_path_delivery c e input i (valid i) hi t deadline)
  have size : 2 * f + 1 - f = f + 1 := by omega
  simpa [size, votes] using majority
```

#### reliable_transmission

For distinct honest endpoints, valid internally disjoint routes and at most f faults, decoding at t≥n−1 equals the source input.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L499)

```lean
/-- The certified relay theorem for arbitrary n, f, M, input and faulty lists.
Path-list injectivity is deliberately absent. No graph existence or consensus
simulation theorem is asserted here. -/
theorem reliable_transmission (c : Config n f) (e : Environment n M) (input : Option M)
    (_distinct : c.source ≠ c.destination) (valid : Valid c)
    (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f)
    (t : Nat) (deadline : n - 1 ≤ t) :
    decode f (run c e input t c.destination) = input :=
  decode_of_threshold _ input (delivery_threshold c e input valid disjoint hs hd budget t deadline)
```

#### event_physical_port

Each honest event retains its exact sender and receiver and appears on the corresponding honest port.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L551)

```lean
/-- An actual event's packet is present on precisely its own honest physical
port; no generated copy is silently counted on an unrelated port. -/
theorem event_physical_port (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (a : Event n f M) (ha : a ∈ events c e r old)
    (p q : Fin n) (good : e.good p = true) :
    a.packet ∈ port c e r old p q ↔ a.sender = p ∧ a.receiver = q := by
  have spec := event_spec c e r old a ha
  have hr := (hop_some c spec.1).1
  by_cases edge : p ≠ q ∧ c.edge p q = true
  · have hp : port c e r old p q = honestPort c e r old p q := by
      simp [port, Nat.ne_of_gt hr, edge, good]
    rw [hp, honestPort_mem]
    constructor
    · rintro ⟨b, hb, bp, bq, same⟩
      have tags : a.route = b.route := Fin.ext (congrArg Packet.tag same)
      have eq := event_route_unique c e r old a b ha hb tags
      simpa [eq] using And.intro bp bq
    · rintro ⟨ap, aq⟩
      exact ⟨a, ha, ap, aq, rfl⟩
  · have hp : port c e r old p q = [] := by simp [port, Nat.ne_of_gt hr, edge]
    rw [hp]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨ap, aq⟩
    exact edge (by simpa [← ap, ← aq] using And.intro spec.2.1 spec.2.2.1)
```

#### messages

Sum actual honest nonself send events, including honest forwards of faulty injections.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L149)

```lean
/-- Actual report-copy count over positive physical rounds; no bit-size claim. -/
def messages (c : Config n f) (e : Environment n M) (input : Option M) : Nat → Nat
  | 0 => 0
  | t + 1 => messages c e input t + (events c e (t + 1) (run c e input t)).length
```

#### events_per_round

Each route generates at most one actual report per round, giving at most 2f+1.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L576)

```lean
/-- At most one actual report per route in any round, even on raw routes. -/
theorem events_per_round (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : (events c e r old).length ≤ 2 * f + 1 := by
  simpa [events] using List.length_filterMap_le (routeEvent c e r old)
    (List.finRange (2 * f + 1))
```

#### no_events_after

The valid-path length bound excludes new honest reports after round n−1.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L582)

```lean
/-- The schedule, not a delivery oracle, excludes all events after n−1. -/
theorem no_events_after (c : Config n f) (e : Environment n M)
    (valid : Valid c) (r : Nat) (after : n - 1 < r) (old : State n f M) :
    events c e r old = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have spec := event_spec c e r old a ha
  have pos := (hop_some c spec.1).2.2
  have bound := length_le c a.route (valid a.route)
  have lt := position_lt pos
  omega
```

#### messages_bound

Valid routes bound every prefix’s honest reports by (2f+1)(n−1), without bounding the faulty senders’ own traffic.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L594)

```lean
/-- All prefixes are bounded; injections can generate honest forwards and
those forwards remain inside this actual event count. -/
theorem messages_bound (c : Config n f) (e : Environment n M) (input : Option M)
    (valid : Valid c) (t : Nat) : messages c e input t ≤ (2 * f + 1) * (n - 1) := by
  have sharper : ∀ t, messages c e input t ≤ (2 * f + 1) * min t (n - 1) := by
    intro t
    induction t with
    | zero => simp [messages]
    | succ t ih =>
      rw [messages]
      by_cases before : t + 1 ≤ n - 1
      · rw [Nat.min_eq_left before, Nat.mul_succ]
        have prev : min t (n - 1) = t := Nat.min_eq_left (by omega)
        rw [prev] at ih
        have cap := events_per_round c e (t + 1) (run c e input t)
        omega
      · rw [no_events_after c e valid (t + 1) (by omega), List.length_nil, Nat.add_zero,
          Nat.min_eq_right (by omega)]
        have prev : min t (n - 1) = n - 1 := Nat.min_eq_right (by omega)
        simpa [prev] using ih
  exact Nat.le_trans (sharper t) (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
```

#### silent_messages

With input none and silent faulty ports, every prefix has zero honest reports.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L646)

```lean
/-- An entirely silent execution really costs zero, rather than a fixed budget. -/
theorem silent_messages (c : Config n f) (e : Environment n M)
    (silent : ∀ r p q, e.good p = false → e.faulty r p q = [])
    (t : Nat) : messages c e none t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [messages, ih, events_of_empty c e (t + 1) _ (silent_run c e silent t)]
    rfl
```

#### transmission_guarantees

With at most f faulty processes, 2f + 1 valid paths with disjoint interiors carry the input between distinct honest endpoints in n − 1 hops, using at most (2f + 1)(n − 1) honest reports. VertexConnectivity derives the routes and NetworkSimulation composes the channels.

[Lean source](../DistributedAlgorithms/PathTransmission.lean#L679)

```lean
/-- Population, delivery and actual report-copy bounds in one certificate API.
Menger and complete-protocol transport simulation remain separate obligations. -/
theorem transmission_guarantees [DecidableEq M]
    (c : Config n f) (e : Environment n M) (input : Option M)
    (distinct : c.source ≠ c.destination) (valid : Valid c)
    (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f) :
    2 ≤ n ∧ (∀ t, n - 1 ≤ t → decode f (run c e input t c.destination) = input) ∧
      (∀ t, messages c e input t ≤ (2 * f + 1) * (n - 1)) :=
  ⟨two_le c distinct,
    fun t ht => reliable_transmission c e input distinct valid disjoint hs hd budget t ht,
    messages_bound c e input valid⟩
```

<a id="vertex-connectivity-paths"></a>

## §6.5 · From connectivity to route certificates · Why does graph connectivity supply reliable transmission routes?

First prove the full correspondence between Boolean cuts and simple-graph connectivity, then invoke the compiled Menger theorem. Routes are fixed before payloads and faulty executions. The explicit K4 paths [0,3], [0,1,3] and [0,2,3] are executable; the general certificate selection is noncomputable.

| Graph | n | Maximum deletions k | RobustConnectivity E k | Corresponding vertex parameter k+1 |
| --- | --- | --- | --- | --- |
| K4 | 4 | 2 | true | 3 |
| C4 | 4 | 1 | true | 2 |
| C4 | 4 | 2 | false | 3 |

A four-cycle stays connected after any one deletion; deleting 1 and 3 separates 0 and 2. K4 transmission with f=1 uses three paths. Empty and singleton graphs fail the size condition, and diagonal edges do not change these results.

#### graph

Turn symmetric Boolean adjacency into a simple graph on the same Fin n, retaining true edges only between distinct vertices.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L19)

```lean
/-- Only distinct true Boolean edges enter the simple graph. -/
def graph (E : Adjacency n) (symmetric : Symmetric E) : SimpleGraph (Fin n) where
  Adj p q := p ≠ q ∧ E p q = true
  symm := ⟨fun p q h => ⟨h.1.symm, (symmetric q p).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
```

#### cutFinset

Construct a finite set from the actual Boolean-cut enumeration.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L28)

```lean
/-- An executable finite set with exactly the book's enumerated cut members. -/
def cutFinset (cut : Fin n → Bool) : Finset (Fin n) := (cutMembers cut).toFinset
```

#### cutSize_eq_card

The duplicate-free Boolean-cut enumeration has the same length as the corresponding finite-set cardinality.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L34)

```lean
theorem cutSize_eq_card (cut : Fin n → Bool) : cutSize cut = (cutFinset cut).card :=
  (List.toFinset_card_of_nodup (cutMembers_nodup cut)).symm
```

#### cutMask

Represent finite-set membership by a Boolean cut mask.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L37)

```lean
/-- The Boolean membership mask of a finite cut. -/
def cutMask (X : Finset (Fin n)) : Fin n → Bool := fun p => decide (p ∈ X)
```

#### survivors

The survivor subtype explicitly carries evidence that the vertex was not deleted.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L47)

```lean
/-- Survivor subtypes carry the endpoint guards explicitly. -/
def survivors (cut : Fin n → Bool) : Set (Fin n) := {p | cut p = false}
```

#### walk_reachable

For surviving endpoints, turn a book walk into induced-simple-graph reachability; waits and diagonal hops add no graph edge.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L59)

```lean
/-- Erase waits and diagonal hops; all remaining hops are induced graph edges. -/
theorem walk_reachable (E : Adjacency n) (hs : Symmetric E) (cut : Fin n → Bool)
    (a : Fin n) (ha : cut a = false) {t : Nat} {b : Fin n}
    (walk : Synchronous.Walk (cutEdges E cut) (fun p => p == a) t b)
    (hb : cut b = false) :
    ((graph E hs).induce (survivors cut)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction walk with
  | seed b h =>
      have hba : b = a := by simpa using h
      subst b
      exact .rfl
  | wait _ ih => exact ih hb
  | @hop t p q walk edge ih =>
      have hp := walk_outside E cut a ha walk
      by_cases hpq : p = q
      · subst q
        exact ih hp
      · have hedge : E p q = true := by
          simp only [cutEdges, Bool.and_eq_true] at edge
          exact edge.2
        exact (ih hp).trans (SimpleGraph.Adj.reachable (show
          ((graph E hs).induce (survivors cut)).Adj ⟨p, hp⟩ ⟨q, hb⟩ from ⟨hpq, hedge⟩))
```

#### reachable_of_graph_walk

Each induced-graph edge gives an actual Boolean hop between surviving vertices.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L82)

```lean
/-- Conversely, each genuine graph hop gives a book hop at surviving vertices. -/
theorem reachable_of_graph_walk (E : Adjacency n) (hs : Symmetric E)
    (cut : Fin n → Bool) {a b : survivors cut}
    (walk : ((graph E hs).induce (survivors cut)).Walk a b) :
    Reachable E cut a.val b.val := by
  induction walk using SimpleGraph.Walk.concatRec with
  | Hnil => exact reachable_self E cut _
  | @Hconcat a p q walk edge ih =>
      exact reachable_step E cut a.val a.property ih q.property edge.2
```

#### reachable_iff_induce

With both endpoints surviving, book reachability is equivalent to reachability in the induced graph.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L92)

```lean
/-- Reachability correspondence with both endpoints explicitly surviving. -/
theorem reachable_iff_induce (E : Adjacency n) (hs : Symmetric E)
    (cut : Fin n → Bool) (a b : Fin n) (ha : cut a = false) (hb : cut b = false) :
    Reachable E cut a b ↔
      ((graph E hs).induce (survivors cut)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · rintro ⟨t, walk⟩
    exact walk_reachable E hs cut a ha walk hb
  · rintro ⟨walk⟩
    exact reachable_of_graph_walk E hs cut walk
```

#### robustConnectivity_iff_isVertexConnected

For every k, RobustConnectivity after at most k deletions is equivalent to (k+1)-vertex connectivity. The size condition k+2≤n is preserved, so empty and singleton graphs fail it.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L103)

```lean
/-- Complete representation equivalence, including cardinality and the
nonempty induced remainder. In particular it is false for n = 0 and n = 1. -/
theorem robustConnectivity_iff_isVertexConnected (E : Adjacency n)
    (hs : Symmetric E) (k : Nat) :
    RobustConnectivity E k ↔ (graph E hs).IsVertexConnected (k + 1) := by
  classical
  constructor
  · rintro ⟨hsize, hreach⟩
    have hcard : ((k + 1 : Nat) : ℕ∞) < ENat.card (Fin n) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (show k + 1 < n by omega)
    refine ⟨hcard, fun X hX => ?_⟩
    let T := X.toFinset
    have hTX : (T : Set (Fin n)) = X := Set.coe_toFinset X
    have hTcard : T.card ≤ k := by
      have h : (T.card : ℕ∞) < (k + 1 : Nat) := by
        simpa [← Set.encard_coe_eq_coe_finsetCard, hTX] using hX
      have : T.card < k + 1 := by exact_mod_cast h
      omega
    have hne : Xᶜ.Nonempty := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, Set.compl_empty_iff]
      intro huniv
      have h := huniv ▸ hX
      rw [Set.encard_univ] at h
      exact (lt_irrefl _) (lt_trans h hcard)
    have hsurv : survivors (cutMask T) = Xᶜ := by rw [survivors_cutMask, hTX]
    have hc : ((graph E hs).induce (survivors (cutMask T))).Connected := by
      refine { preconnected := ?_, nonempty := ?_ }
      · intro a b
        exact (reachable_iff_induce E hs _ a.val b.val a.property b.property).mp
          (hreach _ (by simpa using hTcard) _ _ a.property b.property)
      · rw [hsurv]
        exact hne.to_subtype
    rw [hsurv] at hc
    exact hc
  · intro h
    have hcard : k + 1 < n := by
      have hc := h.1
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hc
      exact_mod_cast hc
    refine ⟨by omega, fun cut hcut a b ha hb => ?_⟩
    have hc := h.2 (cutFinset cut : Set (Fin n)) (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      have : (cutFinset cut).card < k + 1 := by rw [← cutSize_eq_card]; omega
      exact_mod_cast this)
    rw [← survivors_eq_compl] at hc
    exact (reachable_iff_induce E hs cut a b ha hb).mpr
      (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
```

#### robustConnectivity_congr

Two symmetric adjacencies agreeing off the diagonal have equivalent cut-robustness conditions.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L161)

```lean
theorem robustConnectivity_congr (E F : Adjacency n) (hs : Symmetric E) (ht : Symmetric F)
    (same : ∀ p q, p ≠ q → E p q = F p q) (k : Nat) :
    RobustConnectivity E k ↔ RobustConnectivity F k := by
  rw [robustConnectivity_iff_isVertexConnected E hs,
    robustConnectivity_iff_isVertexConnected F ht, graph_eq_of_offDiagonal E F hs ht same]
```

#### configOfWalks

Use each graph walk’s own support list, retaining the original Boolean adjacency and specified endpoints.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L167)

```lean
/-- Preserve the original Boolean edge relation and the walks' exact support
lists; this conversion itself is executable when the walks are supplied. -/
def configOfWalks (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) : PathTransmission.Config n f where
  source := s
  destination := d
  edge := E
  paths i := (W i).support
```

#### configOfWalks_valid

A simple path supplies the specified endpoints, no repeated vertices, and genuine original edges between consecutive vertices.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L176)

```lean
theorem configOfWalks_valid (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) (hp : ∀ i, (W i).IsPath) :
    PathTransmission.Valid (configOfWalks E hs f s d W) := by
  intro i
  change (W i).support[0]? = some s ∧
    (W i).support[(W i).support.length - 1]? = some d ∧
    (W i).support.Nodup ∧
    ∀ k : Fin (W i).support.length, ∀ q : Fin n,
      (W i).support[k.val + 1]? = some q → E (W i).support[k.val] q = true
  refine ⟨?_, ?_, ((W i).isPath_def).mp (hp i), ?_⟩
  · rw [List.getElem?_eq_getElem (by simp)]
    simp
  · simp only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  · intro k q hq
    have hlt := (List.getElem?_eq_some_iff.mp hq).choose
    have hbound : k.val < (W i).length := by
      simp only [SimpleGraph.Walk.length_support] at hlt
      omega
    have hq' : (W i).getVert (k.val + 1) = q :=
      Option.some.inj (((W i).getVert_eq_support_getElem? (by omega)).trans hq)
    rw [SimpleGraph.Walk.support_getElem_eq_getVert, ← hq']
    exact ((W i).adj_getVert_succ hbound).2
```

#### configOfWalks_disjoint

Interior disjointness of graph walks gives interior disjointness of their support lists.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L201)

```lean
theorem configOfWalks_disjoint (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) (hd : SimpleGraph.InternallyDisjoint W) :
    PathTransmission.InternallyDisjoint (configOfWalks E hs f s d W) := by
  intro i j hij v hi hj
  exact hd hij v hi hj
```

#### configOfWalks_injective

Use external Walk.support_injective to transfer injectivity of walks to their support lists; this is separate from interior disjointness.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L207)

```lean
/-- Empty interiors alone would allow repeated direct paths. Support
injectivity transfers the separate injectivity guarantee from Menger. -/
theorem configOfWalks_injective (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) (hi : Function.Injective W) :
    PathTransmission.InjectivePaths (configOfWalks E hs f s d W) := by
  intro i j hij
  exact hi (SimpleGraph.Walk.support_injective hij)
```

#### exists_config

Starting from RobustConnectivity E (2f), invoke the pinned cslib-frontier Menger theorem to obtain 2f+1 distinct simple paths. Distinct endpoints and original adjacency are preserved; the rights/dependency page identifies the external proof.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L215)

```lean
/-- Apply the actual imported finite Menger theorem at 2f+1, starting only
from the book's Boolean-cut robustness assumption. -/
theorem exists_config (E : Adjacency n) (hs : Symmetric E) (f : Nat)
    (robust : RobustConnectivity E (2 * f)) (s d : Fin n) (distinct : s ≠ d) :
    ∃ c : PathTransmission.Config n f,
      c.source = s ∧ c.destination = d ∧ c.edge = E ∧
      PathTransmission.Valid c ∧ PathTransmission.InternallyDisjoint c ∧
      PathTransmission.InjectivePaths c := by
  have connected := (robustConnectivity_iff_isVertexConnected E hs (2 * f)).mp robust
  obtain ⟨W, hi, hp, hd⟩ :=
    ((Cslib.Algorithms.Lean.MaxFlow.isVertexConnected_iff_forall_exists_injective_internallyDisjoint
      (graph E hs) (2 * f + 1)).mp connected).2 distinct
  exact ⟨configOfWalks E hs f s d W, rfl, rfl, rfl,
    configOfWalks_valid E hs f s d W hp,
    configOfWalks_disjoint E hs f s d W hd,
    configOfWalks_injective E hs f s d W hi⟩
```

#### Certificate

A certificate packages routes with validity, interior disjointness and injectivity; its type contains no payload or faulty execution.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L232)

```lean
/-- A route certificate is indexed by the original graph and fixed endpoints.
Payloads and faulty environments are absent from its data and construction. -/
structure Certificate (E : Adjacency n) (f : Nat) (s d : Fin n) where
  config : PathTransmission.Config n f
  source_eq : config.source = s
  destination_eq : config.destination = d
  edge_eq : config.edge = E
  valid : PathTransmission.Valid config
  disjoint : PathTransmission.InternallyDisjoint config
  injective : PathTransmission.InjectivePaths config
```

#### certificate

Classical choice names the finite family whose existence Menger proves. This definition is noncomputable and does not implement a general path finder.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L243)

```lean
/-- Noncomputable selection of a finite certificate. This names a witness;
it is not an executable algorithm for finding the routes. -/
noncomputable def certificate (E : Adjacency n) (hs : Symmetric E) (f : Nat)
    (robust : RobustConnectivity E (2 * f)) (s d : Fin n) (distinct : s ≠ d) :
    Certificate E f s d :=
  let c := (exists_config E hs f robust s d distinct).choose
  let h := (exists_config E hs f robust s d distinct).choose_spec
  ⟨c, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
```

#### transmission_guarantees

For a fixed certificate, any decidable-equality payload type and Option input, distinct honest endpoints and at most f faulty vertices imply correct decoding at every t≥n−1 and at most (2f+1)(n−1) honest reports over every prefix.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L252)

```lean
/-- Any such fixed certificate composes with the physical relay theorem,
including absent inputs, all later delivery times, and every cost prefix. -/
theorem Certificate.transmission_guarantees {E : Adjacency n} {s d : Fin n}
    (c : Certificate E f s d) (distinct : s ≠ d)
    {M : Type u} [DecidableEq M] (e : PathTransmission.Environment n M) (input : Option M)
    (hs : e.good s = true) (hd : e.good d = true)
    (budget : ConsistentBroadcast.count (fun v => !e.good v) ≤ f) :
    2 ≤ n ∧
      (∀ t, n - 1 ≤ t → PathTransmission.decode f
        (PathTransmission.run c.config e input t d) = input) ∧
      (∀ t, PathTransmission.messages c.config e input t ≤ (2 * f + 1) * (n - 1)) := by
  have h := PathTransmission.transmission_guarantees c.config e input
    (by simpa only [c.source_eq, c.destination_eq] using distinct) c.valid c.disjoint
    (by simpa only [c.source_eq] using hs) (by simpa only [c.destination_eq] using hd) budget
  simpa only [c.destination_eq] using h
```

#### transmission_guarantees

Fix paths for the graph, fault budget and distinct endpoints before choosing the payload and execution. This gives delivery and a report bound for one channel. NetworkSimulation composes such channels across virtual rounds.

[Lean source](../DistributedAlgorithms/VertexConnectivity.lean#L268)

```lean
/-- The chosen family depends only on E, symmetry, f, robustness, and distinct
endpoints, before quantifying over payloads, inputs, or faulty traffic.
The cost counts actual honest report copies over every execution prefix. -/
theorem transmission_guarantees (E : Adjacency n) (hs : Symmetric E) (f : Nat)
    (robust : RobustConnectivity E (2 * f)) (s d : Fin n) (distinct : s ≠ d) :
    let c := certificate E hs f robust s d distinct
    ∀ {M : Type u} [DecidableEq M] (e : PathTransmission.Environment n M) (input : Option M),
      e.good s = true → e.good d = true →
      ConsistentBroadcast.count (fun v => !e.good v) ≤ f →
      2 ≤ n ∧
        (∀ t, n - 1 ≤ t → PathTransmission.decode f
          (PathTransmission.run c.config e input t d) = input) ∧
        (∀ t, PathTransmission.messages c.config e input t ≤ (2 * f + 1) * (n - 1)) := by
  intro c M _ e input hsource hdest budget
  exact c.transmission_guarantees distinct e input hsource hdest budget
```

<a id="multiplexed-transmission"></a>

## §6.5 · Local multiplexed transmission · How do virtual channels share physical ports without mixing?

With four nodes and f=0, channels 0→2 and 0→3 carry 12 and 13 along [0,1,2] and [0,1,3]; other source inputs are absent. Both reports first use physical port 0→1, then separate through vertex 1’s actual output ports. Their virtual destination tags never change.

| Hop | Actual physical port | Reports (source,destination,route,payload) | Reports in this list |
| --- | --- | --- | --- |
| 1 | 0 → 1 | (0,2,0,12), (0,3,0,13) | 2 |
| 2 | 1 → 2 | (0,2,0,12) | 1 |
| 2 | 1 → 3 | (0,3,0,13) | 1 |

This example arrives at hop 2; the general guarantee is t≥n−1, hop 3 here. Cumulative reports are 4, counting both entries of a shared list separately. This proves one transmission window; the complete-protocol compilation route below composes repeated windows and transfers correctness.

#### Config

One original Boolean adjacency and raw routes indexed by virtual source, destination and route number.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L19)

```lean
/-- One original (possibly directed) adjacency; raw route lists need no proof. -/
structure Config (n f : Nat) where
  edge : Fin n → Fin n → Bool
  paths : Fin n → Fin n → Route f → List (Fin n)
```

#### channel

The channel configuration retains the specified endpoints and exactly the original adjacency.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L24)

```lean
def Config.channel (c : Config n f) (s d : Fin n) : PathTransmission.Config n f :=
  ⟨s, d, c.edge, c.paths s d⟩
```

#### Valid

Require existing route validity only for distinct virtual endpoints; virtual self channels emit no network packets.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L27)

```lean
def Valid (c : Config n f) : Prop :=
  ∀ s d, s ≠ d → PathTransmission.Valid (c.channel s d)
```

#### InternallyDisjoint

Each distinct endpoint pair has internally disjoint routes; different channels may still share vertices and physical ports.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L30)

```lean
def InternallyDisjoint (c : Config n f) : Prop :=
  ∀ s d, s ≠ d → PathTransmission.InternallyDisjoint (c.channel s d)
```

#### Packet

A packet records virtual source, virtual destination, route tag and payload. Numeric tags can represent unknown or out-of-range identities.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L41)

```lean
/-- Numeric virtual channel tags persist through every physical hop. -/
structure Packet (M : Type u) where
  source : Nat
  destination : Nat
  route : Nat
  payload : M
  deriving DecidableEq, Repr
```

#### project

Preserve list order while retaining reports with matching virtual endpoints; do not sort or deduplicate.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L52)

```lean
/-- Filter the virtual pair first, preserving the full order of matching route
tags. In particular, no sorting or deduplication of faulty traffic occurs. -/
def project (s d : Fin n) (xs : List (Packet M)) : List (PathTransmission.Packet M) :=
  xs.filterMap fun a =>
    if a.source = s.val ∧ a.destination = d.val then some ⟨a.route, a.payload⟩ else none
```

#### initialLocal

A node initializes channels originating at itself from its own destination-indexed input row; other channel slots start empty.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L58)

```lean
/-- The only input row available at initialization belongs to this node. -/
def initialLocal (v : Fin n) (input : Fin n → Option M) : LocalState n f M :=
  fun s d _ => if v = s then input d else none
```

#### localReport

The current genuine nonself hop determines physical endpoints; the payload comes only from the sender’s own old cache.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L68)

```lean
/-- One scheduled report, using only this sender's old cache. The recipient is
the physical hop successor, independent of the packet's virtual destination. -/
def localReport (c : Config n f) (p : Fin n) (r : Nat) (old : LocalState n f M)
    (q s d : Fin n) (i : Route f) : Option (PathTransmission.Packet M) :=
  if PathTransmission.hop (c.channel s d) r i = some (p, q) ∧ p ≠ q ∧ c.edge p q = true then
    (old s d i).map (fun m => ⟨i.val, m⟩)
  else none
```

#### localSend

Combine reports in fixed source/destination/route order. The interface reads no global state, input matrix or good mask.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L80)

```lean
/-- Actual ordered lists per physical recipient: ascending source, destination,
then route. The local rule does not read a good mask or any other node's state. -/
def localSend (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) (q : Fin n) : List (Packet M) :=
  (List.finRange n).flatMap fun s => (List.finRange n).flatMap fun d =>
    if s = d then [] else (channelReports c p r old q s d).map (tag s d)
```

#### localNext

Use only the node’s cache and actual incoming lists; filter the virtual channel, then take the first matching route tag. No match writes none; unscheduled slots retain their values.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L87)

```lean
/-- Read the designated predecessor's real list, project the channel, then use
the accepted first-match route parser. Self channels are inert. -/
def localNext (c : Config n f) (v : Fin n) (r : Nat) (old : LocalState n f M)
    (incoming : Fin n → List (Packet M)) : LocalState n f M := fun s d i =>
  if s = d then old s d i else
  match PathTransmission.hop (c.channel s d) r i with
  | none => old s d i
  | some (p, q) =>
      if q = v then PathTransmission.parse i.val (project s d (incoming p)) else old s d i
```

#### Environment

The static good mask and arbitrary hop/sender/receiver faulty lists belong to execution semantics, not local transition inputs.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L97)

```lean
structure Environment (n : Nat) (M : Type u) where
  good : Fin n → Bool
  faulty : Nat → Fin n → Fin n → List (Packet M)
```

#### projectEnvironment

Keep the good mask and filter faulty lists by virtual channel, preserving hop time, endpoint order and duplicate order.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L101)

```lean
def projectEnvironment (e : Environment n M) (s d : Fin n) : PathTransmission.Environment n M :=
  ⟨e.good, fun r p q => project s d (e.faulty r p q)⟩
```

#### port

Hop zero, self ports and absent edges are empty. Honest ports use actual local output; faulty ports retain their arbitrary full lists.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L104)

```lean
/-- Static faults and graph masking are execution semantics, outside local code.
Bad senders retain their arbitrary entire lists and their original ordering. -/
def port (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) : List (Packet M) :=
  if r = 0 then [] else
  if p ≠ q ∧ c.edge p q = true then
    if e.good p then localSend c p r (old p) q else e.faulty r p q
  else []
```

#### step

Pass actual physical inboxes to each node’s localNext; the step is not defined as a product of already-proved channel runs.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L117)

```lean
def step (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : State n f M :=
  fun v => localNext c v r (old v) (inbox c e r old v)
```

#### run

Combine local initial rows, then boundary t+1 executes hop t+1. This component does not reset windows.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L121)

```lean
/-- Boundary t+1 executes hop t+1, exactly as in PathTransmission.run. -/
def run (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) : Nat → State n f M
  | 0 => initial input
  | t + 1 => step c e (t + 1) (run c e input t)
```

#### localSend_project

Filtering the actual local output yields exactly the reports of the specified distinct-endpoint channel.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L160)

```lean
/-- Ordered projection of the executable sender, without any certificate. -/
theorem localSend_project (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) (q s d : Fin n) (distinct : s ≠ d) :
    project s d (localSend c p r old q) = channelReports c p r old q s d := by
  simp only [localSend, project_flatMap]
  have pair (a b : Fin n) :
      project s d (if a = b then [] else
        (channelReports c p r old q a b).map (tag a b)) =
      if a = s then (if b = d then channelReports c p r old q a b else []) else [] := by
    by_cases ha : a = s <;> by_cases hb : b = d <;> by_cases hab : a = b <;>
      simp_all [project_tag]
  simp only [pair]
  have inner (a : Fin n) :
      ((List.finRange n).flatMap fun b =>
        if a = s then (if b = d then channelReports c p r old q a b else []) else []) =
      if a = s then channelReports c p r old q a d else [] := by
    by_cases h : a = s
    · simp only [h, ite_true]
      exact flatMap_select _ (List.nodup_finRange n) d (List.mem_finRange d) _
    · simp [h]
  simp only [inner]
  exact flatMap_select _ (List.nodup_finRange n) s (List.mem_finRange s) _
```

#### channelReports_eq_honestPort

For an honest physical sender, derive equality with the existing single-channel honestPort from actual hops and old caches.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L231)

```lean
/-- The local physical list, projected in order, equals the accepted honest
single-channel port for a good physical sender. -/
theorem channelReports_eq_honestPort (c : Config n f) (e : Environment n M)
    (r : Nat) (old : State n f M) (p q s d : Fin n) (good : e.good p = true) :
    channelReports c p r (old p) q s d =
      PathTransmission.honestPort (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) p q := by
  simp only [channelReports, PathTransmission.honestPort, PathTransmission.events,
    List.filterMap_filterMap]
  congr 1
  funext i
  exact localReport_eq c e r old p q s d good i
```

#### honestPort_project

Compose ordered channel filtering with honest-port correspondence, preserving report order and actual physical endpoints.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L244)

```lean
theorem honestPort_project (c : Config n f) (e : Environment n M)
    (r : Nat) (old : State n f M) (p q s d : Fin n)
    (distinct : s ≠ d) (good : e.good p = true) :
    project s d (localSend c p r (old p) q) =
      PathTransmission.honestPort (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) p q := by
  rw [localSend_project c p r (old p) q s d distinct,
    channelReports_eq_honestPort c e r old p q s d good]
```

#### port_project

For arbitrary raw routes and faulty lists, the projected physical port is exactly the single-channel port.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L253)

```lean
/-- Faulty list order, physical sender/receiver order and hop time are unchanged. -/
theorem port_project (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q s d : Fin n) (distinct : s ≠ d) :
    project s d (port c e r old p q) =
      PathTransmission.port (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) p q := by
  by_cases zero : r = 0
  · simp [port, PathTransmission.port, zero]
  · by_cases edge : p ≠ q ∧ c.edge p q = true
    · cases good : e.good p with
      | false => simp [port, PathTransmission.port, Config.channel,
          projectEnvironment, zero, edge, good]
      | true =>
        simpa [port, PathTransmission.port, Config.channel, projectEnvironment,
          zero, edge.1, edge.2, good] using
          honestPort_project c e r old p q s d distinct good
    · simp [port, PathTransmission.port, Config.channel, zero, edge]
```

#### step_project

Derive step equality from localNext and actual port correspondence, preserving receiver, route and hop time.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L271)

```lean
/-- This projection is proved from localNext and the actual physical ports. -/
theorem step_project (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (s d : Fin n) (distinct : s ≠ d) :
    projectState (step c e r old) s d =
      PathTransmission.step (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) := by
  funext v i
  cases hh : PathTransmission.hop (c.channel s d) r i with
  | none => simp [projectState, step, localNext, distinct, PathTransmission.step, hh]
  | some pair =>
    obtain ⟨p, q⟩ := pair
    by_cases eq : q = v
    · subst q
      simp only [projectState, step, localNext, distinct, ite_false, hh, ite_true,
        PathTransmission.step, inbox]
      rw [port_project c e r old p v s d distinct]
    · simp [projectState, step, localNext, distinct, PathTransmission.step, hh, eq]
```

#### run_project

For arbitrary raw routes, payloads, faulty lists, vertices and times, projected caches equal the existing channel run; no route certificate is needed for this equality.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L289)

```lean
/-- Equality for arbitrary raw routes, payloads, faulty lists, nodes and route
indices, at every boundary. This is derived from local execution, not its definition. -/
theorem run_project (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (s d : Fin n) (distinct : s ≠ d) (t : Nat) :
    projectState (run c e input t) s d =
      PathTransmission.run (c.channel s d) (projectEnvironment e s d) (input s d) t := by
  induction t with
  | zero =>
    funext v i
    by_cases eq : v = s <;>
      simp [run, initial, initialLocal, projectState, PathTransmission.run,
        PathTransmission.initial, Config.channel, eq]
  | succ t ih =>
    rw [run, step_project c e (t + 1) _ s d distinct, ih, PathTransmission.run]
```

#### reliable_transmission

For distinct honest endpoints, valid internally disjoint routes for that channel, and at most f faulty vertices, decoding at t≥n−1 equals the original Option input.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L304)

```lean
/-- Delivery follows from path certificates and the actual vertex fault budget;
there is no reliable-message premise. Absence (none) is included. -/
theorem reliable_transmission [DecidableEq M] (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (s d : Fin n) (distinct : s ≠ d)
    (valid : PathTransmission.Valid (c.channel s d))
    (disjoint : PathTransmission.InternallyDisjoint (c.channel s d))
    (hs : e.good s = true) (hd : e.good d = true)
    (budget : count (fun v => !e.good v) ≤ f) (t : Nat) (deadline : n - 1 ≤ t) :
    PathTransmission.decode f (run c e input t d s d) = input s d := by
  change PathTransmission.decode f (projectState (run c e input t) s d d) = input s d
  rw [run_project c e input s d distinct t]
  exact PathTransmission.reliable_transmission (c.channel s d) (projectEnvironment e s d)
    (input s d) distinct valid disjoint hs hd budget t deadline
```

#### localNext_channel_congr

If every incoming port has the same projection onto the target channel, its cache update is unchanged; other channels may vary.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L365)

```lean
/-- A channel's local update depends only on its own old slots and projected
predecessor lists. All other virtual tags are observationally irrelevant. -/
theorem localNext_channel_congr (c : Config n f) (v : Fin n) (r : Nat)
    (old old' : LocalState n f M) (incoming incoming' : Fin n → List (Packet M))
    (s d : Fin n) (slots : ∀ i, old s d i = old' s d i)
    (ports : ∀ p, project s d (incoming p) = project s d (incoming' p)) :
    localNext c v r old incoming s d = localNext c v r old' incoming' s d := by
  funext i
  simp only [localNext, slots, ports]
```

#### run_self

Virtual self channels do not relay network traffic and retain initialized values. NetworkSimulation.virtualInbox separately computes the original protocol’s self message locally.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L358)

```lean
theorem run_self (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (t : Nat) (v s : Fin n) (i : Route f) :
    run c e input t v s s i = initialLocal v (input v) s s i := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [run, step] using ih
```

#### roundMessages

Sum honest physical-list lengths over physical endpoint pairs; two reports in one list count as two.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L450)

```lean
/-- The actual real good-sender lists, counted entry by entry. Self ports are
already empty; neither envelope counts nor payload bit sizes appear here. -/
def roundMessages (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : Nat :=
  sumFin fun p => sumFin fun q => if e.good p then (port c e r old p q).length else 0
```

#### messages

Accumulate actual per-hop report counts, excluding faulty senders’ own traffic and including honest forwards of forged payloads.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L456)

```lean
def messages (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) : Nat → Nat
  | 0 => 0
  | t + 1 => messages c e input t + roundMessages c e (t + 1) (run c e input t)
```

#### roundMessages_eq_channels

For any old state, honest physical-list entries equal the sum of actual events over distinct-endpoint virtual channels.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L540)

```lean
/-- Exact round count of tagged entries in the real physical lists, decomposed
into the accepted single-channel event counts. No certificate is required. -/
theorem roundMessages_eq_channels (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) :
    roundMessages c e r old =
      sumFin (fun s => sumFin (fun d => if s = d then 0 else
        (PathTransmission.events (c.channel s d) (projectEnvironment e s d) r
          (projectState old s d)).length)) := by
  simp only [roundMessages, physical_length]
  rw [sumFin_four_comm]
  apply sumFin_congr
  intro s
  apply sumFin_congr
  intro d
  by_cases same : s = d
  · simp [same]
  · simp only [same, ite_false]
    exact channel_physical_count _ _ _ _
```

#### messages_eq_channels

Per-hop counting and run projection make the cumulative physical count exactly the sum of single-channel messages.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L559)

```lean
/-- Actual prefix cost equals the sum of existing PathTransmission.messages
for every distinct ordered virtual channel, with the same boundary index. -/
theorem messages_eq_channels (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (t : Nat) :
    messages c e input t =
      sumFin (fun s => sumFin (fun d => if s = d then 0 else
        PathTransmission.messages (c.channel s d) (projectEnvironment e s d) (input s d) t)) := by
  induction t with
  | zero => simp [messages, PathTransmission.messages]
  | succ t ih =>
    rw [messages, ih, roundMessages_eq_channels, ← sumFin_add]
    apply sumFin_congr
    intro s
    rw [← sumFin_add]
    apply sumFin_congr
    intro d
    by_cases distinct : s = d
    · simp [distinct]
    · simp only [distinct, ite_false, PathTransmission.messages]
      rw [run_project c e input s d distinct t]
```

#### messages_bound

Valid routes imply at most n(n−1)(2f+1)(n−1) honest reports over any prefix. This bound does not require interior disjointness and is not an envelope, bit or repeated-window lifetime bound.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L580)

```lean
/-- Single-window bound for every prefix, including prefixes after the final
hop. Only distinct-pair validity is needed; faulty injections may cause honest
forwarding and those copies are counted. There is no reset or lifetime claim. -/
theorem messages_bound (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (valid : Valid c) (t : Nat) :
    messages c e input t ≤ n * (n - 1) * (2 * f + 1) * (n - 1) := by
  rw [messages_eq_channels]
  calc
    _ ≤ sumFin (fun s : Fin n => sumFin (fun d => if s = d then 0 else
        (2 * f + 1) * (n - 1))) := by
      apply sumFin_mono
      intro s
      apply sumFin_mono
      intro d
      by_cases distinct : s = d
      · simp [distinct]
      · simp only [distinct, ite_false]
        exact PathTransmission.messages_bound _ _ _ (valid s d distinct) t
    _ = n * (n - 1) * (2 * f + 1) * (n - 1) := by
      simp only [sumFin_except, sumFin_const, Nat.mul_assoc]
```

#### silent_messages

If every source input is absent and faulty ports are silent, there are no honest reports. This is a sufficient condition, not a necessary one.

[Lean source](../DistributedAlgorithms/MultiplexedTransmission.lean#L601)

```lean
/-- Silent source rows and silent bad ports give zero actual traffic, without
route certificates. The presence of arbitrary injections is not assumed away
in messages_bound or messages_eq_channels. -/
theorem silent_messages (c : Config n f) (e : Environment n M)
    (silent : ∀ r p q, e.good p = false → e.faulty r p q = []) (t : Nat) :
    messages c e (fun _ _ => none) t = 0 := by
  rw [messages_eq_channels]
  have channel (s d : Fin n) :
      PathTransmission.messages (c.channel s d) (projectEnvironment e s d) none t = 0 := by
    apply PathTransmission.silent_messages
    intro r p q bad
    change project s d (e.faulty r p q) = []
    rw [silent r p q bad, project_nil]
  simp [channel]
```

<a id="network-simulation"></a>

## §6.5 · Compiling repeated protocol rounds · How does one virtual round become real multihop communication?

For three nodes L=n−1=2. Bₜ is one honest node’s base state at virtual time t. Each window completes two hops, decodes, updates the base once and resets the caches. At boundary 2 the table stores the next window’s initialization; the relay-2 cache just decoded is no longer stored.

| Physical boundary rho | Virtual round rho/L | Base | Stored cache | Visible observation |
| --- | --- | --- | --- | --- |
| 0 | 0 | B₀ | init(send 0 B₀) | decide 0 B₀ |
| 1 | 0 | B₀ | relay 1 | none |
| 2 | 1 | B₁ | init(send 1 B₁) | decide 1 B₁ |
| 3 | 1 | B₁ | relay 1 | none |
| 4 | 2 | B₂ | init(send 2 B₂) | decide 2 B₂ |

In the compiled n=2, L=1 example, physical round zero sends immediately. The next boundary has bases 330 and 1380; the just-decoded 10 differs from the new cache’s 1340. Checks also cover transient decisions, some [] payloads, poisoned nonedges and every K4 input pattern and single faulty identity.

#### windowLength

One virtual round takes L=n−1 physical rounds. The correspondence assumes n≥2, so L is positive.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L15)

```lean
abbrev windowLength (n : Nat) := n - 1
```

#### LocalState

Store the base protocol state and only this node’s relay-cache row. No other node’s base state is available to the local transition.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L17)

```lean
structure LocalState (n f : Nat) (S : Type u) (M : Type v) where
  base : S
  cache : MultiplexedTransmission.LocalState n f M
```

#### wrap

An empty physical report list is encoded as none. A report carrying a list-valued payload some [] remains a present report.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L21)

```lean
/-- The physical envelope is optional; an empty list has no reports. This
does not erase a list-valued payload inside an individual report. -/
def wrap (xs : List (Packet M)) : Option (List (Packet M)) :=
  match xs with
  | [] => none
  | _ :: _ => some xs
```

#### physicalPorts

Discard physical self ports and nonedges, including arbitrary traffic from faulty senders. The remaining lists come from the receiver’s actual inbox.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L33)

```lean
/-- Identify physical ports by their sender and discard self and nonedges,
including arbitrary bad traffic there. Only the receiver's actual inbox is read. -/
def physicalPorts (c : Config n f) (q : Fin n)
    (received : Fin n → Option (List (Packet M))) (p : Fin n) : List (Packet M) :=
  if p ≠ q ∧ c.edge p q = true then unwrap (received p) else []
```

#### postHop

At physical round rho execute hop rho mod L+1 from the old local cache and identified incoming ports. Round zero therefore executes hop one.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L39)

```lean
def postHop (c : Config n f) (q : Fin n) (rho : Nat)
    (old : LocalState n f S M) (received : Fin n → Option (List (Packet M))) :
    MultiplexedTransmission.LocalState n f M :=
  localNext c q (rho % windowLength n + 1) old.cache (physicalPorts c q received)
```

#### virtualInbox

Remote slots decode the final updated cache. The virtual self slot is the local call P.send q q t base, independent of graph loops.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L44)

```lean
/-- Remote slots use the post-hop cache. Virtual self communication is local
and independent of physical loops or physical self reports. -/
def virtualInbox [DecidableEq M] (P : Protocol n S M) (q : Fin n) (t : Nat)
    (base : S) (after : MultiplexedTransmission.LocalState n f M) (s : Fin n) : Option M :=
  if s = q then P.send q q t base else PathTransmission.decode f (after s q)
```

#### localInit

Initialize the base using this node’s own input, then initialize its source caches from its per-destination virtual sends at time zero.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L50)

```lean
def localInit (P : Protocol n S M) (q : Fin n) (bit : Bool) : LocalState n f S M :=
  let base := P.init q bit
  ⟨base, initialLocal q (fun d => P.send q d 0 base)⟩
```

#### localStep

Intermediate hops retain the base. The last hop updates the cache, decodes, applies P.next once, then resets source caches using the new base and t+1.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L54)

```lean
def localStep [DecidableEq M] (P : Protocol n S M) (c : Config n f)
    (q : Fin n) (rho : Nat) (old : LocalState n f S M)
    (received : Fin n → Option (List (Packet M))) : LocalState n f S M :=
  let after := postHop c q rho old received
  let t := rho / windowLength n
  if rho % windowLength n + 1 = windowLength n then
    let base := P.next q t old.base (virtualInbox P q t old.base after)
    ⟨base, initialLocal q (fun d => P.send q d (t + 1) base)⟩
  else ⟨old.base, after⟩
```

#### compiled

A ByzantineLower.Protocol with local initialization, send and next methods. Decisions are visible at multiples of L, including zero; intermediate boundaries return none.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L64)

```lean
/-- A genuine arbitrary-state, arbitrary-message protocol. Physical round
zero executes hop one, including n=2. Decisions include boundary zero and
are hidden at every intermediate physical boundary. -/
def compiled [DecidableEq M] (P : Protocol n S M) (c : Config n f) :
    Protocol n (LocalState n f S M) (List (Packet M)) where
  init := localInit P
  send p q rho old := wrap (localSend c p (rho % windowLength n + 1) old.cache q)
  next := localStep P c
  decide p rho old :=
    if rho % windowLength n = 0 then P.decide p (rho / windowLength n) old.base else none
```

#### physicalState

Run the compiled protocol through ByzantineConnectivity.masked on the supplied Boolean adjacency. This is the actual recursive execution used by the theorems.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L77)

```lean
/-- All correspondences use this actual masked protocol recursion. -/
def physicalState (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (rho : Nat) : Fin n → LocalState n f S M :=
  state (masked c.edge (compiled P c)) r rho
```

#### windowEnvironment

For relay hop r≥1, the faulty packet list is the physical transcript at tL+r−1, with sender/receiver and list order unchanged. Hop zero is unused.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L106)

```lean
/-- The window bad list is the real physical transcript, in its original
sender/receiver and packet order. Hop zero is explicitly silent and unused. -/
def windowEnvironment (r : Run n (List (Packet M))) (t : Nat) :
    MultiplexedTransmission.Environment n M where
  good := r.good
  faulty hop p q := if hop = 0 then [] else
    unwrap (r.faultyWire (t * windowLength n + (hop - 1)) p q)
```

#### windowInput

Record each source’s sends at boundary tL for proving a window correspondence. This global matrix is proof data and is never passed to local send or next.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L114)

```lean
def windowInput (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t : Nat) (s d : Fin n) : Option M :=
  P.send s d t (physicalState P c r (t * windowLength n) s).base
```

#### windowRun

Execute the existing multiplexed relay using that boundary’s source values and the shifted real faulty transcript.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L118)

```lean
def windowRun (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t k : Nat) : MultiplexedTransmission.State n f M :=
  MultiplexedTransmission.run c (windowEnvironment r t) (windowInput P c r t) k
```

#### boundary_cache

Expanding the preceding last-hop transition proves that stored caches at tL are initialization for window t. This includes faulty ghost states and needs no reliable-delivery premise.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L134)

```lean
/-- Boundary caches are initialized from that node's newly stored base.
This follows directly from the preceding final transition, without assuming
anything about delivery or about the virtual execution. It includes ghosts. -/
theorem boundary_cache (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t : Nat) (q : Fin n) :
    (physicalState P c r (t * windowLength n) q).cache =
      initialLocal q (fun d => P.send q d t (physicalState P c r (t * windowLength n) q).base) := by
  cases t with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ t =>
    rw [next_boundary hn, physicalState_succ]
    simp only [localStep, clock_mod t _ (last_offset hn), last_hop hn, ite_true,
      clock_div hn t _ (last_offset hn)]
```

#### physicalPorts_eq_window

Given prior cache equality, unfold actual masked inboxes to obtain exactly the multiplexed relay ports, including faulty lists, absent edges and self suppression.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L148)

```lean
/-- Exact compatibility with the masked topology, for arbitrary raw routes
and faulty lists. Both self ports and bad nonexistent ports are empty. -/
theorem physicalPorts_eq_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t k : Nat) (hk : k < windowLength n)
    (caches : ∀ p, (physicalState P c r (t * windowLength n + k) p).cache =
      windowRun P c r t k p) (q : Fin n) :
    physicalPorts c q (actualInbox P c r (t * windowLength n + k) q) =
      MultiplexedTransmission.inbox c (windowEnvironment r t) (k + 1)
        (windowRun P c r t k) q := by
  funext p
  by_cases self : p = q
  · subst p
    simp [physicalPorts, MultiplexedTransmission.inbox, MultiplexedTransmission.port]
  · cases edge : c.edge p q <;> cases good : r.good p <;>
      simp [physicalPorts, actualInbox, networkInbox, compiled,
        MultiplexedTransmission.inbox, MultiplexedTransmission.port,
        windowEnvironment, self, edge, good, clock_mod t k hk, caches]
```

#### window_correspondence

Induct on offset k<L: base states stay fixed and each local cache equals relay time k. This operational equality requires no route validity or fault bound.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L166)

```lean
/-- Stored caches at offset k<L are the actual multiplexed run at k; the
base is constant throughout that window. No route or fault premise is needed
for this operational equality, and it holds even for physical ghost states. -/
theorem window_correspondence (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat) (hk : k < windowLength n) :
    ∀ q, (physicalState P c r (t * windowLength n + k) q).base =
        (physicalState P c r (t * windowLength n) q).base ∧
      (physicalState P c r (t * windowLength n + k) q).cache = windowRun P c r t k q := by
  induction k with
  | zero =>
    intro q
    constructor
    · rfl
    · exact boundary_cache P c r hn t q
  | succ k ih =>
    have small : k < windowLength n := by omega
    have prev := ih small
    intro q
    have off : k + 1 ≠ windowLength n := by omega
    rw [show t * windowLength n + (k + 1) = (t * windowLength n + k) + 1 by omega,
      physicalState_succ]
    simp only [localStep, clock_mod t k small, off, ite_false]
    constructor
    · exact (prev q).1
    · unfold postHop
      rw [clock_mod t k small]
      rw [(prev q).2, physicalPorts_eq_window P c r t k small (fun p => (prev p).2) q]
      rfl
```

#### postHop_eq_window

One more actual local hop yields relay time k+1, including the final update that localStep will decode before resetting.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L208)

```lean
/-- Includes the last hop: this is the updated cache before localStep may
discard it. It is not the stored cache at the next macro boundary. -/
theorem postHop_eq_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat)
    (hk : k < windowLength n) (q : Fin n) :
    postHop c q (t * windowLength n + k)
        (physicalState P c r (t * windowLength n + k) q)
        (actualInbox P c r (t * windowLength n + k) q) =
      windowRun P c r t (k + 1) q := by
  unfold postHop
  rw [clock_mod t k hk, cache_within_window P c r hn t k hk q,
    physicalPorts_eq_window P c r t k hk (cache_within_window P c r hn t k hk) q]
  rfl
```

#### preReset

At the last physical round of window t, compute the post-hop cache before reset. It is distinct from the stored cache at (t+1)L.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L222)

```lean
def preReset (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t : Nat) (q : Fin n) :
    MultiplexedTransmission.LocalState n f M :=
  let rho := t * windowLength n + (windowLength n - 1)
  postHop c q rho (physicalState P c r rho q) (actualInbox P c r rho q)
```

#### preReset_eq_window

The pre-reset cache equals the existing multiplexed relay after all L hops. This connects the last physical inbox to the delivery proof.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L228)

```lean
theorem preReset_eq_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t : Nat) (q : Fin n) :
    preReset P c r t q = windowRun P c r t (windowLength n) q := by
  simpa only [preReset, last_hop hn] using
    postHop_eq_window P c r hn t _ (last_offset hn) q
```

#### boundary_base_step

At (t+1)L the base is exactly P.next at virtual time t applied to the old boundary base and the actual final decoded inbox.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L234)

```lean
theorem boundary_base_step (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t : Nat) (q : Fin n) :
    (physicalState P c r ((t + 1) * windowLength n) q).base =
      P.next q t (physicalState P c r (t * windowLength n) q).base
        (virtualInbox P q t (physicalState P c r (t * windowLength n) q).base
          (preReset P c r t q)) := by
  rw [next_boundary hn, physicalState_succ]
  simp only [localStep, clock_mod t _ (last_offset hn), last_hop hn, ite_true,
    clock_div hn t _ (last_offset hn)]
  change P.next q t _ (virtualInbox P q t _ (preReset P c r t q)) = _
  rw [base_within_window P c r hn t _ (last_offset hn) q]
```

#### cache_channel

The actual intermediate cache projects to PathTransmission.run with the same ordered projection of faulty physical packets.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L246)

```lean
/-- The actual local cache projects to the accepted single-channel execution,
with the same ordered bad-packet projection. -/
theorem cache_channel (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat)
    (hk : k < windowLength n) (s d : Fin n) (distinct : s ≠ d) (q : Fin n) :
    (physicalState P c r (t * windowLength n + k) q).cache s d =
      PathTransmission.run (c.channel s d)
        (MultiplexedTransmission.projectEnvironment (windowEnvironment r t) s d)
        (windowInput P c r t s d) k q := by
  rw [cache_within_window P c r hn t k hk q]
  exact congrFun (MultiplexedTransmission.run_project c (windowEnvironment r t)
    (windowInput P c r t) s d distinct k) q
```

#### remote_delivery

Valid internally disjoint routes and at most f faulty vertices give exact delivery between distinct honest endpoints, even when the source sends none.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L259)

```lean
/-- Good-to-good remote delivery, including an absent source message, is
derived from the supplied routes and the physical vertex fault budget. -/
theorem remote_delivery (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (s d : Fin n) (distinct : s ≠ d)
    (hs : r.good s = true) (hd : r.good d = true) :
    PathTransmission.decode f (preReset P c r t d s d) =
      P.send s d t (physicalState P c r (t * windowLength n) s).base := by
  rw [preReset_eq_window P c r hn t d]
  exact MultiplexedTransmission.reliable_transmission c (windowEnvironment r t)
    (windowInput P c r t) s d distinct (valid s d distinct) (disjoint s d distinct)
    hs hd budget (windowLength n) (Nat.le_refl _)
```

#### inducedRun

Keep inputs and the good mask. A faulty virtual sender’s transcript is the actual destination’s pre-reset decode. Local physical methods never read this replay.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L274)

```lean
/-- Analytical replay of the fixed, independently defined physical execution.
The transcript is virtual round, sender, receiver; its payload is the actual
destination's pre-reset decode. No executable method depends on this run. -/
def inducedRun (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) : Run n M where
  input := r.input
  good := r.good
  faultyWire t s d := PathTransmission.decode f (preReset P c r t d s d)
```

#### boundary_inbox

Use local self sends, proved good-to-good delivery, and the arbitrary induced faulty slots to identify every virtual inbox entry.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L292)

```lean
theorem boundary_inbox (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat)
    (bases : ∀ p, r.good p = true →
      (physicalState P c r (t * windowLength n) p).base = state P (inducedRun P c r) t p)
    (q : Fin n) (hq : r.good q = true) :
    virtualInbox P q t (physicalState P c r (t * windowLength n) q).base
        (preReset P c r t q) =
      inbox P (inducedRun P c r) t (state P (inducedRun P c r) t) q := by
  funext s
  by_cases self : s = q
  · subst s
    simp only [virtualInbox, ite_true, inbox_self, bases q hq]
  · cases hs : r.good s with
    | true =>
      rw [inbox_good P (inducedRun P c r) t _ q s hs]
      simp only [virtualInbox, self, ite_false]
      rw [remote_delivery P c valid disjoint r hn budget t s q self hs hq, bases s hs]
    | false =>
      rw [inbox_faulty P (inducedRun P c r) t _ q s self hs]
      simp only [virtualInbox, self, ite_false, inducedRun]
```

#### base_simulation

Induct on virtual time t to equate honest bases at physical boundary tL with the induced virtual run. Faulty ghost bases need not agree.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L316)

```lean
/-- Honest base-state simulation at every macro boundary. Only good bases
are identified: physical faulty ghosts may differ from virtual faulty ghosts. -/
theorem base_simulation (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    (physicalState P c r (t * windowLength n) q).base = state P (inducedRun P c r) t q := by
  induction t generalizing q with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ t ih =>
    rw [boundary_base_step P c r hn t q,
      boundary_inbox P c valid disjoint r hn budget t ih q hq,
      ih q hq, state_succ]
```

#### observation_boundary

At tL every honest observation equals its virtual observation at t. This includes zero and does not require decisions to persist.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L335)

```lean
/-- Exact observations at multiples, including zero. No persistence or
uniform deadline property is required of the original decide method. -/
theorem observation_boundary (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiled P c)) r (t * windowLength n) q =
      observe P (inducedRun P c r) t q := by
  change (if t * windowLength n % windowLength n = 0 then
    P.decide q (t * windowLength n / windowLength n)
      (physicalState P c r (t * windowLength n) q).base else none) = _
  simp only [Nat.mul_mod_left, ite_true, boundary_div hn t,
    base_simulation P c valid disjoint r hn budget t q hq, observe]
```

#### observation_between

Every physical boundary not divisible by L returns none, so unfinished virtual rounds cannot introduce new visible decisions.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L350)

```lean
theorem observation_between (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (rho : Nat) (q : Fin n)
    (off : rho % windowLength n ≠ 0) :
    observe (masked c.edge (compiled P c)) r rho q = none := by
  simp [observe, masked, compiled, off]
```

#### observation_correspondence

At a multiple of L use the virtual observation at rho/L; otherwise the observation is absent.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L356)

```lean
/-- At every physical time, the observation is either the quotient's virtual
observation (at a boundary) or absent (between boundaries). -/
theorem observation_correspondence (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (rho : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiled P c)) r rho q =
      if rho % windowLength n = 0 then observe P (inducedRun P c r) (rho / windowLength n) q
      else none := by
  by_cases h : rho % windowLength n = 0
  · simp only [h, ite_true]
    have time : rho / windowLength n * windowLength n = rho := by
      have := Nat.mod_add_div rho (windowLength n)
      simpa only [h, Nat.zero_add, Nat.mul_comm] using this
    have boundary := observation_boundary P c valid disjoint r hn budget
      (rho / windowLength n) q hq
    rw [time] at boundary
    exact boundary
  · simp only [h, ite_false]
    exact observation_between P c r rho q h
```

#### correct_transfer

Transfer per-observer eventual termination, honest-unanimity validity and agreement across arbitrary times. No common virtual deadline is assumed.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L378)

```lean
/-- Replay transfers all three properties, including eventual termination
without a common deadline and agreement across unrelated observation times. -/
theorem correct_transfer (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (correct : Correct P (inducedRun P c r)) :
    Correct (masked c.edge (compiled P c)) r := by
  have atBoundary := observation_boundary P c valid disjoint r hn budget
  have any := observation_correspondence P c valid disjoint r hn budget
  have decision (rho : Nat) (q : Fin n) (hq : r.good q = true) (value : Bool)
      (h : observe (masked c.edge (compiled P c)) r rho q = some value) :
      observe P (inducedRun P c r) (rho / windowLength n) q = some value := by
    rw [any rho q hq] at h
    split at h
    · exact h
    · contradiction
  constructor
  · intro q hq
    obtain ⟨t, value, h⟩ := correct.termination q hq
    exact ⟨t * windowLength n, value, (atBoundary t q hq).trans h⟩
  · intro value unanimous q hq rho result h
    exact correct.validity value unanimous q hq _ result (decision rho q hq result h)
  · intro p q hp hq rho sigma a b ha hb
    exact correct.agreement p q hp hq _ _ a b
      (decision rho p hp a ha) (decision sigma q hq b hb)
```

#### solvesOn

For n≥2, supplied valid internally disjoint routes compile any Solves P f into SolvesOn c.edge (compiled P c) f. Only payload equality is decidable; state equality and path-list injectivity are not required.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L405)

```lean
/-- General correctness transfer from complete networks to the actual masked
topology. Raw routes need only distinct-pair validity and internal disjointness;
neither path injectivity nor a reliable-channel oracle is a premise. -/
theorem solvesOn (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (solves : Solves P f) : SolvesOn c.edge (compiled P c) f := by
  intro r budget
  apply correct_transfer P c valid disjoint r hn budget
  exact solves (inducedRun P c r) (by simpa using budget)
```

#### DecidesBy

Every honest observer has some decision at a time at most R. Observers may choose different times and the decision may later disappear.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L416)

```lean
/-- A per-observer virtual decision deadline, without requiring persistence. -/
def DecidesBy (P : Protocol n S M) (r : Run n M) (R : Nat) : Prop :=
  ∀ q, r.good q = true → ∃ t, t ≤ R ∧ ∃ value, observe P r t q = some value
```

#### deadline_dilation

A virtual deadline R becomes physical deadline R(n−1) under the same route and fault premises.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L420)

```lean
theorem deadline_dilation (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (R : Nat) (deadline : DecidesBy P (inducedRun P c r) R) :
    DecidesBy (masked c.edge (compiled P c)) r (R * windowLength n) := by
  intro q hq
  obtain ⟨t, ht, value, hv⟩ := deadline q hq
  refine ⟨t * windowLength n, Nat.mul_le_mul_right _ ht, value, ?_⟩
  rw [observation_boundary P c valid disjoint r hn budget t q hq]
  exact hv
```

#### deadline_dilation_all

If every virtual execution within the fault budget decides by R, every compiled physical execution within that budget decides by R(n−1).

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L432)

```lean
/-- Uniform virtual deadlines transfer to every physical run within budget. -/
theorem deadline_dilation_all (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c) (hn : 2 ≤ n)
    (R : Nat) (deadline : ∀ r : Run n M, faultCount r ≤ f → DecidesBy P r R) :
    ∀ r : Run n (List (Packet M)), faultCount r ≤ f →
      DecidesBy (masked c.edge (compiled P c)) r (R * windowLength n) := by
  intro r budget
  exact deadline_dilation P c valid disjoint r hn budget R
    (deadline (inducedRun P c r) (by simpa using budget))
```

<a id="network-consensus"></a>

## §6.5 · Concrete graph consensus · When does a graph admit Byzantine agreement?

Local whole-packet EIG supplies the protocol needed by the compiler. For K4 with f=1, one virtual round takes L=3 physical rounds. D is the fixed depth-two decision in the induced virtual execution; later macro boundaries expose the same value.

| Physical boundary | Virtual boundary | Resolution depth | Observation |
| --- | --- | --- | --- |
| 0 | 0 | — | none |
| 3 | 1 | — | none |
| 6 | 2 | 2 | D |
| 7 | — | — | none |
| 9 | 3 | 2 | D |

The physical compiler suppresses intermediate observations, including boundary 7. Virtual persistence does not mean a decision is exposed at every physical boundary. Deeper tree updates may continue; no finite lifetime traffic bound is claimed.

#### eigInit

The empty label stores this process’s Boolean input; every other slot starts absent.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L22)

```lean
def eigInit (_q : Fin n) (bit : Bool) : Tree n :=
  fun label => if label = [] then some bit else none
```

#### eigNext

At time t only distinct-name labels of length t+1 change. The last sender identifies the inbox port; self copies the local parent. Whole-packet validation handles remote data. The transition reads no fault mask.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L25)

```lean
/-- Only the newly admissible level changes. Self is a local parent copy;
remote reports are parsed as whole packets from the actual authenticated port.
Neither this rule nor send/decide has access to a good mask or a global state. -/
def eigNext (q : Fin n) (t : Nat) (oldTree : Tree n)
    (received : Fin n → Option (Message n)) : Tree n := fun label =>
  if label.length = t + 1 ∧ label.Nodup then
    match label.getLast? with
    | none => none
    | some p => if p = q then oldTree label.dropLast
      else wholeLookup t p (received p) label.dropLast
  else oldTree label
```

#### eigProtocol

Broadcast honestBundle from the old local tree. Starting at f+1, resolve the current tree at the fixed depth f+1 using the same global default. The finite message has decidable equality; the function-valued state need not.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L37)

```lean
/-- The interface permits recipient-dependent sends; EIG itself broadcasts
one finite packet. Resolution always uses depth f+1 and the same default d. -/
def eigProtocol (d : Bool) (f : Nat) : Protocol n (Tree n) (Message n) where
  init := eigInit
  send p _q t oldTree := some (honestBundle t p oldTree)
  next := eigNext
  decide _q t tree := if f + 1 ≤ t then
    some (resolve (fun label => (tree label).getD d) d (f + 1) []) else none
```

#### wholeWire

Run.faultyWire takes time, sender, receiver; wholeHistory takes time, receiver, sender. This reversal is analytical replay, never extra input to a node.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L46)

```lean
/-- wholeHistory orders receiver before sender; Run orders sender before
receiver. This is analytical replay of the actual transcript. -/
def wholeWire (r : Run n (Message n)) : Nat → Fin n → Fin n → Option (Message n) :=
  fun t receiver sender => r.faultyWire t sender receiver
```

#### state_eq_wholeHistory

Induction on actual protocol rounds proves equality at every label of every honest observer. No delivery or fault-budget premise is needed. Faulty ghost trees are excluded.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L51)

```lean
/-- Operational correspondence at every label, without any budget or delivery
premise. Faulty ghost trees are deliberately outside this statement. -/
theorem state_eq_wholeHistory (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (q : Fin n) (hq : r.good q = true) (label : List (Fin n)) :
    state (eigProtocol d f) r t q label =
      wholeHistory r.input r.good (wholeWire r) t q label := by
  induction t generalizing q label with
  | zero => rfl
  | succ t ih =>
    change eigNext q t (state (eigProtocol d f) r t q)
      (inbox (eigProtocol d f) r t (state (eigProtocol d f) r t) q) label = _
    unfold eigNext wholeHistory
    split
    · cases last : label.getLast? with
      | none => rfl
      | some p =>
        by_cases self : p = q
        · subst p
          simpa [hq] using ih q hq label.dropLast
        · cases good : r.good p with
          | false => simp [self, good, inbox, wholeWire]
          | true =>
            have tree := funext (ih p good)
            simp only [inbox, self, good, Bool.true_and, beq_iff_eq, ↓reduceIte]
            exact congrArg (fun a : Tree n =>
              wholeLookup t p (some (honestBundle t p a)) label.dropLast) tree
    · exact ih q hq label
```

#### eigNext_prefix

A label of length at most t cannot be a fresh length-t+1 label, so this local transition preserves it.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L79)

```lean
/-- Already-written labels are retained, for every local tree and inbox. -/
theorem eigNext_prefix (q : Fin n) (t : Nat) (tree : Tree n)
    (received : Fin n → Option (Message n)) (label : List (Fin n))
    (short : label.length ≤ t) : eigNext q t tree received label = tree label := by
  have inactive : ¬ (label.length = t + 1 ∧ label.Nodup) := by omega
  simp only [eigNext, inactive, ite_false]
```

#### state_prefix_stable

For t≥R, slots of depth at most R equal their values at R. This follows from the local update rule and holds even at faulty ghost states.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L86)

```lean
/-- Prefix stability is a property of the actual transition, even at ghosts.
It does not assume agreement, wholeHistory equality, or a fault budget. -/
theorem state_prefix_stable (d : Bool) (f : Nat) (r : Run n (Message n))
    (R t : Nat) (late : R ≤ t) (q : Fin n) (label : List (Fin n))
    (short : label.length ≤ R) :
    state (eigProtocol d f) r t q label = state (eigProtocol d f) r R q label := by
  induction t, late using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [state_succ]
    change eigNext q t _ _ label = _
    rw [eigNext_prefix q t _ _ label (Nat.le_trans short ht)]
    exact ih
```

#### resolve_prefix_congr

Resolution at a path with remaining height h depends only on slots of depth at most path.length+h. Equal prefixes therefore yield equal resolved values.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L100)

```lean
/-- Resolution of height h at path uses only labels of length at most
path.length+h. This lemma needs no admissibility assumption on the path. -/
theorem resolve_prefix_congr (a b : List (Fin n) → Bool) (d : Bool) (R h : Nat)
    (same : ∀ label, label.length ≤ R → a label = b label)
    (path : List (Fin n)) (bound : path.length + h ≤ R) :
    resolve a d h path = resolve b d h path := by
  induction h generalizing path with
  | zero => exact same path (by simpa using bound)
  | succ h ih =>
    simp only [resolve]
    apply congrArg (fun values => vote path values d)
    funext p
    apply ih
    simp only [List.length_append, List.length_singleton]
    omega
```

#### resolve_eq_deadline

Combine prefix stability with fixed-depth resolution. Later deeper updates cannot change the depth-f+1 result.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L116)

```lean
/-- Later irrelevant levels cannot change the fixed-depth decision. -/
theorem resolve_eq_deadline (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (late : f + 1 ≤ t) (q : Fin n) :
    resolve (fun label => (state (eigProtocol d f) r t q label).getD d) d (f + 1) [] =
      resolve (fun label => (state (eigProtocol d f) r (f + 1) q label).getD d)
        d (f + 1) [] := by
  apply resolve_prefix_congr _ _ d (f + 1) (f + 1) _ [] (by simp)
  intro label short
  rw [state_prefix_stable d f r (f + 1) t late q label short]
```

#### observe_eq_wholeObserve

At every honest observer the actual decision equals wholeObserve, before and after the deadline. This joins the operational correspondence with prefix stability.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L126)

```lean
/-- Exact persistent observation, at every virtual boundary. -/
theorem observe_eq_wholeObserve (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (eigProtocol d f) r t q =
      wholeObserve d f t r.input r.good (wholeWire r) q := by
  change (if f + 1 ≤ t then some (resolve _ d (f + 1) []) else none) = _
  by_cases late : f + 1 ≤ t
  · simp only [late, ite_true]
    rw [resolve_eq_deadline d f r t late q]
    have tree := funext (state_eq_wholeHistory d f r (f + 1) q hq)
    simp only [wholeObserve, late, ite_true, wholeDecision, tree]
  · simp only [late, ite_false, wholeObserve]
```

#### faultCount_eq_wholeBudget

The run’s Boolean-mask count is exactly the filtered-list count used by the whole-packet agreement theorem.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L139)

```lean
/-- The count used by whole_agreement is exactly Run.faultCount. -/
theorem faultCount_eq_wholeBudget (r : Run n (Message n)) :
    faultCount r = ((List.finRange n).filter fun p => !(r.good p)).length :=
  List.countP_eq_length_filter
```

#### observe_persistent

Every honest observation at times at least f+1 is the same fixed whole-packet decision. The physical compiler only exposes it at macro boundaries.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L156)

```lean
theorem observe_persistent (d : Bool) (f : Nat) (r : Run n (Message n))
    (t u : Nat) (ht : f + 1 ≤ t) (hu : f + 1 ≤ u)
    (q : Fin n) (hq : r.good q = true) :
    observe (eigProtocol d f) r t q = observe (eigProtocol d f) r u q := by
  rw [observe_after d f r t ht q hq, observe_after d f r u hu q hq]
```

#### observed_value

Any observed Boolean equals the fixed whole-packet decision, regardless of its observation time.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L162)

```lean
/-- A decision, whenever observed, is the fixed whole-packet decision. -/
theorem observed_value (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (q : Fin n) (hq : r.good q = true) (value : Bool)
    (observed : observe (eigProtocol d f) r t q = some value) :
    value = wholeDecision d f r.input r.good (wholeWire r) q := by
  rw [observe_eq_wholeObserve d f r t q hq] at observed
  unfold wholeObserve at observed
  split at observed
  · exact (Option.some.inj observed).symm
  · contradiction
```

#### eig_deadline

The concrete protocol has an observation at f+1. Termination alone needs no population bound; agreement and validity need n>3f and the fault budget.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L173)

```lean
/-- Uniform deadline f+1, independently of a fault budget. -/
theorem eig_deadline (d : Bool) (f : Nat) (r : Run n (Message n)) :
    NetworkSimulation.DecidesBy (eigProtocol d f) r (f + 1) := by
  intro q hq
  exact ⟨f + 1, Nat.le_refl _, wholeDecision d f r.input r.good (wholeWire r) q,
    observe_after d f r (f + 1) (Nat.le_refl _) q hq⟩
```

#### eig_solves

For n>3f, transfer whole_agreement and whole_unanimity through actual observations. The result includes eventual termination, honest-unanimity validity and agreement at different times.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L180)

```lean
/-- Complete-network binary agreement, including agreement between different
observation times and honest-unanimity validity at every actual decision. -/
theorem eig_solves (d : Bool) (f : Nat) (size : 3 * f < n) :
    Solves (eigProtocol (n := n) d f) f := by
  intro r budget
  have wholeBudget : ((List.finRange n).filter fun p => !(r.good p)).length ≤ f := by
    rwa [← faultCount_eq_wholeBudget r]
  constructor
  · intro q hq
    exact ⟨f + 1, wholeDecision d f r.input r.good (wholeWire r) q,
      observe_after d f r (f + 1) (Nat.le_refl _) q hq⟩
  · intro value unanimous q hq t result observed
    rw [observed_value d f r t q hq result observed]
    exact whole_unanimity d f r.input r.good (wholeWire r) size wholeBudget
      value unanimous q hq
  · intro p q hp hq t u a b ha hb
    rw [observed_value d f r t p hp a ha, observed_value d f r u q hq b hb]
    exact whole_agreement d f r.input r.good (wholeWire r) size wholeBudget p q hp hq
```

#### compiledEIG

Instantiate the executable compiler with the concrete finite-list EIG message. The caller supplies actual paths; no route search or reliable-delivery oracle occurs in local methods.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L202)

```lean
/-- Executable graph algorithm with supplied raw finite routes. Its correctness
requires validity and internal disjointness only for distinct ordered pairs.
The compiler's payload equality instance is the finite-list Boolean instance. -/
def compiledEIG (d : Bool) (c : MultiplexedTransmission.Config n f) :
    Protocol n (PhysicalState n f) (PhysicalMessage n) :=
  NetworkSimulation.compiled (eigProtocol d f) c
```

#### compiledEIG_solvesOn

Valid internally disjoint routes for every distinct ordered pair, n≥2 and n>3f suffice for SolvesOn. Honest delivery is derived by the compiler.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L209)

```lean
theorem compiledEIG_solvesOn (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (size : 3 * f < n) : SolvesOn c.edge (compiledEIG d c) f :=
  NetworkSimulation.solvesOn (eigProtocol d f) c valid disjoint hn (eig_solves d f size)
```

#### compiledEIG_observe_boundary

At physical t(n−1), the honest observation equals wholeObserve in the compiler’s actual induced virtual transcript. It is not a separately supplied ideal run.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L215)

```lean
/-- Physical observations at every macro boundary are the persistent EIG
observations of the compiler's induced virtual transcript. -/
theorem compiledEIG_observe_boundary (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (PhysicalMessage n)) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiledEIG d c)) r (t * (n - 1)) q =
      let v := NetworkSimulation.inducedRun (eigProtocol d f) c r
      wholeObserve d f t v.input v.good (wholeWire v) q := by
  exact (NetworkSimulation.observation_boundary (eigProtocol d f) c valid disjoint
    r hn budget t q hq).trans (observe_eq_wholeObserve d f _ t q hq)
```

#### compiledEIG_at_deadline

There is an actual honest decision at (f+1)(n−1), obtained from the macro-boundary observation theorem.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L228)

```lean
/-- An actual decision at exactly (f+1)(n-1), stronger than DecidesBy. -/
theorem compiledEIG_at_deadline (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (PhysicalMessage n)) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiledEIG d c)) r ((f + 1) * (n - 1)) q =
      let v := NetworkSimulation.inducedRun (eigProtocol d f) c r
      some (wholeDecision d f v.input v.good (wholeWire v) q) := by
  rw [compiledEIG_observe_boundary d c valid disjoint r hn budget (f + 1) q hq]
  simp only [wholeObserve, Nat.le_refl, ite_true]
```

#### compiledEIG_deadline

The generic compiler sends the virtual deadline f+1 to physical (f+1)(n−1). It is a round deadline, not a lifetime traffic bound.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L240)

```lean
theorem compiledEIG_deadline (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (r : Run n (PhysicalMessage n)) (budget : faultCount r ≤ f) :
    NetworkSimulation.DecidesBy (masked c.edge (compiledEIG d c)) r
      ((f + 1) * (n - 1)) :=
  NetworkSimulation.deadline_dilation (eigProtocol d f) c valid disjoint r hn budget
    (f + 1) (eig_deadline d f _)
```

#### certificatesConfig

Use each supplied distinct-pair certificate’s routes; set inert diagonal routes to singletons. This assembly is executable.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L249)

```lean
/-- Executable assembly of supplied pair certificates. Diagonal raw routes
are harmless singletons: they are neither certified nor used as remote channels. -/
def certificatesConfig (E : Adjacency n)
    (certs : ∀ s d, s ≠ d → VertexConnectivity.Certificate E f s d) :
    MultiplexedTransmission.Config n f where
  edge := E
  paths s d i := if distinct : s = d then [s] else (certs s d distinct).config.paths i
```

#### certificatesConfig_channel

For distinct endpoints the assembled channel is exactly its certificate’s original configuration, including endpoints and edge relation.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L257)

```lean
theorem certificatesConfig_channel (E : Adjacency n)
    (certs : ∀ s d, s ≠ d → VertexConnectivity.Certificate E f s d)
    (s d : Fin n) (distinct : s ≠ d) :
    (certificatesConfig E certs).channel s d = (certs s d distinct).config := by
  simp only [MultiplexedTransmission.Config.channel, certificatesConfig, dite_eq_right distinct]
  have hs := (certs s d distinct).source_eq
  have hd := (certs s d distinct).destination_eq
  have he := (certs s d distinct).edge_eq
  generalize hc : (certs s d distinct).config = c at hs hd he ⊢
  cases c with
  | mk source destination edge paths =>
    cases hs
    cases hd
    cases he
    rfl
```

#### graphConfig

Menger selects certificates from the symmetric graph and RobustConnectivity E (2f), before inputs or faulty traffic are chosen. This existence construction is noncomputable.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L287)

```lean
/-- Graph existence layer only: Menger chooses each distinct-pair certificate.
The executable definitions above require no noncomputable choice of route data. -/
noncomputable def graphConfig (E : Adjacency n) (symmetric : Symmetric E)
    (f : Nat) (robust : RobustConnectivity E (2 * f)) :
    MultiplexedTransmission.Config n f :=
  certificatesConfig E (fun s d distinct =>
    VertexConnectivity.certificate E symmetric f robust s d distinct)
```

#### graphEIG

Compose the noncomputably chosen routes with executable compiledEIG. The witness proves existence; it is not an executable route finder.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L313)

```lean
/-- A noncomputably selected protocol witness, not an executable route finder.
Given its explicit routes, the underlying compiledEIG algorithm is executable. -/
noncomputable def graphEIG (d : Bool) (E : Adjacency n) (symmetric : Symmetric E)
    (f : Nat) (robust : RobustConnectivity E (2 * f)) :
    Protocol n (PhysicalState n f) (PhysicalMessage n) :=
  compiledEIG d (graphConfig E symmetric f robust)
```

#### graphEIG_solvesOn

A symmetric graph with n≥2, n>3f and RobustConnectivity E (2f) has a concrete binary Byzantine agreement witness.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L320)

```lean
theorem graphEIG_solvesOn (d : Bool) (E : Adjacency n) (symmetric : Symmetric E)
    (hn : 2 ≤ n) (size : 3 * f < n) (robust : RobustConnectivity E (2 * f)) :
    SolvesOn E (graphEIG d E symmetric f robust) f :=
  compiledEIG_solvesOn d (graphConfig E symmetric f robust)
    (graphConfig_valid E symmetric robust) (graphConfig_disjoint E symmetric robust) hn size
```

#### graphEIG_deadline

For each budget-admissible execution the chosen graph protocol decides by (f+1)(n−1). Correctness additionally uses the population bound.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L326)

```lean
theorem graphEIG_deadline (d : Bool) (E : Adjacency n) (symmetric : Symmetric E)
    (hn : 2 ≤ n) (robust : RobustConnectivity E (2 * f))
    (r : Run n (PhysicalMessage n)) (budget : faultCount r ≤ f) :
    NetworkSimulation.DecidesBy (masked E (graphEIG d E symmetric f robust)) r
      ((f + 1) * (n - 1)) :=
  compiledEIG_deadline d (graphConfig E symmetric f robust)
    (graphConfig_valid E symmetric robust) (graphConfig_disjoint E symmetric robust) hn r budget
```

#### exists_protocol_iff

For n≥2 and symmetric Boolean adjacency, a Type-level state/message/protocol witness satisfying SolvesOn exists iff n>3f and RobustConnectivity E (2f). Necessity has no decidable-equality premise. Empty and singleton populations are excluded.

[Lean source](../DistributedAlgorithms/NetworkConsensus.lean#L334)

```lean
/-- Exact Type-level existential characterization for n≥2 and symmetric
Boolean adjacency. Necessity has no equality premise on either witness type.
Sufficiency uses our finite Boolean packet's DecidableEq instance. This theorem
ranges over Type 0, and makes no n=0/1 claim (see singleton_solvesOn and
singleton_not_robust). It closes only this graph-solvability theorem slice. -/
theorem exists_protocol_iff (E : Adjacency n) (symmetric : Symmetric E) (hn : 2 ≤ n) :
    (Exists (fun S : Type => Exists (fun M : Type =>
      Exists (fun P : ByzantineLower.Protocol n S M => ByzantineConnectivity.SolvesOn E P f))))
      ↔ 3 * f < n ∧ ByzantineConnectivity.RobustConnectivity E (2 * f) := by
  constructor
  · rintro ⟨S, M, P, solves⟩
    exact necessary_conditions E P symmetric hn solves
  · rintro ⟨size, robust⟩
    exact ⟨PhysicalState n f, PhysicalMessage n, graphEIG false E symmetric f robust,
      graphEIG_solvesOn false E symmetric hn size robust⟩
```

<a id="weak-validity-boundary"></a>

## §6.6 · Weak validity · Can an honest process decide false when both inputs are true?

Only process 0 is honest. Both inputs are true. Process 1 omits its packet. Follow the state of each process across the first round.

| Boundary | Process 0 (honest) | Process 1 (ghost state) | Cumulative honest sends |
| --- | --- | --- | --- |
| 0 | none | none | 0 |
| 1 | false | true | 1 |
| 2 | false | true | 1 |

The model also evaluates a local state for the faulty identity. Its stored true comes from process 0’s delivered packet. Agreement compares only honest observers. Later faulty traffic cannot change either stored value.

#### WeakCorrect

In a fault-free run with unanimous inputs, every honest decision must equal that input. Termination and cross-time agreement concern every run.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L12)

```lean
/-- Every good process eventually decides, and good decisions agree across
observation times. Unanimity constrains decisions only in a failure-free run. -/
structure WeakCorrect (P : Protocol n S M) (r : Run n M) : Prop where
  termination : ∀ p, r.good p = true → ∃ t value, observe P r t p = some value
  validity : ∀ value, (∀ p, r.good p = true) → (∀ p, r.input p = value) →
    ∀ p, r.good p = true → ∀ t decision, observe P r t p = some decision → decision = value
  agreement : ∀ p q, r.good p = true → r.good q = true →
    ∀ t₁ t₂ v₁ v₂, observe P r t₁ p = some v₁ → observe P r t₂ q = some v₂ → v₁ = v₂
```

#### WeakSolves

One protocol must work for every input, static mask and faulty transcript within the budget.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L21)

```lean
def WeakSolves (P : Protocol n S M) (f : Nat) : Prop :=
  ∀ r : Run n M, faultCount r ≤ f → WeakCorrect P r
```

#### correct_to_weak

In a fault-free unanimous run, the honest inputs are unanimous as well. The strong validity proof therefore supplies the required decision value.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L24)

```lean
theorem correct_to_weak {P : Protocol n S M} {r : Run n M} (h : Correct P r) :
    WeakCorrect P r where
  termination := h.termination
  validity v _ inputs := h.validity v (fun p _ => inputs p)
  agreement := h.agreement
```

#### solves_to_weak

Apply the implication to each admissible run of the same protocol.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L30)

```lean
theorem solves_to_weak {P : Protocol n S M} (h : Solves P f) : WeakSolves P f :=
  fun r budget => correct_to_weak (h r budget)
```

#### eig_weak_solves

The existing EIG protocol satisfies weak agreement whenever 3f<n. This gives a sufficient population bound.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L33)

```lean
theorem eig_weak_solves (d : Bool) (f : Nat) (size : 3 * f < n) :
    WeakSolves (NetworkConsensus.eigProtocol (n := n) d f) f :=
  solves_to_weak (NetworkConsensus.eig_solves d f size)
```

#### graphEIG_weak_solves

Apply the same implication to graph EIG with symmetric adjacency, n≥2, 3f<n and RobustConnectivity E (2f). The graph masks its actual ports.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L38)

```lean
theorem graphEIG_weak_solves (d : Bool) (E : Adjacency n) (sym : Symmetric E)
    (hn : 2 ≤ n) (size : 3 * f < n) (robust : RobustConnectivity E (2 * f)) :
    WeakSolves (masked E (graphEIG d E sym f robust)) f :=
  solves_to_weak (graphEIG_solvesOn d E sym hn size robust)
```

#### twoProtocol

Round zero sends only to the other identity. The first update stores the conjunction, treating a missing peer packet as false. Later updates preserve both local fields.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L45)

```lean
/-- Exchange own inputs once. An omitted peer message contributes false to
the conjunction. The stored option is observable at every later boundary. -/
def twoProtocol : Protocol 2 (Bool × Option Bool) Bool where
  init _ bit := (bit, none)
  send p q t old := match t with
    | 0 => if p = q then none else some old.1
    | _ + 1 => none
  next p t old received := match t with
    | 0 => (old.1, some (old.1 && (received (peer p)).getD false))
    | _ + 1 => old
  decide _ _ old := old.2
```

#### two_state_one

The first state contains the original input and a stored decision. The peer slot is indexed first by receiver and then by sender in the inbox expression.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L60)

```lean
/-- The full first update uses the peer slot of this receiver's actual inbox.
It also describes the ghost state of a faulty receiver. -/
theorem two_state_one (r : Run 2 Bool) (p : Fin 2) :
    state twoProtocol r 1 p = (r.input p,
      some (r.input p && (inbox twoProtocol r 0 (state twoProtocol r 0) p (peer p)).getD false)) :=
  rfl
```

#### two_state_persist

Induction from boundary one shows why even arbitrary later packets cannot change a stored decision.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L67)

```lean
theorem two_state_persist (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    state twoProtocol r (t + 1) p = state twoProtocol r 1 p := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih
```

#### firstValue

An honest peer sends its own bit. For a faulty sender use the transcript entry directed to this observer. This expression describes the run from outside the protocol.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L73)

```lean
/-- The data determining a receiver's decision, after resolving the first
peer port against the static sender mask. -/
def firstValue (r : Run 2 Bool) (p : Fin 2) : Bool :=
  r.input p && (if r.good (peer p) then r.input (peer p) else (r.faultyWire 0 (peer p) p).getD false)
```

#### two_state_succ

At each positive boundary, both honest states and the model’s faulty ghost states have their own input and the value determined by the first delivery.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L78)

```lean
theorem two_state_succ (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    state twoProtocol r (t + 1) p = (r.input p, some (firstValue r p)) := by
  have remote : ∀ q : Fin 2, peer q ≠ q := by decide
  rw [two_state_persist, two_state_one]
  cases good : r.good (peer p) <;> simp [inbox, remote p, good, twoProtocol, firstValue]
```

#### two_observe_zero

At boundary zero, every decision slot is empty.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L84)

```lean
theorem two_observe_zero (r : Run 2 Bool) (p : Fin 2) : observe twoProtocol r 0 p = none := rfl
```

#### two_observe_succ

The observer reads the stored option from its current local state. Every positive boundary therefore exposes the same first value.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L86)

```lean
theorem two_observe_succ (r : Run 2 Bool) (t : Nat) (p : Fin 2) :
    observe twoProtocol r (t + 1) p = some (firstValue r p) := by
  unfold observe
  rw [two_state_succ]
  rfl
```

#### two_observe_all_good

With both processes honest, either receiver computes input 0 AND input 1. This also covers mixed inputs.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L92)

```lean
theorem two_observe_all_good (r : Run 2 Bool) (good : ∀ p, r.good p = true) (t : Nat) (p : Fin 2) :
    observe twoProtocol r (t + 1) p = some (r.input 0 && r.input 1) := by
  rw [two_observe_succ]
  have names : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
  rcases names p with rfl | rfl <;> simp [firstValue, good, peer, Bool.and_comm]
```

#### two_correct

An observer keeps its value. Two distinct honest observers must be each other’s peers, so their conjunctions agree by commutativity. Both decide by boundary one.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L104)

```lean
theorem two_correct (r : Run 2 Bool) : WeakCorrect twoProtocol r := by
  constructor
  · intro p _
    exact ⟨1, firstValue r p, two_observe_succ r 0 p⟩
  · intro v good inputs p _ t d seen
    rw [observed_value r p t d seen]
    simp [firstValue, good, inputs]
  · intro p q hp hq t u a b ha hb
    rw [observed_value r p t a ha, observed_value r q u b hb]
    by_cases same : p = q
    · rw [same]
    · have other : ∀ i j : Fin 2, i ≠ j → peer i = j := by decide
      simp [firstValue, other p q same, other q p (Ne.symm same), hp, hq, Bool.and_comm]
```

#### two_solves

The per-run proof handles all four masks and arbitrary transcripts. Any budget simply selects a subset of those runs.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L118)

```lean
theorem two_solves (f : Nat) : WeakSolves twoProtocol f := fun r _ => two_correct r
```

#### oneBad

Both inputs are true. Only process 0 is honest, and the faulty sender’s transcript always omits.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L120)

```lean
/-- Both inputs are true. Process 1 omits its packet to the sole good process 0. -/
def oneBad : Run 2 Bool where
  input _ := true
  good p := p == 0
  faultyWire _ _ _ := none
```

#### oneBad_decisions

Process 0 receives nothing and decides false. The faulty identity’s modeled state receives true from process 0 and stores true.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L128)

```lean
theorem oneBad_decisions (t : Nat) : observe twoProtocol oneBad (t + 1) 0 = some false ∧
    observe twoProtocol oneBad (t + 1) 1 = some true := by
  rw [two_observe_succ, two_observe_succ]
  decide
```

#### not_strong

The only honest input is true. Strong validity would force process 0 to decide true, contradicting its actual false decision.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L133)

```lean
theorem not_strong : ¬ Correct twoProtocol oneBad := by
  intro strong
  exact Bool.false_ne_true (strong.validity true (fun _ _ => rfl) 0 rfl 1 false (oneBad_decisions 0).1)
```

#### honestSendsInRound

Enumerate distinct sender/receiver ports. Count a good sender’s nonempty output, including some false. Faulty transcript entries contribute nothing to this measure.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L137)

```lean
/-- Enumerate nonempty outgoing peer ports of good senders in their actual
local states at the start of sending round `t`. -/
def honestSendsInRound (r : Run 2 Bool) (t : Nat) : Nat :=
  ((List.finRange 2).map fun p =>
    if r.good p then (List.finRange 2).countP fun q =>
      p != q && (twoProtocol.send p q t (state twoProtocol r t p)).isSome
    else 0).sum
```

#### cumulativeHonestSends

At boundary t the total includes sending rounds 0 through t−1. At boundary zero the sum is empty.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L145)

```lean
/-- Total honest emissions in the sending rounds before a boundary. -/
def cumulativeHonestSends (r : Run 2 Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => cumulativeHonestSends r t + honestSendsInRound r t
```

#### two_honest_sends_first

Each good sender has exactly one other identity to send to in round zero.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L150)

```lean
theorem two_honest_sends_first (r : Run 2 Bool) :
    honestSendsInRound r 0 = (List.finRange 2).countP r.good := by
  rw [honestSendsInRound, show List.finRange 2 = [0, 1] from rfl]
  change (if r.good 0 then 1 else 0) + ((if r.good 1 then 1 else 0) + 0) = _
  cases h₀ : r.good 0 <;> cases h₁ : r.good 1 <;> simp [h₀, h₁]
```

#### two_honest_sends_later

All later send calls return none, whatever the stored bit or fault mask.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L156)

```lean
theorem two_honest_sends_later (r : Run 2 Bool) (t : Nat) :
    honestSendsInRound r (t + 1) = 0 := by
  rw [honestSendsInRound, show List.finRange 2 = [0, 1] from rfl]
  change (if r.good 0 then 0 else 0) + ((if r.good 1 then 0 else 0) + 0) = 0
  simp
```

#### two_cumulative_honest_sends

The first-round count persists because every subsequent round contributes zero. Two, one or zero honest processes send a cumulative total of two, one or zero packets respectively.

[Lean source](../DistributedAlgorithms/WeakByzantine.lean#L164)

```lean
theorem two_cumulative_honest_sends (r : Run 2 Bool) (t : Nat) :
    cumulativeHonestSends r (t + 1) = (List.finRange 2).countP r.good := by
  induction t with
  | zero => exact (Nat.zero_add _).trans (two_honest_sends_first r)
  | succ t ih => rw [cumulativeHonestSends, two_honest_sends_later, Nat.add_zero, ih]
```

<a id="weak-three-process-bound"></a>

## §6.6 · Three processes, one fault · How can two neighbors see an ordinary three-process execution?

Take the edge from copy 5 to copy 0 on a six-copy ring. Their identities are 2 and 0. Identity 1 can reproduce the packets from copy 4 into copy 5 and from copy 1 into copy 0. Here a deterministic arithmetic protocol exposes both honest states and decisions at the wraparound edge.

| Boundary | State of 2 | State of 0 | Decision of 2 | Decision of 0 |
| --- | --- | --- | --- | --- |
| 0 | 5 | 0 | — | — |
| 1 | 14 | 0 | — | false |
| 2 | 14 | 12 | false | — |

A dash marks an absent decision at that boundary. In each column the ring and the corresponding triangle produce the same state. Process 0 decides at boundary 1 and process 2 at boundary 2. The general proof sizes its ring from the two uniform decision times.

#### cycleInbox

The receiver uses its own copy for the self port and one of its two neighbors for each other sender identity. Each send sees the nominal receiver and current round.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L71)

```lean
def cycleInbox (P : Protocol 3 S M) (t : Nat) (s : Int → S) (x : Int) (p : Fin 3) : Option M :=
  P.send p (role x) t (s (neighbor x p))
```

#### cycleState

Initialize each copy with its own bit. At every step its protocol reads the previous local state and the three sender slots.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L74)

```lean
def cycleState (P : Protocol 3 S M) (a : Int → Bool) : Nat → Int → S
  | 0, x => P.init (role x) (a x)
  | t+1, x => P.next (role x) t (cycleState P a t x) (cycleInbox P t (cycleState P a t) x)
```

#### state_locality

If two input patterns agree from x−t through x+t inclusive, the entire state at x agrees after t rounds. Each update adds at most the two outer neighbors to the interval.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L81)

```lean
/-- The full state at boundary t depends only on the closed input interval of radius t. -/
theorem state_locality (P : Protocol 3 S M) (a b : Int → Bool) (t : Nat) (x : Int)
    (h : ∀ y, x - t ≤ y → y ≤ x + t → a y = b y) :
    cycleState P a t x = cycleState P b t x := by
  induction t generalizing x with
  | zero => simp [cycleState, h x (by omega) (by omega)]
  | succ t ih =>
    have around (z : Int) (lo : x-1 ≤ z) (hi : z ≤ x+1) :
        cycleState P a t z = cycleState P b t z :=
      ih z fun y hy hy' => h y (by omega) (by omega)
    simp only [cycleState]
    rw [around x (by omega) (by omega)]
    congr 1
    funext p
    unfold cycleInbox
    rw [around _ (neighbor_bounds x p).1 (neighbor_bounds x p).2]
```

#### ring_state_periodic

Shifting by the full period preserves roles, inputs and sender slots. Induction makes the two copies’ states equal at every boundary.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L115)

```lean
theorem ring_state_periodic (P : Protocol 3 S M) (k t : Nat) (x : Int) :
    cycleState P (ringInput k) t (x+6*k) = cycleState P (ringInput k) t x := by
  induction t generalizing x with
  | zero => simp only [cycleState, role_periodic, ring_input_periodic]
  | succ t ih =>
    simp only [cycleState, role_periodic, ih]
    congr 1
    funext p
    simp only [cycleInbox, role_periodic, neighbor_periodic, ih]
```

#### uniform_state_of_ball

When the radius-t interval has a common bit, its center has the same state as the corresponding identity after t rounds in the all-honest run with that bit.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L143)

```lean
theorem uniform_state_of_ball (P : Protocol 3 S M) (a : Int → Bool) (t : Nat) (x : Int)
    (b : Bool) (h : ∀ y, x - t ≤ y → y ≤ x + t → a y = b) :
    cycleState P a t x = state P (uniformRun b) t (role x) :=
  (state_locality P a (fun _ => b) t x h).trans (constant_state P b t x)
```

#### pairRun

The two neighboring identities are honest. The remaining identity feeds each receiver the packet from that receiver’s outer neighbor on the ring.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L156)

```lean
/-- Run for the edge (x, x+1). First select the receiver copy, then select
the sender in that receiver's own neighborhood. Thus even two packets from
the same Byzantine identity in the same round can use different old states. -/
def pairRun (P : Protocol 3 S M) (a : Int → Bool) (x : Int) : Run 3 M where
  input p := a (neighbor x p)
  good p := decide (p = role x ∨ p = role (x+1))
  faultyWire t p q := P.send p q t (cycleState P a t (neighbor (neighbor x q) p))
```

#### pair_faultCount

The two adjacent copies have distinct identities among the three. Exactly one entry of the static fault mask is faulty.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L164)

```lean
theorem pair_faultCount (P : Protocol 3 S M) (a : Int → Bool) (x : Int) :
    faultCount (pairRun P a x) = 1 := by
  have count : ∀ l r : Fin 3, l ≠ r →
      (List.finRange 3).countP (fun p => !(decide (p = l ∨ p = r))) = 1 := by decide
  exact count _ _ (consecutive_ne x)
```

#### pair_states

Induction checks each inbox slot on both sides, including each receiver’s self send. Both honest states match their respective ring copies at every boundary.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L170)

```lean
theorem pair_states (P : Protocol 3 S M) (a : Int → Bool) (x : Int) (t : Nat) :
    state P (pairRun P a x) t (role x) = cycleState P a t x ∧
    state P (pairRun P a x) t (role (x+1)) = cycleState P a t (x+1) := by
  suffices h : ∀ y : Int, y = x ∨ y = x+1 →
      state P (pairRun P a x) t (role y) = cycleState P a t y from
    ⟨h x (Or.inl rfl), h (x+1) (Or.inr rfl)⟩
  induction t with
  | zero =>
    intro y hy
    change P.init (role y) (a (neighbor x (role y))) = P.init (role y) (a y)
    rw [neighbor_of_adjacent x y (by omega) (by omega)]
  | succ t ih =>
    intro y hy
    rw [state_succ, cycleState, ih y hy]
    congr 1
    funext p
    unfold cycleInbox
    by_cases hp : p = role x ∨ p = role (x+1)
    · rw [inbox_good _ _ _ _ _ _ (by simpa [pairRun] using hp)]
      rcases hp with rfl | rfl
      · rw [ih x (Or.inl rfl), neighbor_of_adjacent y x (by omega) (by omega)]
      · rw [ih (x+1) (Or.inr rfl), neighbor_of_adjacent y (x+1) (by omega) (by omega)]
    · have ne : p ≠ role y := by
        rcases hy with rfl | rfl <;> simp_all
      rw [inbox_faulty _ _ _ _ _ _ ne (by simpa [pairRun] using hp)]
      change P.send p (role y) t (cycleState P a t (neighbor (neighbor x (role y)) p)) = _
      rw [neighbor_of_adjacent x y (by omega) (by omega)]
```

#### pair_observations

The local decision function sees the same identity, boundary and state in each execution. Its optional result therefore agrees, including when the decision slot is empty.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L198)

```lean
theorem pair_observations (P : Protocol 3 S M) (a : Int → Bool) (x : Int) (t : Nat) :
    observe P (pairRun P a x) t (role x) = cycleObserve P a t x ∧
    observe P (pairRun P a x) t (role (x+1)) = cycleObserve P a t (x+1) := by
  obtain ⟨left, right⟩ := pair_states P a x t
  simp only [observe, cycleObserve, left, right, and_self]
```

#### uniform_decision

Termination gives process 0 an observation in each failure-free uniform run. Weak validity fixes its value to the common input. The observation times may differ.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L204)

```lean
/-- Only the two uniform executions use validity. The time belongs to the
particular execution and the chosen nominal observer 0. -/
theorem uniform_decision (P : Protocol 3 S M) (solves : WeakSolves P 1) (b : Bool) :
    ∃ t, observe P (uniformRun b) t 0 = some b := by
  have correct := solves (uniformRun b) (by rw [uniform_faultCount]; decide)
  obtain ⟨t, v, seen⟩ := correct.termination 0 rfl
  have hv := correct.validity b (fun _ => rfl) (fun _ => rfl) 0 rfl t v seen
  exact ⟨t, hv ▸ seen⟩
```

#### adjacent_agreement

Embed the left event and the right event in the same three-process execution at their respective times. Its agreement property equates their values.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L213)

```lean
/-- The two observations are embedded at their respective boundaries in this same pair run. -/
theorem adjacent_agreement (P : Protocol 3 S M) (a : Int → Bool) (x : Int)
    (correct : WeakCorrect P (pairRun P a x)) {t u : Nat} {v w : Bool}
    (left : cycleObserve P a t x = some v) (right : cycleObserve P a u (x+1) = some w) :
    v = w :=
  correct.agreement _ _ (by simp [pairRun]) (by simp [pairRun]) t u v w
    ((pair_observations P a x t).1.trans left) ((pair_observations P a x u).2.trans right)
```

#### propagate_event

Keep the time of a witnessed decision. At the next edge termination supplies a time for the next copy, and agreement preserves the bit. That new observation can be reused on the following edge.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L221)

```lean
/-- Carry an actual observed event across d edges. On each edge termination
supplies the outgoing witness in the very execution that compares the two events. -/
theorem propagate_event (P : Protocol 3 S M) (solves : WeakSolves P 1)
    (a : Int → Bool) (x : Int) (v : Bool) (start : ∃ t, cycleObserve P a t x = some v)
    (d : Nat) : ∃ t, cycleObserve P a t (x+d) = some v := by
  induction d with
  | zero => simpa using start
  | succ d ih =>
    let y := x + (d : Int)
    have correct := solves (pairRun P a y) (pair_faultCount P a y).le
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, w, hw⟩ := correct.termination (role (y+1)) (by simp [pairRun])
    rw [(pair_observations P a y u).2] at hw
    have eq := adjacent_agreement P a y correct ht hw
    subst w
    exact ⟨u, by simpa [y, Int.add_assoc] using hw⟩
```

#### sized_geometry

Set K to one plus the sum of the two observed times. The ring has 12K copies. Positions 3K and 9K both have identity 0. Each required neighborhood lies wholly inside its own arc.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L252)

```lean
theorem sized_geometry (t₀ t₁ : Nat) : CenterGeometry t₀ t₁ (t₀+t₁+1) := by
  let k := t₀+t₁+1
  change CenterGeometry t₀ t₁ k
  constructor
  · omega
  · omega
  · omega
  · exact ⟨4*k, by omega⟩
  · apply (role_eq _ 0).mpr
    change (3*(k : Int)) % 3 = 0
    omega
  · apply (role_eq _ 0).mpr
    change (9*(k : Int)) % 3 = 0
    omega
  · dsimp [k]; omega
  · dsimp [k]; omega
  · omega
  · omega
```

#### no_three_process_weak_protocol

The false decision travels from the first center to the second. Locality independently forces a true decision there. In one ordinary pair run the same good identity would exhibit both values, contradicting cross-time agreement.

[Lean source](../DistributedAlgorithms/WeakThree.lean#L271)

```lean
/-- Failure-free, all-equal inputs force opposite decisions at the two centers.
The one-fault executions contribute only termination and cross-time agreement. -/
theorem no_three_process_weak_protocol (P : Protocol 3 S M) : ¬ WeakSolves P 1 := by
  intro solves
  obtain ⟨t₀, h₀⟩ := uniform_decision P solves false
  obtain ⟨t₁, h₁⟩ := uniform_decision P solves true
  let k := t₀+t₁+1
  let a := ringInput (2*k)
  have g : CenterGeometry t₀ t₁ k := sized_geometry t₀ t₁
  have inputAt (y : Int) (lo : 0 ≤ y) (hi : y < 12*k) : a y = decide (6*(k : Int) ≤ y) := by
    dsimp only [a, ringInput]
    rw [show 6*((2*k : Nat) : Int) = 12*k by omega, Int.emod_eq_of_lt lo hi]
    rw [show 3*((2*k : Nat) : Int) = 6*k by omega]
  have atCenter (b : Bool) (t : Nat) (x : Int) (hx : role x = 0)
      (ball : ∀ y, x-t ≤ y → y ≤ x+t → a y = b)
      (decision : observe P (uniformRun b) t 0 = some b) : cycleObserve P a t x = some b := by
    unfold cycleObserve
    rw [uniform_state_of_ball P a t x b ball, hx]
    exact decision
  have left : cycleObserve P a t₀ (3*k) = some false := by
    apply atCenter false t₀ _ g.falseRole _ h₀
    intro y lo hi
    have arc := g.falseArc
    rw [inputAt y (by omega) (by omega)]
    exact decide_eq_false (by omega)
  have right : cycleObserve P a t₁ (9*k) = some true := by
    apply atCenter true t₁ _ g.trueRole _ h₁
    intro y lo hi
    have arc := g.trueArc
    rw [inputAt y (by omega) (by omega)]
    exact decide_eq_true (by omega)
  obtain ⟨u, carried⟩ := propagate_event P solves a (3*k) false ⟨t₀, left⟩ (6*k)
  rw [show 3*(k : Int) + ((6*k : Nat) : Int) = 9*k by omega] at carried
  let z : Int := 9*k
  have correct := solves (pairRun P a z) (pair_faultCount P a z).le
  have good : (pairRun P a z).good (role z) = true := by simp [pairRun]
  exact Bool.false_ne_true (correct.agreement (role z) (role z) good good u t₁ false true
    ((pair_observations P a z u).1.trans carried) ((pair_observations P a z t₁).1.trans right))
```

<a id="weak-population-bound"></a>

## §6.6 · Three-block reduction · When does a block execution force a particular bit?

For five identities, block 0 owns {0,3}, block 1 owns {1,4}, and block 2 owns {2}. Each input string lists the three block bits in that order. The final column shows the observed bit at honest representative 1 at boundary 2 in both executions of the arithmetic test protocol.

| Block inputs | Faulty block | Lifted faults | Bit required by validity | Observed bit |
| --- | --- | --- | --- | --- |
| 000 | — | 0 | 0 | 0 |
| 111 | — | 0 | 1 | 1 |
| 010 | — | 0 | — | 0 |
| 111 | 0 | 2 | — | 1 |

A dash in the required-bit column means that the validity premises impose no value. The mixed input lifts to 0,1,0,0,1. In the last row all inputs are one, but identities 0 and 3 are faulty. The arithmetic protocol illustrates the simulation. The impossibility proof quantifies over every deterministic protocol.

#### compile_weak_correct

The representative has the same observation at the same boundary. Each representative retains its own termination witness. If all three blocks are honest and receive the same input, every simulated identity is honest and starts with that input.

[Lean source](../DistributedAlgorithms/WeakPopulation.lean#L17)

```lean
/-- Transfer the lifted run's weak correctness at the actual event times. In
an all-good unanimous block run, every original inherits both properties. -/
theorem compile_weak_correct (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M))
    (h : WeakCorrect P (liftRun r)) : WeakCorrect (compile P hn) r where
  termination b hb := by
    obtain ⟨t, v, event⟩ := h.termination (representative hn b) (by simpa [liftRun] using hb)
    exact ⟨t, v, (block_observe P hn r t b hb).symm.trans event⟩
  validity v allGood unanimous b hb t d event :=
    h.validity v (fun p => allGood (block p)) (fun p => unanimous (block p))
      (representative hn b) (by simpa [liftRun] using hb) t d
      ((block_observe P hn r t b hb).trans event)
  agreement b c hb hc t₁ t₂ v₁ v₂ first second :=
    h.agreement (representative hn b) (representative hn c)
      (by simpa [liftRun] using hb) (by simpa [liftRun] using hc) t₁ t₂ v₁ v₂
      ((block_observe P hn r t₁ b hb).trans first) ((block_observe P hn r t₂ c hc).trans second)
```

#### compile_weak_solves

Partition identities by their remainder modulo three. When n ≤ 3f, any one faulty simulator controls at most f original identities. The original solution therefore applies to the lifted execution.

[Lean source](../DistributedAlgorithms/WeakPopulation.lean#L33)

```lean
theorem compile_weak_solves (P : Protocol n S M) (hn : 3 ≤ n) (hf : n ≤ 3 * f)
    (h : WeakSolves P f) : WeakSolves (compile P hn) 1 := by
  intro r budget
  exact compile_weak_correct P hn r (h (liftRun r) (lift_faultCount hf r budget))
```

#### no_weak_population_protocol

A weak solution for 3 ≤ n ≤ 3f would produce a three-process protocol tolerating one Byzantine identity. The three-process impossibility theorem rules this out.

[Lean source](../DistributedAlgorithms/WeakPopulation.lean#L38)

```lean
theorem no_weak_population_protocol (P : Protocol n S M) (hn : 3 ≤ n) (hf : n ≤ 3 * f) :
    ¬ WeakSolves P f := fun h =>
  WeakThree.no_three_process_weak_protocol (compile P hn) (compile_weak_solves P hn hf h)
```

#### weak_population_necessity

With at least three processes, the existence of a solution forces 3f < n. Equality is already on the impossible side.

[Lean source](../DistributedAlgorithms/WeakPopulation.lean#L42)

```lean
theorem weak_population_necessity (P : Protocol n S M) (hn : 3 ≤ n) (h : WeakSolves P f) :
    3 * f < n :=
  Nat.lt_of_not_ge (fun hf => no_weak_population_protocol P hn hf h)
```

#### weak_population_iff

On a complete network of at least three processes, the lower bound gives necessity and the concrete EIG protocol supplies a witness whenever 3f < n.

[Lean source](../DistributedAlgorithms/WeakPopulation.lean#L46)

```lean
/-- With state and message carriers in `Type`, weak agreement is solvable on
the complete network precisely above the three-block threshold. -/
theorem weak_population_iff (hn : 3 ≤ n) :
    (∃ (S M : Type) (P : Protocol n S M), WeakSolves P f) ↔ 3 * f < n := by
  constructor
  · rintro ⟨S, M, P, h⟩
    exact weak_population_necessity P hn h
  · intro size
    exact ⟨_, _, _, WeakByzantine.eig_weak_solves false f size⟩
```

<a id="weak-graph-connectivity"></a>

## §6.6 · The vertex cut · How can two executions keep B fixed while A changes?

Use one identity in each group A, B, C and D. Keep every peer edge except A–B. Give negative sheets input 0 and nonnegative sheets input 1. In both runs B is honest on sheet −1. The table reports local states from the arithmetic test protocol.

| Faulty group | A’s sheet | Boundary | A’s state | B’s state |
| --- | --- | --- | --- | --- |
| D | −1 | 1 | 11 | 672 |
| C | 0 | 1 | 41 | 672 |
| D | −1 | 2 | 168 | 76 |
| C | 0 | 2 | 468 | 76 |

B has the same state in both ordinary runs at each boundary. A reads messages from a different copy of D. These are local state values. The general proof uses each honest decision event at the time it occurs.

#### cover_locality

One round can move information by at most one sheet. If the inputs agree throughout the closed radius-t interval, the central local states agree at boundary t.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L58)

```lean
/-- Agreement of the inputs on the closed radius-`t` interval implies equality
of the complete state at its center after `t` rounds. -/
theorem cover_locality (a b : Int → Bool) (t : Nat) (i : Int) (p : Fin n)
    (eqOn : ∀ j, i - t ≤ j → j ≤ i + t → a j = b j) :
    coverState E P label a t i p = coverState E P label b t i p := by
  induction t generalizing i p with
  | zero => simp [coverState, eqOn i (by omega) (by omega)]
  | succ t ih =>
    have near (j : Int) (q : Fin n) (lo : i - 1 ≤ j) (hi : j ≤ i + 1) :=
      ih j q (fun k hk hk' => eqOn k (by omega) (by omega))
    rw [coverState, coverState, near i p (by omega) (by omega)]
    congr 1
    funext q
    unfold coverInbox
    rw [near _ q (sourceSheet_bounds label i p q).1 (sourceSheet_bounds label i p q).2]
```

#### projected_state

Faulty ports can reproduce the packet that each receiver would get from its chosen sender copy. Induction gives the same complete local state for every honest identity.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L150)

```lean
/-- Equality of the complete local states of all represented good identities
at each boundary of the actual masked run. -/
theorem projected_state (sym : Symmetric E) (part : Partition E label f)
    (view : Projection) (i : Int) (t : Nat) (q : Fin n) (hq : label q ≠ view.badRole) :
    state (masked E P) (projectedRun E P label input view i) t q =
      coverState E P label input t (projectedSheet label view i q) q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [masked_state_succ, coverState, ih q hq]
    congr 1
    funext p
    by_cases self : p = q
    · subst p
      simpa [coverInbox, masked] using congrArg (P.send q q t) (ih q hq)
    · cases edge : E p q with
      | false => simp [networkInbox, coverInbox, masked, self, edge]
      | true =>
        by_cases hp : label p = view.badRole
        · simp [networkInbox, coverInbox, masked, projectedRun, self, edge, hp]
        · have src := projected_sources E label sym part.no_AB view i q p hq hp edge
          simpa [networkInbox, coverInbox, masked, projectedRun, self, edge, hp, src] using
            congrArg (P.send p q t) (ih p hp)
```

#### propagate_event

Each pair of ordinary runs connects one copy of A to the next through their common B. Finite induction preserves the value while allowing a new decision time at each step.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L218)

```lean
/-- In each step, the straight run carries Aᵢ's event to Bᵢ. The seam run
reproduces that very Bᵢ event and supplies the next Aᵢ₊₁ event. -/
theorem propagate_event (solves : WeakSolves (masked E P) f)
    (a b : Fin n) (ha : label a = .A) (hb : label b = .B) (i : Int) {v : Bool}
    (start : ∃ t, coverObserve E P label input t i a = some v) (d : Nat) :
    ∃ t, coverObserve E P label input t (i + d) a = some v := by
  induction d with
  | zero => simpa using start
  | succ d ih =>
    let j := i + (d : Int)
    have atB := transfer_event E P label input sym part solves .straight j (p := a) (q := b)
      (by simp [Projection.badRole, ha]) (by simp [Projection.badRole, hb]) ih
    have atA := transfer_event E P label input sym part solves .seam j (p := b) (q := a)
      (by simp [Projection.badRole, hb]) (by simp [Projection.badRole, ha])
      (by simpa [projectedSheet, hb] using atB)
    simpa [projectedSheet, ha, j, Int.add_assoc] using atA
```

#### weak_partition_obstruction

Hold B fixed while moving A by one sheet. Agreement carries each decision to the next copy. The two distant centers reproduce opposite unanimous, failure-free decisions, contradicting that equality.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L239)

```lean
/-- Two failure-free decision times determine the centers in the stepped
input. Eventual termination and agreement in the projected runs then carry
the left value all the way to the right observer. -/
theorem weak_partition_obstruction (E : Adjacency n) (P : Protocol n S M) (sym : Symmetric E)
    (label : Fin n → Role) (part : Partition E label f) : ¬ WeakSolves (masked E P) f := by
  intro solves
  obtain ⟨a, ha⟩ := part.A_nonempty
  obtain ⟨b, hb⟩ := part.B_nonempty
  obtain ⟨t₀, h₀⟩ := uniform_decision (masked E P) solves a false
  obtain ⟨t₁, h₁⟩ := uniform_decision (masked E P) solves a true
  let left : Int := -(t₀ : Int) - 1
  let right : Int := t₁
  have center (i : Int) (t : Nat) (v : Bool) (ball : ∀ j, i - t ≤ j → j ≤ i + t → stepInput j = v)
      (seen : observe (masked E P) (uniformRun v) t a = some v) :
      coverObserve E P label stepInput t i a = some v := by
    unfold coverObserve
    rw [uniform_state_of_ball E P label stepInput t i a v ball]
    exact seen
  have atLeft := center left t₀ false (by
    intro j _ hi
    exact decide_eq_false (by dsimp [left] at hi; omega)) h₀
  have atRight := center right t₁ true (by
    intro j lo _
    exact decide_eq_true (by dsimp [right] at lo; omega)) h₁
  obtain ⟨u, carried⟩ := propagate_event E P label stepInput sym part solves a b ha hb left
    ⟨t₀, atLeft⟩ (t₀ + 1 + t₁)
  rw [show left + ((t₀ + 1 + t₁ : Nat) : Int) = right by dsimp [left, right]; omega] at carried
  have correct := solves _ (projected_budget E P label stepInput part .straight right)
  have good : label a ≠ Projection.straight.badRole := by simp [Projection.badRole, ha]
  exact Bool.false_ne_true
    (projected_agreement E P label stepInput sym part .straight right correct good good carried atRight)
```

#### weak_cut_obstruction

Enumerate a separating set of at most 2f identities. Put up to f in C and the rest in D. Reachability from one surviving vertex gives A. The other surviving component lies in B.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L271)

```lean
theorem weak_cut_obstruction (E : Adjacency n) (P : Protocol n S M) (sym : Symmetric E)
    (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f)
    (a b : Fin n) (ha : cut a = false) (hb : cut b = false) (apart : ¬ Reachable E cut a b) :
    ¬ WeakSolves (masked E P) f :=
  weak_partition_obstruction E P sym (cutLabel E cut f a) (cut_partition E cut budget a b ha hb apart)
```

#### weak_connectivity_necessity

Every allowed deletion must preserve paths between survivors. The population bound and n ≥ 3 also leave at least two survivors after deleting 2f vertices.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L277)

```lean
/-- The weak population lower bound applies to the masked protocol itself.
A cut disconnecting any two survivors contradicts weak agreement separately. -/
theorem weak_connectivity_necessity (E : Adjacency n) (P : Protocol n S M) (sym : Symmetric E)
    (hn : 3 ≤ n) (solves : WeakSolves (masked E P) f) :
    3 * f < n ∧ RobustConnectivity E (2 * f) := by
  have size := WeakPopulation.weak_population_necessity (masked E P) hn solves
  refine ⟨size, ?_, ?_⟩
  · by_cases zero : f = 0 <;> omega
  · intro cut budget a b ha hb
    by_contra apart
    exact weak_cut_obstruction E P sym cut budget a b ha hb apart solves
```

#### weak_graph_iff

On a symmetric graph with n ≥ 3, weak agreement requires both n > 3f and the cut condition. When both hold, the graph EIG protocol supplies a solution.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L289)

```lean
/-- Graph solvability for Type 0 witnesses. The population gate admits the
weak size lower bound. Graph EIG supplies the positive direction. -/
theorem weak_graph_iff (E : Adjacency n) (sym : Symmetric E) (hn : 3 ≤ n) :
    (∃ (S M : Type) (P : Protocol n S M), WeakSolves (masked E P) f) ↔
      3 * f < n ∧ RobustConnectivity E (2 * f) := by
  constructor
  · rintro ⟨S, M, P, solves⟩
    exact weak_connectivity_necessity E P sym hn solves
  · rintro ⟨size, robust⟩
    exact ⟨_, _, _, WeakByzantine.graphEIG_weak_solves false E sym (by omega) size robust⟩
```

<a id="stopping-round-lower-bound"></a>

## §6.7 · Stopping agreement · Who can see one more crash-round message?

In a four-process run, processes 0 and 2 start with input 1. At the first transition, process 0 crashes. Compare sending to nobody, sending only to process 1, and sending to everyone. The table shows the arithmetic test protocol’s local states at the end of that round.

| Recipients of process 0 | State at process 1 | State at process 2 |
| --- | --- | --- |
| None | 70 | 36 |
| Only process 1 | 79 | 36 |
| All peers | 79 | 46 |

Sending one additional packet to process 1 changes its state from 70 to 79. Process 2 still sees 36. Its state can distinguish the all-peers case.

#### latch_none_iff

The stored decision is empty at boundary t exactly when the process has produced no live decision event from initialization through t.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L76)

```lean
theorem latch_none_iff (e : Execution n) (t : Nat) (q : Fin n) :
    (run P e t q).seen = none ↔ ∀ k ≤ t, event P e k q = none := by
  induction t with
  | zero => simp [seen_zero]
  | succ t ih =>
    rw [seen_succ, Option.or_eq_none_iff, ih]
    constructor
    · rintro ⟨earlier, last⟩ k hk
      rcases Nat.lt_or_eq_of_le hk with h | rfl
      · exact earlier k (by omega)
      · exact last
    · intro h
      exact ⟨fun k hk => h k (by omega), h _ (by omega)⟩
```

#### latch_witness

A stored bit identifies a live observation at some boundary up to the current one. Agreement can therefore compare the observations behind two stored decisions.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L90)

```lean
theorem latch_witness (e : Execution n) (t : Nat) (q : Fin n) {b : Bool}
    (h : (run P e t q).seen = some b) : ∃ k ≤ t, event P e k q = some b := by
  induction t with
  | zero => exact ⟨0, Nat.le_refl _, (seen_zero P e q).symm.trans h⟩
  | succ t ih =>
    rw [seen_succ] at h
    cases old : (run P e t q).seen with
    | none => exact ⟨_, Nat.le_refl _, by simpa [old] using h⟩
    | some a =>
      have eq : a = b := by simpa [old] using h
      obtain ⟨k, hk, he⟩ := ih (eq ▸ old)
      exact ⟨k, by omega, he⟩
```

#### initial_chain

Start with all inputs zero. Flip each identity’s input in turn. Every other process initializes to the same state and records the same initial decision across that step.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L326)

```lean
theorem initial_chain :
    Chain P (quiet (fun _ => false) 0) (quiet (fun _ => true) 0) := by
  apply sweep P (fun x => quiet x 0)
  intro j hj
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro q ne _
  simp [quiet_exec, run, Execution.initial, firstBits_other hj q ne]
```

#### clean_full_link

Change a live sender’s schedule so it stops in this round. Deliver every packet its program actually offered. Other survivors see the same inbox and update to the same local state.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L269)

```lean
/-- Changing the schedule to a fresh full-send stop preserves every other
survivor's view, even for a program with optional nominal sends. -/
theorem clean_full_link (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) :
    LinkAt P A.clean (A.crash p h (fun _ => true)) p := by
  have outside (q : Fin n) (ne : q ≠ p) :
      (A.crash p h (fun _ => true)).exec.stop q = A.exec.stop q := by
    simp [Prefix.crash, Execution.crash, ne]
  refine ⟨fun q ne => by rw [outside q ne]; rfl, ?_⟩
  intro q ne alive
  apply successor_eq P alive ((outside q ne).trans alive)
  · exact congrFun (run_before_crash P _ _ h _ (Nat.le_refl t)).symm q
  · intro u
    rw [arrival_crash]
    by_cases eq : u = p
    · subst u
      change arrival P A.exec t p q = _
      rw [arrival_clean]
      simp [h]
    · simp [eq, Prefix.clean]
```

#### mask_link

Keep the sender’s stopping time fixed and change one recipient’s delivery mask. All other survivors get identical inputs to their local update, including when a nominal send is absent.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L289)

```lean
/-- With the schedule held fixed, only the recipient of a changed mask bit
can distinguish the two successors. -/
theorem mask_link (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) (g g' : Fin n → Bool)
    (r : Fin n) (agree : ∀ q, q ≠ r → g q = g' q) :
    LinkAt P (A.crash p h g) (A.crash p h g') r := by
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro q ne alive
  apply successor_eq P (b := (A.crash p h g').exec) alive alive
  · change run P (A.exec.crash t p h g) t q = run P (A.exec.crash t p h g') t q
    rw [run_before_crash P _ _ _ _ (Nat.le_refl t), run_before_crash P _ _ _ _ (Nat.le_refl t)]
  · intro u
    rw [arrival_crash, arrival_crash, agree q ne]
```

#### full_empty_chain

Connect the full-send crash to a silent crash at the same transition. Consecutive masks can change the local state of only one surviving recipient.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L334)

```lean
theorem full_empty_chain (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) :
    Chain P (A.crash p h (fun _ => true)) (A.crash p h (fun _ => false)) := by
  apply Chain.symm
  exact sweep P (A.crash p h) (fun j hj => mask_link P A p h _ _ ⟨j,hj⟩ (firstBits_other hj))
```

#### clean_silence_chain

A live exceptional sender can stop after a full send, then lose its deliveries one at a time. A sender that has already stopped simply stays silent in an ordinary extension.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L355)

```lean
theorem clean_silence_chain (A : Prefix n t) (p : Fin n) : Chain P A.clean (A.silence p) := by
  unfold Prefix.silence
  split
  · rename_i h
    exact .trans (.edge (clean_full_link P A p h)) (full_empty_chain P A p h)
  · exact .refl _
```

#### silence_link

Once the exceptional sender is silent on both sides, the other survivors receive the same packets from equal sender states. Each starts the round in the same local state on both sides.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L388)

```lean
/-- Killing a live exception with an empty mask matches an already silent
exception on the other side. This also covers two empty masks and two clean
extensions when the exception has already stopped on both sides. -/
theorem silence_link {A B : Prefix n t} {p : Fin n} (h : LinkAt P A B p) :
    LinkAt P (A.silence p) (B.silence p) p := by
  refine ⟨fun q ne => by rw [silence_stop A p q ne, silence_stop B p q ne]; exact h.survivors q ne, ?_⟩
  intro q ne alive
  have ha := (silence_stop A p q ne).symm.trans alive
  have hb := (h.survivors q ne).mp ha
  apply successor_eq P alive ((silence_stop B p q ne).trans hb)
  · rw [silence_old, silence_old]
    exact h.views q ne ha
  · intro u
    rw [silence_arrival, silence_arrival]
    by_cases eq : u = p
    · simp [eq]
    · simp only [eq, ite_false, arrival_clean]
      by_cases hu : A.exec.stop u = none
      · simp [hu, (h.survivors u eq).mp hu, h.views u eq hu]
      · have dead : B.exec.stop u ≠ none := fun hb => hu ((h.survivors u eq).mpr hb)
        simp [hu, dead]
```

#### lift_link

On each side connect the ordinary next round to the silent extension. Join the two silent extensions, then traverse the far side’s chain in reverse.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L410)

```lean
theorem lift_link {A B : Prefix n t} {p : Fin n} (h : LinkAt P A B p) :
    Chain P A.clean B.clean :=
  .trans (clean_silence_chain P A p)
    (.trans (.edge (silence_link P h)) ((clean_silence_chain P B p).symm P))
```

#### lift_chain

Apply the one-edge construction to every neighboring pair. Concatenating the resulting paths connects the ordinary successors of the original endpoints.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L415)

```lean
theorem lift_chain {A B : Prefix n t} (path : Chain P A B) : Chain P A.clean B.clean := by
  induction path with
  | refl => exact .refl _
  | edge h => exact lift_link P h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
```

#### round_chain

Induct on the number of completed rounds. The initial input path supplies depth zero. Extending the path keeps the endpoints failure-free and adds at most one stop per execution per round.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L421)

```lean
theorem round_chain (t : Nat) : Chain P (quiet (fun _ => false) t) (quiet (fun _ => true) t) := by
  induction t with
  | zero => exact initial_chain P
  | succ t ih => exact lift_chain P ih
```

#### survivor_away

A reachable prefix of t rounds contains at most t stopped identities. Discard those and the possible exception. With at least t + 2 processes, someone remains.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L426)

```lean
/-- Discard all stopped identities and one possible exception. -/
theorem survivor_away (A : Prefix n t) (hn : t+2 ≤ n) (p : Fin n) :
    ∃ q, q ≠ p ∧ A.exec.stop q = none := by
  apply Classical.byContradiction
  intro missing
  have sub : List.finRange n ⊆ p :: stopped A.exec.stop := by
    intro q _
    by_cases eq : q = p
    · simp [eq]
    · apply List.mem_cons_of_mem
      apply mem_stopped.mpr
      cases h : A.exec.stop q with
      | none => exact False.elim (missing ⟨q, eq, h⟩)
      | some k => rfl
  have bound := A.reachable.budget
  have card := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange, List.length_cons] at card
  omega
```

#### shared_observer

Choose a nonexceptional permanent survivor of the left execution. The link guarantees that it also survives on the right and has the same entire local state, including its decision latch.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L445)

```lean
theorem shared_observer {A B : Prefix n t} {p : Fin n} (hn : t+2 ≤ n) (h : LinkAt P A B p) :
    ∃ q, q ≠ p ∧ A.exec.stop q = none ∧ B.exec.stop q = none ∧
      run P A.exec t q = run P B.exec t q := by
  obtain ⟨q, ne, ha⟩ := survivor_away A hn p
  exact ⟨q, ne, ha, (h.survivors q ne).mp ha, h.views q ne ha⟩
```

#### common_of_deadline

If every survivor had decided by f, each stored bit would come from a live decision event. Agreement compares those events even when the two processes decided at different times.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L454)

```lean
private theorem common_of_deadline {f : Nat} (hn : f+2 ≤ n) (solves : Solves P f)
    (deadline : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
      ∀ q, e.stop q = none → (run P e f q).seen ≠ none)
    (A : Prefix n f) : ∃ b, Common P A b := by
  have has (q : Fin n) (hq : A.exec.stop q = none) : ∃ b, (run P A.exec f q).seen = some b := by
    cases h : (run P A.exec f q).seen with
    | none => exact False.elim (deadline _ A.reachable.budget q hq h)
    | some b => exact ⟨b, rfl⟩
  obtain ⟨i, _, hi⟩ := survivor_away A hn ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := has i hi
  obtain ⟨k, _, he⟩ := latch_witness P _ _ _ ha
  refine ⟨a, ?_⟩
  intro j hj
  obtain ⟨b, hb⟩ := has j hj
  obtain ⟨l, _, he'⟩ := latch_witness P _ _ _ hb
  rw [solves.agreement _ A.reachable.budget i j hi hj k l a b he he']
  exact hb
```

#### transfer_chain

For every neighboring pair, the shared survivor has the same stored bit on both sides. Agreement inside each execution lets the next pair use a different observer.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L472)

```lean
/-- Each intermediate execution has its own common bit by agreement and the
hypothetical deadline. The shared observer may change at every edge. -/
theorem transfer_chain {f : Nat} {A B : Prefix n f} (hn : f+2 ≤ n)
    (bits : ∀ C : Prefix n f, ∃ b, Common P C b) (path : Chain P A B) (a : Bool) :
    Common P A a → Common P B a := by
  induction path with
  | refl => exact id
  | @edge C D p h =>
    intro left
    obtain ⟨b, right⟩ := bits D
    obtain ⟨q, _, hc, hd, same⟩ := shared_observer P hn h
    have bit : some a = some b :=
      (left q hc).symm.trans ((congrArg Local.seen same).trans (right q hd))
    exact Option.some.inj bit ▸ right
  | trans _ _ ih₁ ih₂ => exact fun left => ih₂ (ih₁ left)
```

#### endpoint_bit

At a failure-free endpoint all private inputs have the same bit. Unanimous validity forces that bit at any actual decision event of a survivor.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L488)

```lean
private theorem endpoint_bit {f : Nat} (hn : f+2 ≤ n) (solves : Solves P f) (x b : Bool)
    (h : Common P (quiet (fun _ => x) f) b) : b = x := by
  let q : Fin n := ⟨0, by omega⟩
  have seen := h q (by simp [Execution.initial])
  obtain ⟨k, _, he⟩ := latch_witness P _ _ _ seen
  rw [quiet_exec] at he
  exact solves.validity _ x (fun _ => rfl) (fun _ => rfl) q k b he
```

#### stopping_round_lower_bound

A common decision cannot be both zero and one. The contradicted deadline therefore yields an admissible execution and a permanently surviving process whose decision is still empty at f.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L496)

```lean
/-- Lynch §6.7, the chain lower bound. Some permanent survivor has not
observed any decision through boundary f on one admissible execution. -/
theorem stopping_round_lower_bound {f : Nat} (hn : f+2 ≤ n) (solves : Solves P f) :
    ∃ (e : Execution n) (i : Fin n), (stopped e.stop).length ≤ f ∧
      e.stop i = none ∧ (run P e f i).seen = none := by
  apply Classical.byContradiction
  intro neg
  have bits := common_of_deadline P hn solves (fun e hb q hq he => neg ⟨e,q,hb,hq,he⟩)
  obtain ⟨a, left⟩ := bits (quiet (fun _ => false) f)
  have zero := endpoint_bit P hn solves false a left
  have right := transfer_chain P hn bits (round_chain P f) a left
  have one := endpoint_bit P hn solves true a right
  exact Bool.noConfusion (zero.symm.trans one)
```

#### one_solves

With one process and no allowed crashes, the program decides its own bit immediately. This is the size just below the lower bound when f = 0.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L529)

```lean
theorem one_solves : Solves oneProcess 0 where
  agreement e _ i j _ _ _ _ _ _ ha hb := by
    have eq : i = j := Subsingleton.elim _ _
    subst j
    exact (one_event ha).trans (one_event hb).symm
  validity _ _ uniform _ i _ _ h := (one_event h).trans (uniform i)
  termination e _ i _ := ⟨0, e.input i, by simp [event, live_zero, run, oneProcess]⟩
```

#### two_unanimity

If both inputs are the same, receiving the other bit or retaining one’s own gives that same result, even when the other process crashes during its send.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L575)

```lean
/-- Even with stops, a live process deciding on a unanimous input decides that bit. -/
theorem two_unanimity (e : Execution 2) (a : Bool) (uniform : ∀ i, e.input i = a)
    (i : Fin 2) (k : Nat) (b : Bool) (h : event twoProcess e k i = some b) : b = a := by
  rw [two_event h]
  simp [twoResult, uniform]
```

#### two_agreement

If both distinct identities survive, each sends to the other on the first transition. Each computes the minimum of the same two bits.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L581)

```lean
/-- The mixed-input case matters when both processes are permanently correct.
If they are distinct then each receives the other's input. -/
theorem two_agreement (e : Execution 2) (i j : Fin 2) (hi : e.stop i = none) (hj : e.stop j = none)
    (k l : Nat) (a b : Bool) (ha : event twoProcess e k i = some a)
    (hb : event twoProcess e l j = some b) : a = b := by
  rw [two_event ha, two_event hb]
  by_cases eq : i = j
  · rw [eq]
  · have other : ∀ u v : Fin 2, u ≠ v → peer u = v := by decide
    have ij := other i j eq
    have ji := other j i (Ne.symm eq)
    simp [twoResult, ij, ji, emitted, hi, hj, eq, Ne.symm eq, Bool.and_comm]
```

#### two_solves

With at most one crash, a survivor takes the Boolean minimum of its own and its peer’s input if a packet arrives. If the port is silent it keeps its own bit. Two permanent survivors receive both bits and agree.

[Lean source](../DistributedAlgorithms/StoppingRounds.lean#L594)

```lean
theorem two_solves : Solves twoProcess 1 where
  agreement e _ := two_agreement e
  validity e a uniform _ := two_unanimity e a uniform
  termination e _ i hi := ⟨1, twoResult e i, two_event_one e i (by simp [live, hi])⟩
```

<a id="window-traffic"></a>

## §6.5 · Physical traffic · How many transmissions carry the reports?

Consider three processes on a line, numbered 0, 1 and 2. All are honest. Each ordered pair has one route along the line. Every virtual send carries a present payload, even when the payload itself is an empty list. In the first hop, the reports for 0→1 and 0→2 share the envelope on port 0→1. On the second hop, process 1 forwards the latter report to 2. The same grouping occurs in the opposite direction. The table accumulates the counts through three windows. To reproduce the comparison, run lake build and then python3 checks/traffic_reference.py.

| Physical rounds completed | Honest report entries | Nonempty honest envelopes |
| --- | --- | --- |
| 0 | 0 | 0 |
| 1 | 6 | 4 |
| 2 | 8 | 6 |
| 3 | 14 | 10 |
| 4 | 16 | 12 |
| 5 | 22 | 16 |
| 6 | 24 | 18 |

At boundary 2 the first window ends. Its second hop contributes two entries in two envelopes. The caches reset for the next six virtual reports. A send destined for the sender itself uses local state.

#### goodPort

Read the list emitted by the physical protocol in the sender’s actual state. A good sender and a distinct recipient suffice. Applying this definition to the topology-masked compiler discards nonedges.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L24)

```lean
/-- Read the sender's output in its actual pre-transition state. Pass the
masked physical protocol as `K` to enforce its topology. The good mask tests
only the sender, so sends to faulty recipients still count. -/
def goodPort (rho : Nat) (p q : Fin n) : List α :=
  if r.good p = true ∧ p ≠ q then (K.send p q rho (state K r rho p)).getD [] else []
```

#### roundTotal

Apply a weight to each sender–recipient list and add the weights for one physical round. List length counts report entries. The indicator of a nonempty list counts envelopes.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L30)

```lean
private def roundTotal (weight : List α → Nat) (rho : Nat) : Nat :=
  sumFin fun p => sumFin fun q => weight (goodPort K r rho p q)
```

#### entries

At horizon zero the count is zero. The step from H to H+1 adds the lengths of lists sent in round H. Each tagged copy has unit cost regardless of its payload.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L33)

```lean
/-- Number of report entries sent by good nodes during physical rounds [0,H). -/
def entries : Nat → Nat
  | 0 => 0
  | H + 1 => entries H + roundTotal K r List.length H
```

#### envelopes

Each good nonself port contributes at most one to this counter in a round. A list containing several reports still represents one physical envelope on that port.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L38)

```lean
/-- Number of nonempty envelopes on the same ports during [0,H). -/
def envelopes : Nat → Nat
  | 0 => 0
  | H + 1 => envelopes H + roundTotal K r (fun xs => (!xs.isEmpty).toNat) H
```

#### envelopes_le_entries

Every nonempty list contains at least one report. Summing this inequality over ports and extending the horizon yields the prefix bound.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L47)

```lean
/-- Each counted envelope contains at least one report. -/
theorem envelopes_le_entries (H : Nat) : envelopes K r H ≤ entries K r H := by
  induction H with
  | zero => exact Nat.le_refl 0
  | succ H ih =>
    apply Nat.add_le_add ih
    apply sumPorts_le
    intro p q
    cases goodPort K r H p q <;> simp
```

#### envelopes_le_ports

There are n(n−1) ordered pairs of distinct processes. Each such port can send one nonempty envelope in a round. This bound also applies when a payload itself is an arbitrarily long list.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L57)

```lean
/-- There are at most n(n−1) directed nonself envelope slots per round,
independently of the routes, the payloads and the length of any list. -/
theorem envelopes_le_ports (H : Nat) : envelopes K r H ≤ H * (n * (n - 1)) := by
  have slots (p : Fin n) : sumFin (fun q => if q ≠ p then 1 else 0) = n - 1 := by
    rw [sumFin, ← Fin.sum_univ_def, Finset.sum_boole, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp
  induction H with
  | zero => simp [envelopes]
  | succ H ih =>
    rw [envelopes, Nat.succ_mul]
    apply Nat.add_le_add ih
    calc
      _ ≤ sumFin (fun p : Fin n => sumFin (fun q => if q ≠ p then 1 else 0)) := by
        apply sumPorts_le
        intro p q
        by_cases self : q = p
        · subst q
          simp [goodPort]
        · rw [ite_eq_left self]
          exact Bool.toNat_le _
      _ = n * (n - 1) := by simp only [slots, MultiplexedTransmission.sumFin_const]
```

#### goodPort_eq_window

When 0 ≤ k < L, the physical send at tL+k uses the cache at offset k and the port for hop k+1. The window uses the faulty inputs from the same physical interval.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L86)

```lean
/-- The actual masked output on a counted port is precisely the window's
ordered list on that port. A bad sender's own list contributes zero, while its
earlier injections remain available to good relays through their real caches. -/
theorem goodPort_eq_window (hn : 2 ≤ n) (t k : Nat) (hk : k < windowLength n)
    (p q : Fin n) :
    goodPort (masked c.edge (compiled P c)) r (t * windowLength n + k) p q =
      if r.good p then MultiplexedTransmission.port c (windowEnvironment r t)
        (k + 1) (windowRun P c r t k) p q else [] := by
  have ports := congrFun (physicalPorts_eq_window P c r t k hk
    (cache_within_window P c r hn t k hk) q) p
  change _ = if r.good p then MultiplexedTransmission.inbox _ _ _ _ q p else []
  rw [← ports]
  by_cases self : p = q <;> cases good : r.good p <;> cases edge : c.edge p q <;>
    simp [goodPort, physicalPorts, actualInbox, networkInbox, unwrap, masked,
      physicalState, self, good, edge]
```

#### roundEntries_eq_window

Taking list lengths and summing the corresponding good ports gives the same number of entries as the single-window run at hop k+1.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L102)

```lean
private theorem roundEntries_eq_window (hn : 2 ≤ n) (t k : Nat) (hk : k < windowLength n) :
    roundTotal (masked c.edge (compiled P c)) r List.length (t * windowLength n + k) =
      MultiplexedTransmission.roundMessages c (windowEnvironment r t) (k + 1)
        (windowRun P c r t k) := by
  unfold roundTotal MultiplexedTransmission.roundMessages
  refine congrArg sumFin (funext fun p => congrArg sumFin (funext fun q => ?_))
  rw [goodPort_eq_window P c r hn t k hk]
  cases good : r.good p <;> simp [windowEnvironment, good]
```

#### entries_window_prefix

Add the first k hops in the current window to the count at its start. At k=L this includes the send from the old cache at offset L−1, after which the local update prepares the next window.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L111)

```lean
/-- Exact prefix decomposition. The last increment uses the state at k=L−1,
so the equality includes k=L even though the transition there resets the cache. -/
theorem entries_window_prefix (hn : 2 ≤ n) (t k : Nat) (hk : k ≤ windowLength n) :
    entries (masked c.edge (compiled P c)) r (t * windowLength n + k) =
      entries (masked c.edge (compiled P c)) r (t * windowLength n) +
        MultiplexedTransmission.messages c (windowEnvironment r t) (windowInput P c r t) k := by
  induction k with
  | zero => simp only [Nat.add_zero, MultiplexedTransmission.messages]
  | succ k ih =>
    have before : k < windowLength n := hk
    rw [← Nat.add_assoc, entries, ih (Nat.le_of_lt before),
      roundEntries_eq_window P c r hn t k before, Nat.add_assoc]
    rfl
```

#### entries_complete_windows_le

Distinct-pair route validity bounds the reports in each window. At every boundary, apply the exact prefix decomposition and add one copy of the bound. The number of faults can be arbitrary for this counting statement.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L128)

```lean
/-- Actual report entries through R complete windows. Validity is required
only on distinct ordered pairs. -/
theorem entries_complete_windows_le (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n)
    (R : Nat) :
    entries (masked c.edge (compiled P c)) r (R * windowLength n) ≤ R * windowBound n f := by
  induction R with
  | zero => simp [entries]
  | succ R ih =>
    rw [Nat.succ_mul R (windowLength n),
      entries_window_prefix P c r hn R _ (Nat.le_refl _), Nat.succ_mul]
    exact Nat.add_le_add ih (MultiplexedTransmission.messages_bound c _ _ valid _)
```

#### entries_partial_window_le

A positive unfinished prefix uses at most one more window’s allowance. At zero offset the previous window has closed and the new window contributes zero.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L140)

```lean
/-- A positive remainder charges at most one additional window. At k=0
the bound charges exactly T window budgets, including T=0. -/
theorem entries_partial_window_le (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n)
    (T k : Nat) (hk : k < windowLength n) :
    entries (masked c.edge (compiled P c)) r (T * windowLength n + k) ≤
      (T + (if 0 < k then 1 else 0)) * windowBound n f := by
  cases k with
  | zero => simpa using entries_complete_windows_le P c r valid hn T
  | succ k =>
    rw [entries_window_prefix P c r hn T _ (Nat.le_of_lt hk), ite_eq_left (Nat.zero_lt_succ _),
      Nat.succ_mul]
    exact Nat.add_le_add (entries_complete_windows_le P c r valid hn T)
      (MultiplexedTransmission.messages_bound c _ _ valid _)
```

#### compiledEIG_entries_le

Substitute the concrete whole-packet EIG protocol and f+1 complete windows. The cost concerns outer tagged reports, each of which may contain a structured EIG message.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L158)

```lean
/-- Report entries of the actual compiled whole-packet EIG through its first
f+1 windows. The traffic bound holds for every physical fault pattern. -/
theorem compiledEIG_entries_le (d : Bool) (c : Config n f) (r : Run n (PhysicalMessage n))
    (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n) :
    entries (masked c.edge (compiledEIG d c)) r ((f + 1) * windowLength n) ≤
      (f + 1) * windowBound n f :=
  entries_complete_windows_le (eigProtocol d f) c r valid hn (f + 1)
```

#### compiledEIG_traffic_and_decision

A good process observes its EIG decision at (f+1)(n−1) on valid, internally disjoint routes when the run stays within the fault budget. The cost accumulated through that same instant obeys the finite-horizon bounds.

[Lean source](../DistributedAlgorithms/WindowTraffic.lean#L166)

```lean
/-- At the same physical boundary a good observer has its EIG decision under
the delivery hypotheses. The counted horizon ends at this observation. -/
theorem compiledEIG_traffic_and_decision (d : Bool) (c : Config n f)
    (r : Run n (PhysicalMessage n)) (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c) (hn : 2 ≤ n)
    (budget : faultCount r ≤ f) (q : Fin n) (hq : r.good q = true) :
    let K := masked c.edge (compiledEIG d c)
    let H := (f + 1) * windowLength n
    let v := inducedRun (eigProtocol d f) c r
    entries K r H ≤ (f + 1) * windowBound n f ∧
      observe K r H q = some (ByzantineTree.wholeDecision d f v.input v.good (wholeWire v) q) :=
  ⟨compiledEIG_entries_le d c r valid hn,
    compiledEIG_at_deadline d c valid disjoint r hn budget q hq⟩
```

<a id="encoded-traffic"></a>

## §6.5 · Encoded traffic · How many bits does a forwarded report cost?

Take the line 0–1–2. Give each ordered pair three route tags on its line path. These coincident routes make bundling easy to see. The traffic theorem requires valid paths and applies to this example. The separate fault-tolerant decision theorem requires internal disjointness. The table compares two runs. In the first, every virtual send has an empty payload and all three processes are honest. In the second, virtual senders stay silent. Process 0 injects copies with the same tag, and process 1 forwards the first matching nine-bit payload on each scheduled route. Run lake build and then python3 checks/encoded_traffic_reference.py to reproduce the bit strings and totals.

| Physical rounds completed | All honest, empty payloads (bits) | Faulty 0, honest relays (bits) |
| --- | --- | --- |
| 0 | 0 | 0 |
| 1 | 148 | 0 |
| 2 | 198 | 79 |
| 3 | 346 | 79 |
| 4 | 396 | 158 |

After the first two hops the all-honest case has sent 24 reports in six envelopes. Each report costs eight bits, and each envelope adds one stop bit. In the second run, the three nine-bit reports forwarded on port 1→2 cost 3 × (8 + 18) + 1 = 79 bits. The second window repeats the injection and the relay, bringing the total to 158 bits.

#### field

Write the low bit first, then divide the index by two. A single route can use width zero because its only index is 0.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L26)

```lean
/-- Fixed width, least significant bit first. -/
def field : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => (x % 2 == 1) :: field k (x / 2)
```

#### encode

An empty list produces silence. For a nonempty list, mark each report, encode its three tags and its payload, and finish the envelope with one stop bit.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L77)

```lean
/-- The final stop bit is present exactly when there is at least one report. -/
def encode (xs : List (Packet M)) : List Bool :=
  if xs.isEmpty then [] else body rep w v xs
```

#### decode_encode

When the tags fit their fields, decoding returns every tag and represented payload in order, with duplicates preserved. Injectivity of the payload representation distinguishes the original values.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L135)

```lean
/-- Left inverse on bounded tags, preserving order and multiplicity. The
embedding's injectivity then uniquely determines each original payload. -/
theorem decode_encode (xs : List (Packet M)) (fits : ∀ a ∈ xs, Fits w v a) :
    decode w v (encode rep w v xs) = some (xs.map (represented rep)) := by
  cases xs with
  | nil => rfl
  | cons a xs => exact readBody_body _ _ _ _ fits _ (body_long rep w v (a :: xs))
```

#### goodPort_fits

Every report in an honest output is formed from a finite virtual source, destination and scheduled route index. The preceding physical sender may have supplied arbitrary numeric tags.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L169)

```lean
/-- Even for an arbitrary cache, the local send rule regenerates all tags
from finite indices. No bounds on the Byzantine input lists are needed. -/
theorem goodPort_fits (width : Widths n f) (rho : Nat) (p q : Fin n) (a : Packet M)
    (mem : a ∈ goodPort (masked c.edge (compiled P c)) r rho p q) :
    Fits width.w width.v a := by
  unfold goodPort at mem
  split at mem
  · simp only [masked, compiled] at mem
    split at mem
    · change a ∈ unwrap (wrap _) at mem
      rw [unwrap_wrap] at mem
      exact localSend_fits c width _ _ _ _ a mem
    · contradiction
  · contradiction
```

#### decode_goodPort

Apply the tag bound and round-trip theorem to the list emitted on the masked physical port in its real pre-transition state.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L184)

```lean
/-- Every actual counted port, including a relay, can be decoded losslessly
on represented payload bits. -/
theorem decode_goodPort (width : Widths n f) (rho : Nat) (p q : Fin n) :
    let xs := goodPort (masked c.edge (compiled P c)) r rho p q
    decode width.w width.v (encode rep width.w width.v xs) = some (xs.map (represented rep)) :=
  decode_encode _ _ _ _ (goodPort_fits P c r width rho p q)
```

#### encode_length

A nonempty list contributes a single closing bit. Every entry contributes two framing bits, two node fields, one route field, and twice its represented payload length.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L217)

```lean
/-- A nonempty frame pays one final stop. Each report pays its own continuation,
three fields, payload terminator, and two bits per represented payload bit. -/
theorem encode_length (xs : List (Packet M)) :
    (encode rep w v xs).length =
      (!xs.isEmpty).toNat + xs.length * (2 + 2 * w + v) + payloadLength rep xs * 2 := by
  cases xs with
  | nil => simp [encode, payloadLength]
  | cons a xs => exact body_length rep w v _
```

#### bits

Sum the lengths of the actual encoded honest port outputs up to the specified physical boundary. The initial count is zero.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L235)

```lean
/-- Executable count of actual encoded output bits over [0,H). Use the masked
physical protocol for K. The counter measures the encoder's result on each list. -/
def bits (H : Nat) := prefixTotal K r (fun xs => (encode rep w v xs).length) H
```

#### payloadBits

Sum the original represented lengths in the same port lists before adding any delimiters. The sum includes data forwarded by honest relays.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L239)

```lean
/-- Total unframed payload length over the same good physical sends. -/
def payloadBits (H : Nat) := prefixTotal K r (payloadLength rep) H
```

#### bits_eq

Apply the per-envelope identity to each port and round. One shared terminator per nonempty envelope explains why charging it once per report would overcount.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L270)

```lean
/-- Exact at every prefix, including silence, partial windows and resets. -/
theorem bits_eq (H : Nat) :
    bits rep w v K r H = envelopes K r H + entries K r H * (2 + 2 * w + v) +
      payloadBits rep K r H * 2 := by
  simp only [bits, encode_length, prefix_add, prefix_mul, prefix_entries, prefix_envelopes,
    payloadBits]
```

#### PayloadBound

The length premise quantifies over each report actually emitted by an honest sender before the horizon. A bound on honest virtual sends alone leaves open the size of forwarded data.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L277)

```lean
/-- The size premise covers every report actually transmitted by a good node,
including data first injected by a faulty predecessor. -/
def PayloadBound (H B : Nat) : Prop :=
  ∀ rho < H, ∀ p q, ∀ a ∈ goodPort K r rho p q, (rep a.payload).length ≤ B
```

#### bits_complete_windows_le

Combine the exact bit identity with the earlier bounds on entries and envelopes. For a maximum represented payload length b, the payload contribution per report is at most 2b.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L323)

```lean
/-- Bit budget through R complete windows, for a decodable choice of widths
and a payload bound on this prefix. Route disjointness is unnecessary. -/
theorem bits_complete_windows_le (width : Widths n f) (valid : MultiplexedTransmission.Valid c)
    (hn : 2 ≤ n) (R B : Nat)
    (small : PayloadBound rep (masked c.edge (compiled P c)) r (R * windowLength n) B) :
    let K := masked c.edge (compiled P c)
    let H := R * windowLength n
    bits rep width.w width.v K r H ≤ H * n * (n - 1) +
      R * windowBound n f * (2 + 2 * width.w + width.v + 2 * B) := by
  dsimp only
  let K := masked c.edge (compiled P c)
  let H := R * windowLength n
  have env := envelopes_le_ports K r H
  have ent := entries_complete_windows_le P c r valid hn R
  have pay := payloadBits_le rep K r H B small
  rw [bits_eq]
  calc
    _ ≤ H * (n * (n - 1)) + entries K r H * (2 + 2 * width.w + width.v) +
        (entries K r H * B) * 2 :=
      Nat.add_le_add (Nat.add_le_add_right env _) (Nat.mul_le_mul_right _ pay)
    _ = H * n * (n - 1) + entries K r H * (2 + 2 * width.w + width.v + 2 * B) := by
      rw [Nat.add_assoc, Nat.mul_assoc _ B 2, Nat.mul_comm B 2, ← Nat.mul_add, Nat.mul_assoc H]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ ent) _
```

#### compiledEIG_bits_le

Use the concrete EIG protocol and f+1 complete windows. The representation and the bound on its lengths are explicit arguments, including for forwarded EIG bundles.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L351)

```lean
/-- Physical bits through the first f+1 EIG windows. The count applies to
every fault pattern satisfying the stated bound on transmitted payload sizes. -/
theorem compiledEIG_bits_le (d : Bool) (c : Config n f) (r : Run n (PhysicalMessage n))
    (rep : Message n ↪ List Bool) (width : Widths n f) (B : Nat)
    (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n)
    (small : PayloadBound rep (masked c.edge (compiledEIG d c)) r ((f + 1) * windowLength n) B) :
    let H := (f + 1) * windowLength n
    bits rep width.w width.v (masked c.edge (compiledEIG d c)) r H ≤ H * n * (n - 1) +
      (f + 1) * windowBound n f * (2 + 2 * width.w + width.v + 2 * B) :=
  bits_complete_windows_le rep (eigProtocol d f) c r width valid hn (f + 1) B small
```

#### compiledEIG_bits_and_decision

Under the delivery and fault assumptions, an honest observer sees the EIG decision at the same physical boundary through which the bit bound has been proved. Later windows may send again.

[Lean source](../DistributedAlgorithms/EncodedTraffic.lean#L362)

```lean
/-- At the concrete EIG deadline the size hypothesis is on this run's actual
reports. Arbitrary EIG bundles have no assumed type-wide size limit. Decision
uses the usual extra delivery hypotheses and does not terminate the count by itself. -/
theorem compiledEIG_bits_and_decision (d : Bool) (c : Config n f) (r : Run n (PhysicalMessage n))
    (rep : Message n ↪ List Bool) (width : Widths n f) (B : Nat)
    (valid : MultiplexedTransmission.Valid c) (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (budget : faultCount r ≤ f) (q : Fin n) (hq : r.good q = true)
    (small : PayloadBound rep (masked c.edge (compiledEIG d c)) r ((f + 1) * windowLength n) B) :
    let K := masked c.edge (compiledEIG d c)
    let H := (f + 1) * windowLength n
    let run := inducedRun (eigProtocol d f) c r
    bits rep width.w width.v K r H ≤ H * n * (n - 1) +
      (f + 1) * windowBound n f * (2 + 2 * width.w + width.v + 2 * B) ∧
      observe K r H q = some (ByzantineTree.wholeDecision d f run.input run.good (wholeWire run) q) :=
  ⟨compiledEIG_bits_le d c r rep width B valid hn small,
    compiledEIG_at_deadline d c valid disjoint r hn budget q hq⟩
```

<a id="compact-framing"></a>

## §6.5 · Report framing · Which bits can a physical port boundary save?

On the line 0–1–2, each ordered virtual channel uses three route tags on its single line path. Node and route fields are each two bits wide. Compare the two encodings on exactly the same ports for two windows. In the first run all three processes send empty payloads. In the second, the virtual protocol is silent and process 0 injects conflicting reports every round. In each window process 1 forwards the first matching nine-bit payload on each of the three routes. Only honest sends enter the totals.

| Physical rounds completed | All honest, original bits | All honest, compact bits | Faulty 0, original bits | Faulty 0, compact bits |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 | 0 |
| 1 | 148 | 126 | 0 | 0 |
| 2 | 198 | 168 | 79 | 75 |
| 3 | 346 | 294 | 79 | 75 |
| 4 | 396 | 336 | 158 | 150 |

After the first window the all-honest run carries 24 reports in six envelopes. Removing 24 continuation bits and six envelope stops saves 30 bits. The honest relay carries three reports in one envelope and saves four bits. The next window repeats the injection.

#### encode

Each record ends with the payload terminator. The port supplies the end of the frame.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L23)

```lean
/-- Concatenate the three tags and escaped, terminated payload of each report
in port order. An empty port contributes the empty bitstring. -/
def encode : List (Packet M) → List Bool
  | [] => []
  | a :: xs => reportData rep w v a ++ encode xs
```

#### decode

Parse three fixed-width tags and one terminated payload at a time. An incomplete final record makes the decoder fail.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L59)

```lean
/-- Parse to the supplied frame end. A partial field or unfinished payload
fails the whole frame. The inverse law assumes the original tags fit their
widths. The parser reads numeric fields and leaves protocol range checks to
the packet model. -/
def decode (bs : List Bool) : Option (List (Packet (List Bool))) :=
  readRecords w v bs.length bs
```

#### decode_encode

When the tags fit, decoding returns the represented payloads in their original order, including duplicates and empty payloads.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L84)

```lean
/-- A bounded-tag list round-trips to its ordered represented packets,
including duplicate reports and empty payloads. -/
theorem decode_encode (xs : List (Packet M)) (fits : ∀ a ∈ xs, Fits w v a) :
    decode w v (encode rep w v xs) = some (xs.map (represented rep)) := by
  apply readRecords_encode _ _ _ _ fits
  simp only [encode_length, Nat.mul_add, Nat.mul_one]
  omega
```

#### decode_goodPort

The compiler constructs each outgoing tag from finite channel indices, so the inverse applies to honest relays as well.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L96)

```lean
/-- Adequate widths cover every counted masked compiler port, including
reports regenerated by a good relay from its actual cache. -/
theorem decode_goodPort (width : Widths n f) (rho : Nat) (p q : Fin n) :
    let xs := goodPort (masked c.edge (compiled P c)) r rho p q
    decode width.w width.v (encode rep width.w width.v xs) = some (xs.map (represented rep)) :=
  decode_encode _ _ _ _ (EncodedTraffic.goodPort_fits P c r width rho p q)
```

#### decode_goodPort_eq_baseline

At the same masked physical port and round both decoders return the same ordered packets.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L103)

```lean
/-- Both wire representations recover the same packets on that port and round. -/
theorem decode_goodPort_eq_baseline (width : Widths n f) (rho : Nat) (p q : Fin n) :
    let xs := goodPort (masked c.edge (compiled P c)) r rho p q
    decode width.w width.v (encode rep width.w width.v xs) =
      EncodedTraffic.decode width.w width.v (EncodedTraffic.encode rep width.w width.v xs) :=
  (decode_goodPort rep P c r width rho p q).trans
    (EncodedTraffic.decode_goodPort rep P c r width rho p q).symm
```

#### encode_length

Each report contributes its three tags, one payload terminator and two bits per represented payload bit.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L29)

```lean
/-- Measured length of one complete frame, including one terminator per report. -/
theorem encode_length (xs : List (Packet M)) :
    (encode rep w v xs).length =
      xs.length * (1 + 2 * w + v) + payloadLength rep xs * 2 := by
  induction xs with
  | nil => simp [encode, payloadLength]
  | cons a xs ih =>
    simp only [encode, List.length_append, EncodedTraffic.reportData_length, ih,
      List.length_cons, Nat.succ_mul, payloadLength, List.map_cons, List.sum_cons, Nat.add_mul]
    omega
```

#### baseline_encode_length

Removing the per-report continuation and the final envelope stop saves one bit per record plus one for a nonempty frame.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L40)

```lean
/-- Exact saving on the same physical port, including an empty list. -/
theorem baseline_encode_length (xs : List (Packet M)) :
    (EncodedTraffic.encode rep w v xs).length =
      (encode rep w v xs).length + xs.length + (!xs.isEmpty).toNat := by
  rw [EncodedTraffic.encode_length, encode_length]
  simp only [Nat.mul_add, Nat.mul_one]
  omega
```

#### bits

Sum the lengths of actual compact bit strings on the counted honest physical ports before the horizon.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L117)

```lean
/-- Measure the candidate encoder on every goodPort list in rounds [0,H). -/
def bits (H : Nat) := prefixTotal K r (fun xs => (encode rep w v xs).length) H
```

#### bits_eq

Multiply report count by the tag-and-terminator cost, then add twice the sum of represented payload lengths.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L120)

```lean
/-- Each entry pays for its terminator and tags. Each represented payload bit
contributes two bits, including when it came from a faulty predecessor. -/
theorem bits_eq (H : Nat) :
    bits rep w v K r H =
      entries K r H * (1 + 2 * w + v) + payloadBits rep K r H * 2 := by
  simp only [bits, encode_length, EncodedTraffic.prefix_add, EncodedTraffic.prefix_mul,
    EncodedTraffic.prefix_entries, payloadBits]
```

#### baseline_bits_eq

Across the same sends, the baseline pays one extra bit for every report and one for every nonempty envelope.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L128)

```lean
/-- At any physical prefix the baseline additionally pays for each report's
continuation bit and each nonempty envelope's stop bit. -/
theorem baseline_bits_eq (H : Nat) :
    EncodedTraffic.bits rep w v K r H = bits rep w v K r H + entries K r H + envelopes K r H := by
  rw [EncodedTraffic.bits_eq, bits_eq]
  simp only [Nat.mul_add, Nat.mul_one]
  omega
```

#### bits_lt_baseline_iff

The compact cost is strictly lower precisely when the prefix contains at least one honest report.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L136)

```lean
theorem bits_lt_baseline_iff (H : Nat) :
    bits rep w v K r H < EncodedTraffic.bits rep w v K r H ↔ 0 < entries K r H := by
  rw [baseline_bits_eq]
  have := envelopes_le_entries K r H
  omega
```

#### bits_of_silent

A prefix with zero report entries costs zero in both encodings. This includes the zero-round prefix.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L160)

```lean
/-- Both encoders cost zero on a silent prefix, including the empty prefix. -/
theorem bits_of_silent (H : Nat) (silent : entries K r H = 0) :
    bits rep w v K r H = 0 ∧ EncodedTraffic.bits rep w v K r H = 0 := by
  have compact := (bits_eq_zero_iff rep w v K r H).2 silent
  have := envelopes_le_entries K r H
  rw [baseline_bits_eq]
  omega
```

#### bits_complete_windows_le

The bound assumes valid routes, at least two nodes and a payload limit on all honest sends in the prefix, including relays.

[Lean source](../DistributedAlgorithms/CompactTraffic.lean#L170)

```lean
/-- Through R complete windows, B bounds represented payloads on every
actual honest send, including relays. Valid routes suffice for the entry bound. -/
theorem bits_complete_windows_le [DecidableEq M] (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (width : Widths n f) (valid : MultiplexedTransmission.Valid c)
    (hn : 2 ≤ n) (R B : Nat)
    (small : PayloadBound rep (masked c.edge (compiled P c)) r (R * windowLength n) B) :
    let K := masked c.edge (compiled P c)
    let H := R * windowLength n
    bits rep width.w width.v K r H ≤ R * windowBound n f * (1 + 2 * width.w + width.v + 2 * B) := by
  dsimp only
  let K := masked c.edge (compiled P c)
  let H := R * windowLength n
  have pay := EncodedTraffic.payloadBits_le rep K r H B small
  have ent := entries_complete_windows_le P c r valid hn R
  rw [bits_eq]
  calc
    _ ≤ entries K r H * (1 + 2 * width.w + width.v) + (entries K r H * B) * 2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ pay) _
    _ = entries K r H * (1 + 2 * width.w + width.v + 2 * B) := by
      rw [Nat.mul_assoc _ B 2, Nat.mul_comm B 2, ← Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_right _ ent
```

<a id="early-stopping"></a>

## Exercise 6.30 · Early decision · How can two survivors decide in different rounds?

Four processes flood inputs 1, 0, 0, 0 with default 0 and budget f = 3. All messages arrive in round 1. In round 2 process 0 crashes after sending only to process 1. The following rows show each survivor’s local missing count and latched decision. A dash means the process has yet to decide.

| Completed rounds | Process 1: missing / decision | Process 2: missing / decision | Process 3: missing / decision |
| --- | --- | --- | --- |
| 1 | 0 / — | 0 / — | 0 / — |
| 2 | 0 / 0 | 1 / — | 1 / — |
| 3 | 1 / 0 | 1 / 0 | 1 / 0 |

At round 2, process 1 received every peer packet and can decide. The other survivors first pass the test at round 3. Everyone has already learned both inputs, so the shared decision is the default 0. Process 1 keeps sending in round 3.

#### localCandidate

Count absent peers, exclude the local port, and choose from the updated FloodSet only when the early test or configured deadline is reached.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L31)

```lean
/-- The local update can decide using the clock, its failure bound and its inbox.
It applies FloodSet's singleton/default rule to the updated local set. -/
def localCandidate (default : V) (f r : Nat) (q : Fin n) (own : List V)
    (received : Fin n → Option (List V)) : Option V :=
  if missingCount q received + 2 ≤ r ∨ r = f + 1 then
    some (decideValue default (update own received))
  else none
```

#### observe

Once a value enters the decision register it survives every subsequent update and crash.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L49)

```lean
/-- Latch the first candidate, including when the process subsequently stops. -/
def observe (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (default : V) (f : Nat) :
    (r : Nat) → (q : Fin n) → Option V
  | 0, _ => none
  | t + 1, q => (observe x s g default f t q).or (event x s g default f (t + 1) q)
```

#### clean_before_of_missing

A crash in each earlier round would contribute a distinct missing peer. The local threshold rules that out.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L104)

```lean
/-- If all `t` previous rounds had crashes, their distinct round numbers would
all occur among the crash times of the missing peers on this update. -/
theorem clean_before_of_missing (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (t : Nat) (q : Fin n) (alive : live s (t + 1) q = true)
    (ready : missingCount q (inbox x s g t q) + 2 ≤ t + 1) :
    ∃ c < t, ∀ p, s p ≠ some c := by
  apply Classical.byContradiction
  intro noClean
  let peers := missingSenders q (inbox x s g t q)
  have covered : List.range t ⊆ peers.filterMap s := by
    intro k hk
    have earlier := List.mem_range.mp hk
    by_cases hit : ∃ p, s p = some k
    · obtain ⟨p, crash⟩ := hit
      exact List.mem_filterMap.mpr ⟨p, earlier_crash_missing x s g alive crash earlier, crash⟩
    · exact False.elim (noClean ⟨k, earlier, fun p hp => hit ⟨p, hp⟩⟩)
  have lower := List.nodup_range.length_le_of_subset covered
  simp only [List.length_range] at lower
  have upper := List.length_filterMap_le s peers
  change peers.length + 2 ≤ t + 1 at ready
  omega
```

#### membership_across_times

After the clean round every live holder has the same values even when the two observations occur in different rounds.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L161)

```lean
/-- Each holder need only be alive at its own observation. The two boundaries
can occur in either order, with further crashes between them. -/
theorem membership_across_times (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    {c : Nat} (clean : ∀ p, s p ≠ some c) {r z : Nat} (hr : c < r) (hz : c < z)
    (p q : Fin n) (hp : live s r p = true) (hq : live s z q = true) (a : V) :
    a ∈ run x s g r p ↔ a ∈ run x s g z q :=
  (after_clean_union x s g clean hr p hp a).trans (after_clean_union x s g clean hz q hq a).symm
```

#### event_agreement

The earlier candidate has a clean round in its past. Both receivers have the same learned values at their respective decision boundaries.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L187)

```lean
/-- The earlier of the two candidates already has a clean round in its past.
Both sets therefore contain exactly the same values. -/
theorem event_agreement (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) {f : Nat} (budget : (events s).length ≤ f) {p q : Fin n} {r z : Nat} {a b : V}
    (first : event x s g default f r p = some a) (second : event x s g default f z q = some b) :
    a = b := by
  obtain ⟨hp, va, c, hc, cleanC⟩ := event_after_clean x s g default budget first
  obtain ⟨hq, vb, k, hk, cleanK⟩ := event_after_clean x s g default budget second
  have sets (v : V) : v ∈ run x s g r p ↔ v ∈ run x s g z q := by
    by_cases order : r ≤ z
    · exact membership_across_times x s g cleanC hc (Nat.lt_of_lt_of_le hc order) p q hp hq v
    · exact membership_across_times x s g cleanK (by omega) hk p q hp hq v
  exact va.symm.trans ((StoppingConsensus.decideValue_ext default sets).trans vb)
```

#### agreement

Trace each latch to its first local event. The earlier event certifies the set used by both decisions, including a decision before a later crash.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L240)

```lean
/-- Uniform agreement for observations at unrelated times, including observations
of a frozen decision register. Neither decider needs to be a permanent survivor. -/
theorem agreement (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) {f : Nat} (budget : (events s).length ≤ f) {p q : Fin n} {r z : Nat} {a b : V}
    (first : observe x s g default f r p = some a) (second : observe x s g default f z q = some b) :
    a = b := by
  obtain ⟨_, _, ha, _⟩ := first_event_of_observe x s g default first
  obtain ⟨_, _, hb, _⟩ := first_event_of_observe x s g default second
  exact event_agreement x s g default budget ha hb
```

#### unanimous_validity

When every input is the same, any decision returns that input.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L250)

```lean
theorem unanimous_validity (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default val : V) (uniform : ∀ p, x p = val) {f r : Nat} {q : Fin n} {a : V}
    (decided : observe x s g default f r q = some a) : a = val := by
  obtain ⟨k, _, candidate, _⟩ := first_event_of_observe x s g default decided
  cases k with
  | zero => simp [event] at candidate
  | succ t =>
    obtain ⟨alive, _, value⟩ := (event_succ_iff x s g default f t q a).mp candidate
    have valid := StoppingConsensus.unanimous_validity x s g default val uniform t q alive
    exact value.symm.trans (by simpa [StoppingConsensus.decision, alive] using valid)
```

#### zero_crash_decision

With no crashes the first decision is at boundary one when f is zero and boundary two when f is positive.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L296)

```lean
/-- With zero crashes the first decision is exactly at boundary 1 for `f = 0`
and exactly at boundary 2 for positive `f`. -/
theorem zero_crash_decision (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (zero : (events s).length = 0) (q : Fin n) :
    (∀ r < min 2 (f + 1), observe x s g default f r q = none) ∧
    ∃ a, ∀ r ≥ min 2 (f + 1), observe x s g default f r q = some a := by
  constructor
  · intro r hr
    apply (observation_none_iff x s g default f r q).mpr
    intro k hk
    cases k with
    | zero => rfl
    | succ t =>
      cases he : event x s g default f (t + 1) q with
      | none => rfl
      | some a =>
        obtain ⟨_, ready, _⟩ := (event_succ_iff x s g default f t q a).mp he
        omega
  · have survives : s q = none := by
      cases hs : s q with
      | none => rfl
      | some k =>
        have mem : k ∈ events s := List.mem_filterMap.mpr ⟨q, List.mem_finRange q, hs⟩
        simp [List.length_eq_zero_iff.mp zero] at mem
    simpa only [zero, Nat.zero_add] using termination x s g default f q survives
```

#### termination

Every missing peer is among the processes that actually crash. At d + 2 the local test must pass unless the configured deadline has already latched a decision.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L276)

```lean
theorem termination (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (q : Fin n) (survives : s q = none) :
    ∃ a, ∀ r ≥ min ((events s).length + 2) (f + 1), observe x s g default f r q = some a := by
  let limit := min ((events s).length + 2) (f + 1)
  have atLimit := event_at_deadline x s g default f q (by simp [live, survives])
  cases seen : observe x s g default f limit q with
  | none =>
    have absent := (observation_none_iff x s g default f limit q).mp seen limit (Nat.le_refl _)
    rw [atLimit] at absent
    contradiction
  | some val => exact ⟨val, fun _ later => observation_irrevocable x s g default later seen⟩
```

#### early_stopping_consensus

With d actual crashes and d ≤ f < n, every permanent survivor has the same decision by min(d + 2, f + 1). Every latched decision in the run agrees with it.

[Lean source](../DistributedAlgorithms/EarlyStopping.lean#L322)

```lean
/-- Under `d ≤ f < n` a permanent survivor witnesses the common value. Every
survivor has it by the additive deadline, and every latched value agrees with it. -/
theorem early_stopping_consensus (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (budget : (events s).length ≤ f) (lt : f < n) :
    ∃ a, (∃ q, s q = none) ∧
      (∀ q, s q = none → ∀ r ≥ min ((events s).length + 2) (f + 1),
        observe x s g default f r q = some a) ∧
      (∀ q r b, observe x s g default f r q = some b → b = a) := by
  obtain ⟨p, hp⟩ := StoppingConsensus.exists_nonfaulty s budget lt
  obtain ⟨a, done⟩ := termination x s g default f p hp
  have reference := done _ (Nat.le_refl _)
  have uniform {q r b} (seen : observe x s g default f r q = some b) : b = a :=
    agreement x s g default budget seen reference
  refine ⟨a, ⟨p, hp⟩, ?_, fun _ _ _ => uniform⟩
  intro q hq r hr
  obtain ⟨b, atTime⟩ := termination x s g default f q hq
  have seen := atTime r hr
  exact seen.trans (congrArg some (uniform seen))
```

<a id="byzantine-early-decision"></a>

## Exercise 6.30 · Byzantine agreement · How can one process decide while its peers keep voting?

Take four processes with fault budget one. Process 0 is the first king and can send different reports to each recipient. Processes 1 and 2 start at 0, process 3 at 1. The table shows the end of each three-round phase. Each cell gives the number of true flags and the decision held by that receiver. The rows come from case 1, input mask 8, of ByzantineEarlyTrace.lean.

| Completed round | Process 1 | Process 2 | Process 3 |
| --- | --- | --- | --- |
| 3 | 3 / 0 | 2 / — | 2 / — |
| 6 | 3 / 0 | 3 / 0 | 4 / 0 |

Process 1 decides with three flags. Each peer sees two, enough to keep its own plurality 0. All three therefore enter phase two with estimate 0. Process 1 continues sending, and all three hold decision 0 by round six. At round 6 all three honest senders vote true. Faulty sender 0 also reports true to process 3 alone, giving the three receivers counts of 3, 3 and 4. In the separate faultyKing example in ByzantineEarly.lean, sender 0 goes silent after round 3, giving counts of 3, 3 and 3.

#### broadcast

Each sender reports its local vote. The king includes its proposal, computed from the second-round inbox.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L133)

```lean
/-- The honest broadcast is determined before any third-round port is read. -/
def broadcast (s : Fin n) : ThirdReport V :=
  ⟨some (h.vote s), if s = h.king then some (h.proposal s) else none⟩
```

#### flagCount_bounds

Every receiver sees all honest true votes. Faulty senders can add at most one true flag each to a receiver’s count.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L172)

```lean
theorem flagCount_bounds (q : Fin n) :
    h.honestTrue ≤ h.flagCount q ∧ h.flagCount q ≤ h.honestTrue + faultCount h.quorum.good := by
  constructor
  · apply List.countP_mono_left
    intro s _ hs
    obtain ⟨good, voted⟩ := Bool.and_eq_true_iff.mp hs
    exact (h.flag_of_good q s good).trans voted
  · have upper (ids : List (Fin n)) : ids.countP (h.flag q) ≤
        ids.countP (fun s => h.quorum.good s && h.vote s) +
        ids.countP (fun s => !(h.quorum.good s)) := by
      induction ids with
      | nil => simp
      | cons s ids ih =>
        cases hg : h.quorum.good s with
        | false => cases hb : h.flag q s <;> simp [hg, hb] <;> omega
        | true => cases hv : h.vote s <;> simp [hg, h.flag_of_good q s hg, hv] <;> omega
    exact upper _
```

#### strong_flags

From n − f true flags at one receiver, at least n − f − d are honest. Every receiver therefore sees at least f + 1 true flags.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L197)

```lean
/-- At the higher threshold at least `n - f - d` good senders voted true.
They carry every receiver over the lower threshold. -/
theorem strong_flags (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    (q : Fin n) (strong : n - h.f ≤ h.flagCount q) :
    n - h.f - faultCount h.quorum.good ≤ h.honestTrue ∧
      h.f + 1 ≤ h.honestTrue ∧ ∀ r, h.f + 1 ≤ h.flagCount r := by
  have upper := (h.flagCount_bounds q).2
  have enough : h.f + 1 ≤ h.honestTrue := by omega
  exact ⟨by omega, enough, fun r => Nat.le_trans enough (h.flagCount_bounds r).1⟩
```

#### event_aligns

If one receiver counts n − f flags, every honest receiver sees enough truthful flags to adopt the common plurality even when the king equivocates.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L223)

```lean
/-- One local event fixes every good receiver's new estimate in this phase,
even when the king sends different proposals to different receivers. -/
theorem event_aligns (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    {q : Fin n} {v : V} (emitted : h.event q = some v) (r : Fin n) : h.nextValue r = v := by
  obtain ⟨strong, adopted⟩ := (h.event_eq_some q v).mp emitted
  have retain := (h.strong_flags size budget q strong).2.2
  obtain ⟨w, all⟩ := h.common_plurality size budget q (retain q)
  have kept (s : Fin n) : h.nextValue s = w := by
    change (if h.f + 1 ≤ h.flagCount s then h.proposal s else h.kingMessage s) = w
    simp [retain s, proposal, all]
  exact (kept r).trans ((kept q).symm.trans adopted)
```

#### honest_king_aligns

Its proposal is the same everywhere. Any receiver that overrides the proposal has enough evidence that its own plurality equals that proposal.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L214)

```lean
theorem honest_king_aligns (size : 3*h.f < n) (budget : faultCount h.quorum.good ≤ h.f)
    (hk : h.quorum.good h.king = true) (q : Fin n) : h.nextValue q = h.proposal h.king := by
  change (if h.f + 1 ≤ h.flagCount q then h.proposal q else h.kingMessage q) = _
  split
  · rename_i retain
    obtain ⟨v, all⟩ := h.common_plurality size budget q retain
    simp [proposal, all]
  · exact h.kingMessage_of_good q hk
```

#### decision_permanent

The decision register keeps its first value on subsequent updates. The physical clock maps three rounds to one completed phase.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L332)

```lean
theorem decision_permanent (e : Execution n V) (f : Nat) {t u : Nat} {q : Fin n} {v : V}
    (later : t ≤ u) (seen : decision e f t q = some v) : decision e f u q = some v :=
  latch_persists e f (Nat.div_le_div_right later) seen
```

#### agreement

Carry two decision observations to a common later phase. Each observation forces the same honest estimate there.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L360)

```lean
/-- Good decisions agree even when the two observation times differ. -/
theorem agreement (e : Execution n V) {f : Nat} (size : 3*f < n) (budget : faultCount e.good ≤ f)
    {q r : Fin n} (hq : e.good q = true) (hr : e.good r = true) {t u : Nat} {v w : V}
    (left : decision e f t q = some v) (right : decision e f u r = some w) : v = w := by
  let p := max (t / 3) (u / 3)
  have l := latch_persists e f (show t / 3 ≤ p from Nat.le_max_left ..) left
  have r' := latch_persists e f (show u / 3 ≤ p from Nat.le_max_right ..) right
  exact (estimates_of_decision e size budget p hq l q hq).symm.trans
    (estimates_of_decision e size budget p hr r' q hq)
```

#### validity

Starting with a common honest input makes each honest vote true. All honest decisions equal that input, including those observed at later times.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L392)

```lean
theorem validity (e : Execution n V) {f : Nat} (size : 3*f < n) (budget : faultCount e.good ≤ f)
    (v : V) (same : ∀ s, e.good s = true → e.input s = v) {q : Fin n} (hq : e.good q = true)
    {t : Nat} {w : V} (seen : decision e f t q = some w) : w = v :=
  agreement e size budget hq hq seen (honest_unanimity e size budget v same q hq 3 (by decide))
```

#### first_good_king

The first d + 1 scheduled identities are distinct. At most d can be faulty.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L57)

```lean
theorem first_good_king [NeZero n] (good : Fin n → Bool) {f : Nat}
    (budget : faultCount good ≤ f) (lt : f < n) :
    ∃ p ≤ faultCount good, good (cyclicKing n p) = true := by
  apply Classical.byContradiction
  intro no
  have sub : (List.range (faultCount good + 1)).map (cyclicKing n) ⊆
      (List.finRange n).filter (fun s => !(good s)) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, ?_⟩
    have hp' := List.mem_range.mp hp
    cases hg : good (cyclicKing n p) with
    | false => rfl
    | true => exact False.elim (no ⟨p, by omega, hg⟩)
  have bound := (first_kings_distinct (n := n) budget lt).length_le_of_subset sub
  simp only [List.length_map, List.length_range, ← List.countP_eq_length_filter] at bound
  change faultCount good + 1 ≤ faultCount good at bound
  omega
```

#### early_decision

An honest king aligns estimates, and the following unanimous phase sets every honest decision register. Each phase uses three rounds.

[Lean source](../DistributedAlgorithms/ByzantineEarly.lean#L397)

```lean
/-- By phase `d` a good king has aligned the estimates. The following phase
decides unanimously, so every good process has decided by round `3*(d+2)`.
Here `d` counts the actual faulty identities. -/
theorem early_decision (e : Execution n V) {f : Nat} (size : 3*f < n) (budget : faultCount e.good ≤ f) :
    ∃ v, (∀ q, e.good q = true → ∀ t ≥ 3*(faultCount e.good + 2), decision e f t q = some v) ∧
      (∀ q, e.good q = true → ∀ t w, decision e f t q = some w → w = v) := by
  obtain ⟨p, hp, hk⟩ := first_good_king e.good budget (by omega)
  let h := phaseAt e f p
  let v := h.proposal h.king
  have same (q : Fin n) (_ : e.good q = true) : (run e f (p+1))[q].estimate = v := by
    rw [run_estimate_succ]
    exact h.honest_king_aligns size budget hk q
  have doneBy (q : Fin n) (hq : e.good q = true) (t : Nat) (ht : 3*(faultCount e.good + 2) ≤ t) :
      decision e f t q = some v :=
    latch_persists e f (show p + 1 + 1 ≤ t / 3 by omega)
      (decided_after_unanimous e size budget (p+1) v same q hq)
  exact ⟨v, doneBy, fun q hq _ _ seen =>
    agreement e size budget hq hq seen (doneBy q hq _ (Nat.le_refl _))⟩
```

<a id="stopping-replay"></a>

## §§6.1, 6.7 · How can a crash force an honest Byzantine process to wait?

Run the same deterministic binary protocol twice. On the stopping side, a process follows the protocol until its crash transition, when only some outgoing packets may arrive. On the Byzantine side, mark every process that ever stops as faulty from the start. Give its outgoing ports exactly the peer deliveries from the stopping execution. Every permanent survivor starts with the same input in both runs, receives the same peer messages, and computes its own self message from its old state. Induction on the round gives equality of its state and decision observations at every boundary.

| Boundary t | Process | Stopping wire | Byzantine inbox | Stopping state | Byzantine state | Stopping event | First stopping decision |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | [–, 10, 6] | [5, 10, 6] | 15 | 15 | 1 | 1 |
| 1 | 1 | [6, –, 7] | [6, –, 7] | 7 | 7 | 1 | 1 |
| 1 | 2 | [–, 1, –] | [–, 1, –] | 1 | 1 | 1 | 1 |
| 2 | 0 | [–, 9, 2] | [4, 9, 2] | 15 | 14 | – | 1 |
| 2 | 1 | [–, –, 3] | [–, –, 3] | 6 | 6 | – | 1 |
| 2 | 2 | [–, 0, –] | [–, 0, 4] | 8 | 8 | – | 1 |

Three processes start with bits (1, 0, 1). The arrays list senders 0, 1, 2 on the transition out of t. A dash means no message or decision. Process 0 decides at boundary 1, then sends only to process 1 as it stops. At boundary 2 its stopping state is frozen at 15 while its Byzantine ghost reaches 14. Processes 1 and 2 retain matching states and remember their earlier decision. The trace uses a diagnostic protocol. The proof below quantifies over arbitrary deterministic binary protocols. Source: checks/StoppingReplayTrace.lean, case 1, input mask 5.

#### localInbox

The stopping wire has no loopback. The receiver calls its original send method on its own old state for that slot.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L23)

```lean
/-- Fill the self slot from the receiver's old state. Every other slot is
exactly the optional arrival on its incoming wire. -/
def localInbox (t : Nat) (q : Fin n) (own : S) (wire : Fin n → Option M)
    (p : Fin n) : Option M :=
  if p = q then P.send q q t own else wire p
```

#### adapter

Initialization, peer sends and decision clocks carry across directly. The adapter supplies the completed local inbox to the original update.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L29)

```lean
/-- Run the protocol on stopping links, with the original round and boundary clocks. -/
def adapter : Program n S M where
  init := P.init
  send t p q := P.send p q t
  next t q own wire := P.next q t own (localInbox P t q own wire)
  decide t q := P.decide q t
```

#### replay

Mark every identity that eventually stops as faulty. Its transcript copies actual stopping arrivals even in the rounds before its crash.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L36)

```lean
/-- Even before it stops, a statically bad sender replays the actual stopping
wire. On its crash transition this includes the fragment for each recipient. -/
def replay (e : Execution n) : ByzantineLower.Run n M where
  input := e.input
  good p := (e.stop p).isNone
  faultyWire t p q := arrival (adapter P) e t p q
```

#### replay_faultCount

The static mask counts each identity with a scheduled stop once, regardless of its stopping time or how many peers receive its final send.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L47)

```lean
@[simp] theorem replay_faultCount (e : Execution n) :
    ByzantineLower.faultCount (replay P e) = (stopped e.stop).length := by
  simp only [ByzantineLower.faultCount, replay, Option.not_isNone, List.countP_eq_length_filter,
    stopped]
```

#### replay_state

At a permanent survivor, the two initial states coincide. For the induction step, the survivor receives the same messages and invokes the same transition.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L67)

```lean
/-- At each boundary the induction compares states only at permanent survivors. -/
theorem replay_state (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    ByzantineLower.state P (replay P e) t q = (run (adapter P) e t q).state := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
      have alive : live e.stop (t+1) q = true := by simp [live, hq]
      calc
        _ = P.next q t (run (adapter P) e t q).state
            (localInbox P t q (run (adapter P) e t q).state (fun p => arrival (adapter P) e t p q)) := by
          rw [ByzantineLower.state_succ, funext (inbox_of_state P e t _ ih q hq), ih q hq]
        _ = _ := by simp [run, alive, StoppingRounds.advance, adapter, arrival]
```

#### replay_inbox

Self delivery uses local state. A surviving peer computes its send from matching states. A peer that will stop supplies the replayed stopping arrival.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L80)

```lean
/-- Slotwise equality includes the synthesized self message and all remote omissions. -/
theorem replay_inbox (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none)
    (p : Fin n) :
    ByzantineLower.inbox P (replay P e) t (ByzantineLower.state P (replay P e) t) q p =
      localInbox P t q (run (adapter P) e t q).state (fun i => arrival (adapter P) e t i q) p :=
  inbox_of_state P e t _ (replay_state P e t) q hq p
```

#### replay_observe

The same state and clock determine the same optional decision for every permanent survivor.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L87)

```lean
theorem replay_observe (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    ByzantineLower.observe P (replay P e) t q = event (adapter P) e t q := by
  simp [ByzantineLower.observe, replay_state P e t q hq, event, live, hq, adapter]
```

#### replay_seen

Search observations starting at boundary zero. The first present value equals the stopping latch even if later boundaries produce no event.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L91)

```lean
/-- The latch records the first present observation in the inclusive prefix, even
when the observer subsequently returns to silence or reports a different value. -/
theorem replay_seen (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    (run (adapter P) e t q).seen =
      (List.range (t+1)).findSome? (fun k => ByzantineLower.observe P (replay P e) k q) := by
  induction t with
  | zero =>
      rw [StoppingRounds.seen_zero, ← replay_observe P e 0 q hq, List.range_succ]
      simp
  | succ t ih =>
      rw [StoppingRounds.seen_succ, ih, ← replay_observe P e (t+1) q hq,
        List.range_succ (n := t+1), List.findSome?_append, List.findSome?_singleton]
```

#### replay_latch_none_iff

An empty latch at boundary t says every observation from 0 through t was empty. Inspecting just the final observation would lose earlier decisions.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L104)

```lean
theorem replay_latch_none_iff (e : Execution n) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    (run (adapter P) e t q).seen = none ↔
      ∀ k ≤ t, ByzantineLower.observe P (replay P e) k q = none := by
  simpa only [replay_observe P e _ q hq] using StoppingRounds.latch_none_iff (adapter P) e t q
```

#### survivor_termination

The Byzantine termination witness gives a time and bit for each permanent survivor of a budget-admissible stopping run.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L113)

```lean
theorem survivor_termination (solves : ByzantineLower.Solves P f) (e : Execution n)
    (budget : (stopped e.stop).length ≤ f) (q : Fin n) (hq : e.stop q = none) :
    ∃ t b, event (adapter P) e t q = some b := by
  obtain ⟨t, b, obs⟩ := (correct_replay P solves e budget).termination q ((replay_good_iff P e q).2 hq)
  exact ⟨t, b, (replay_observe P e t q hq).symm.trans obs⟩
```

#### survivor_agreement

For permanent survivors, two actual decisions agree even when the corresponding boundaries differ.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L119)

```lean
theorem survivor_agreement (solves : ByzantineLower.Solves P f) (e : Execution n)
    (budget : (stopped e.stop).length ≤ f) (p q : Fin n) (hp : e.stop p = none)
    (hq : e.stop q = none) (k l : Nat) (a b : Bool)
    (ha : event (adapter P) e k p = some a) (hb : event (adapter P) e l q = some b) :
    a = b :=
  (correct_replay P solves e budget).agreement p q ((replay_good_iff P e p).2 hp)
    ((replay_good_iff P e q).2 hq) k l a b ((replay_observe P e k p hp).trans ha)
    ((replay_observe P e l q hq).trans hb)
```

#### survivor_validity

Only the inputs of permanent survivors must coincide here. The conclusion constrains every decision of those survivors.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L128)

```lean
theorem survivor_validity (solves : ByzantineLower.Solves P f) (e : Execution n)
    (budget : (stopped e.stop).length ≤ f) (a : Bool)
    (unanimous : ∀ p, e.stop p = none → e.input p = a)
    (q : Fin n) (hq : e.stop q = none) (t : Nat) (b : Bool)
    (hb : event (adapter P) e t q = some b) : b = a :=
  (correct_replay P solves e budget).validity a
    (fun p good => unanimous p ((replay_good_iff P e p).1 good)) q
    ((replay_good_iff P e q).2 hq) t b ((replay_observe P e t q hq).trans hb)
```

#### stopping_solves

Agreement and termination concern survivors. In a fault-free unanimous execution all processes survive, so survivor validity supplies the required validity case.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L137)

```lean
/-- The §6.7 validity premise specializes survivor validity to the two fault-free
constant inputs. Its termination and agreement fields still quantify over stops. -/
theorem stopping_solves (solves : ByzantineLower.Solves P f) : StoppingRounds.Solves (adapter P) f where
  termination := survivor_termination P solves
  agreement := survivor_agreement P solves
  validity e a unanimous clean q t b hb := by
    have empty : stopped e.stop = [] := by simp [stopped, List.filter_eq_nil_iff, clean]
    have budget : (stopped e.stop).length ≤ f := by simp [empty]
    exact survivor_validity P solves e budget a (fun p _ => unanimous p) q (clean q) t b hb
```

#### byzantine_round_lower_bound

Apply the stopping lower bound when n ≥ f + 2. Its empty latch yields one honest Byzantine observer with no decision at any boundary through f.

[Lean source](../DistributedAlgorithms/StoppingReplay.lean#L147)

```lean
/-- One stopping-shaped Byzantine run has a good observer silent at every
boundary from initialization through `f`, inclusive. -/
theorem byzantine_round_lower_bound (hn : f+2 ≤ n) (solves : ByzantineLower.Solves P f) :
    ∃ (e : Execution n) (q : Fin n), ByzantineLower.faultCount (replay P e) ≤ f ∧
      (replay P e).good q = true ∧ ∀ k ≤ f, ByzantineLower.observe P (replay P e) k q = none := by
  obtain ⟨e, q, budget, hq, empty⟩ :=
    StoppingRounds.stopping_round_lower_bound (adapter P) hn (stopping_solves P solves)
  exact ⟨e, q, (replay_faultCount P e) ▸ budget, (replay_good_iff P e q).2 hq,
    (replay_latch_none_iff P e f q hq).1 empty⟩
```

<a id="stopping-prefix"></a>

## §6.1 · Exercise 6.1 · Why must a decision before a crash respect unanimous inputs?

Suppose every process starts with the same bit and process q decides at boundary h. Keep every crash on transitions before h, including its partial sends. Cancel every crash scheduled for transition h or later. All arrivals on earlier transitions stay the same, so every process has the same local state, first-decision record and decision observation through h. In the extension, q survives forever. The fault count can only fall, and every survivor still has the common input. Applying Byzantine validity to the replay of this extension determines the value q already decided in the original run. A first decision recorded after a crash can be traced back to such a live boundary.

| Boundary | Live (original) | Live (extended) | State (original) | State (extended) | Event (original) | Event (extended) | First decision (original) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 4 | 4 | – | – | – |
| 1 | 1 | 1 | 6 | 6 | 0 | 0 | 0 |
| 2 | 0 | 1 | 6 | 14 | – | – | 0 |

The table follows process 2 for inputs (1, 0, 1) and cutoff h = 1. Process 0 crashes on transition 0 and sends only to process 1. Process 2 decides 0 at boundary 1. In the original run it then crashes, sending only to process 0. In the extension it stays alive. Its state diverges at boundary 2, and its first decision remains 0. State is the sum of inbox values, including the local self message. This diagnostic protocol illustrates the prefix. The theorem assumes a solving Byzantine protocol. A dash denotes no event or record. Data from checks/StoppingPrefixTrace.lean, case 2, input mask 5.

#### extend

Retain the input and partial-send pattern. Remove each planned crash whose transition number is at least h.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L25)

```lean
/-- Keep exactly the crashes on transitions before boundary `h`, with their
original partial sends. The input and fragment functions are copied verbatim. -/
def extend (e : Execution n) (h : Nat) : Execution n :=
  { e with stop := fun p => (e.stop p).filter (· < h) }
```

#### extend_survivor_iff

An identity survives forever in the extension exactly when it is alive at the cutoff. A crash on transition h still permits a decision at boundary h.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L34)

```lean
theorem extend_survivor_iff (e : Execution n) (h : Nat) (p : Fin n) :
    (extend e h).stop p = none ↔ live e.stop h p = true := by
  cases hs : e.stop p with
  | none => simp [extend, live, hs]
  | some k => simp [extend, live, hs]
```

#### extend_fault_count_le

Canceling future crashes can only reduce the number of identities that ever stop.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L40)

```lean
theorem extend_fault_count_le (e : Execution n) (h : Nat) :
    (stopped (extend e h).stop).length ≤ (stopped e.stop).length := by
  simp only [stopped, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro p _ hp
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hp
  exact Option.isSome_iff_exists.mpr ⟨k, ((extend_stop_some_iff e h p k).mp hk).1⟩
```

#### run_extend

Induct on the boundary. For every process, the local state and first-decision record match through h, including records frozen by earlier crashes.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L70)

```lean
/-- Equality of the entire local record compares both state and first-decision
latch at every identity, including a process already frozen before `j`. -/
theorem run_extend (e : Execution n) (h j : Nat) (hj : j ≤ h) :
    run A (extend e h) j = run A e j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have before : j < h := hj
    funext q
    simp only [run, ih (Nat.le_of_lt before), live_extend e h (j+1) hj,
      StoppingRounds.slot, emitted_extend e h j before]
```

#### arrival_extend

At transition j < h the receiver obtains exactly the same optional message on each peer port. A partial send at h itself can change.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L86)

```lean
theorem arrival_extend (e : Execution n) (h j : Nat) (hj : j < h) (p q : Fin n) :
    arrival A (extend e h) j p q = arrival A e j p q := by
  simp only [arrival, StoppingRounds.slot, emitted_extend e h j hj,
    run_extend A e h j (Nat.le_of_lt hj)]
```

#### event_extend

At every boundary j ≤ h the two executions agree on liveness and state, hence on the optional decision event.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L82)

```lean
theorem event_extend (e : Execution n) (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    event A (extend e h) j q = event A e j q := by
  simp only [event, live_extend e h j hj, run_extend A e h j hj]
```

#### event_validity

Extend at the actual decision. Every new survivor has the common input because all original inputs agree. Survivor validity now applies to the decider.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L93)

```lean
/-- All inputs are unanimous. An actual event supplies liveness at exactly the
boundary where the schedule is extended. -/
theorem event_validity (solves : ByzantineLower.Solves P f)
    (e : Execution n) (budget : (stopped e.stop).length ≤ f)
    (a : Bool) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : Bool)
    (hb : event (adapter P) e t q = some b) : b = a := by
  have alive : live e.stop t q = true := by
    cases hl : live e.stop t q with
    | false => simp [event, hl] at hb
    | true => rfl
  exact StoppingReplay.survivor_validity P solves (extend e t)
    (Nat.le_trans (extend_fault_count_le e t) budget) a (fun p _ => unanimous p) q
    ((extend_survivor_iff e t q).2 alive) t b
    ((event_extend (adapter P) e t t (Nat.le_refl t) q).trans hb)
```

#### recorded_validity

A nonempty latch witnesses an earlier live decision event. Apply event validity at that earlier boundary.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L108)

```lean
/-- The first decision has the unanimous input value even if its observer has
since stopped or its decision function has since returned to silence. -/
theorem recorded_validity (solves : ByzantineLower.Solves P f)
    (e : Execution n) (budget : (stopped e.stop).length ≤ f)
    (a : Bool) (unanimous : ∀ p, e.input p = a) (q : Fin n) (t : Nat) (b : Bool)
    (hb : (run (adapter P) e t q).seen = some b) : b = a := by
  obtain ⟨k, _, hk⟩ := StoppingRounds.latch_witness (adapter P) e t q hb
  exact event_validity P solves e budget a unanimous q k b hk
```

#### Exercise61

Termination and cross-time agreement concern permanent survivors. Unanimity of all initial inputs constrains every actual decision.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L117)

```lean
/-- The three stopping requirements in the binary complete-network instance
of Exercise 6.1. Agreement compares events at independently chosen boundaries. -/
structure Exercise61 (A : Program n S M) (f : Nat) : Prop where
  survivorTermination : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ q, e.stop q = none → ∃ t b, event A e t q = some b
  survivorAgreement : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ p q, e.stop p = none → e.stop q = none → ∀ k l a b,
      event A e k p = some a → event A e l q = some b → a = b
  unanimousValidity : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ a, (∀ p, e.input p = a) → ∀ q t b, event A e t q = some b → b = a
```

#### exercise_6_1

Use survivor replay for termination and agreement, and the extended prefix for unanimous-input validity. The statement uses the complete-network binary interface.

[Lean source](../DistributedAlgorithms/StoppingPrefix.lean#L128)

```lean
theorem exercise_6_1 (solves : ByzantineLower.Solves P f) : Exercise61 (adapter P) f where
  survivorTermination := StoppingReplay.survivor_termination P solves
  survivorAgreement := StoppingReplay.survivor_agreement P solves
  unanimousValidity := event_validity P solves
```

<a id="graph-stopping"></a>

## §6.1 · Exercise 6.1 · Why does the same protocol tolerate stopping faults on its original graph?

Fix a graph and a protocol that solves Byzantine agreement on it. Give each process its own input in the protocol’s value type. To replay a stopping run, mark permanent survivors as honest and let every other sender reproduce its actual traffic, including partial sends in its crash round. Missing links stay silent, and the self message is computed locally. At each survivor the inbox, state and decision agree with the replay. This transfers termination and agreement between any two survivor decisions, even at different times. For validity, suppose every input is a and a process decides at boundary h. Cancel every crash from transition h onward. The process is now a permanent survivor, and the unchanged prefix gives it the same decision. Byzantine validity forces that decision to equal a. This covers the connected undirected graphs of §6.1. The conditional transfer works on any fixed adjacency for which the protocol solves agreement.

| Boundary | Process | Live | State | Event | First decision | Incoming wires |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 2 | – | – | –, 4, – |
| 0 | 1 | 1 | 4 | – | – | 2, –, 7 |
| 0 | 2 | 1 | 7 | – | – | –, 4, – |
| 1 | 0 | 1 | 6 | 6 | 6 | –, 13, – |
| 1 | 1 | 1 | 13 | 13 | 13 | 6, –, 11 |
| 1 | 2 | 1 | 11 | 11 | 11 | –, –, – |
| 2 | 0 | 1 | 19 | – | 6 | –, –, – |
| 2 | 1 | 0 | 13 | – | 13 | 19, –, 11 |
| 2 | 2 | 1 | 11 | – | 11 | –, –, – |

The path is 0–1–2 with initial values 2, 4 and 7. Each live process sums the messages it receives, including its own old state, and reports its state at boundary 1. Process 1 reports 13, sends only to 0, then stops. At boundary 2 its record still contains 13. The wire column lists physical arrivals from senders 0, 1 and 2 on the outgoing transition. A dash denotes absence. This diagnostic protocol produces different decisions and illustrates the execution semantics. The theorem assumes a protocol that solves Byzantine agreement.

#### Solves

Choose the graph once. Quantify every assignment of values, static fault set within budget and transcript supplied by faulty senders.

[Lean source](../DistributedAlgorithms/GraphStopping.lean#L89)

```lean
/-- Every value assignment, static good mask within budget, and per-recipient
faulty transcript is an instance of this quantifier. -/
def Solves (f : Nat) : Prop := ∀ r : Run n V M, faultCount r ≤ f → Correct E P r
```

#### state_succ

The update reads a local self message. An adjacent peer can contribute a message. Every missing edge supplies an empty slot, even if a faulty sender tried to inject a value there.

[Lean source](../DistributedAlgorithms/GraphStopping.lean#L73)

```lean
/-- The two-sided mask of the engine implements exactly the typed graph step,
including when a faulty transcript supplies a message on a missing edge. -/
theorem state_succ (r : Run n V M) (t : Nat) (q : Fin n) :
    state E P r (t+1) q = P.next q t (state E P r t q) (inbox E P r t (state E P r t) q) :=
  ByzantineConnectivity.masked_state_succ E (driver P r.input) r.engineRun t q
```

#### replay_state

Replay the stopping traffic on the same graph. At every boundary a permanent survivor has exactly the same state, so its decision function reads the same state and clock.

[Lean source](../DistributedAlgorithms/GraphStopping.lean#L163)

```lean
theorem replay_state (e : Execution n V) (t : Nat) (q : Fin n) (hq : e.stop q = none) :
    state E P (replay E P e) t q = stoppingState E P e t q :=
  StoppingReplay.replay_state (masked E (driver P e.input)) e.rounds t q hq
```

#### event_extend

Cancel crashes from boundary h onward. Earlier traffic and states through h remain the same. A process live at h has the same decision there in both runs.

[Lean source](../DistributedAlgorithms/GraphStopping.lean#L197)

```lean
theorem event_extend (e : Execution n V) (h j : Nat) (hj : j ≤ h) (q : Fin n) :
    event E P (extend e h) j q = event E P e j q := by
  have alive := StoppingPrefix.live_extend e.rounds h j hj q
  change live (extend e h).stop j q = live e.stop j q at alive
  simp only [event, alive, stoppingState_extend E P e h j hj]
```

#### event_validity

The extension makes the decider a permanent survivor. All processes still have the common initial value, so the Byzantine validity clause fixes the observed decision.

[Lean source](../DistributedAlgorithms/GraphStopping.lean#L238)

```lean
/-- All-input unanimity also covers newly good processes when the cutoff
cancels crashes. A stop on transition `t` still permits a decision at `t`. -/
theorem event_validity (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) (a : V) (unanimous : ∀ p, e.input p = a)
    (q : Fin n) (t : Nat) (b : V) (hb : event E P e t q = some b) : b = a := by
  have alive : live e.stop t q = true := by
    cases hl : live e.stop t q with
    | true => rfl
    | false => simp [event, hl] at hb
  exact survivor_validity E P solves (extend e t)
    (Nat.le_trans (StoppingPrefix.extend_fault_count_le e.rounds t) budget)
    a (fun p _ => unanimous p) q ((StoppingPrefix.extend_survivor_iff e.rounds t q).2 alive) t b
    ((event_extend E P e t t (Nat.le_refl t) q).trans hb)
```

#### recorded_validity

A nonempty record has an earlier live decision as its witness. Its value is therefore fixed by all-input unanimity at every later boundary.

[Lean source](../DistributedAlgorithms/GraphStopping.lean#L252)

```lean
theorem recorded_validity (solves : Solves E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) (a : V) (unanimous : ∀ p, e.input p = a)
    (q : Fin n) (t : Nat) (b : V) (hb : seen E P e t q = some b) : b = a := by
  obtain ⟨k, _, obs⟩ := seen_witness E P e t q hb
  exact event_validity E P solves e budget a unanimous q k b obs
```

#### exercise_6_1

Survivors eventually decide and agree across arbitrary decision times. When every input is the same, every decision has that value. The two agreement times may differ.

[Lean source](../DistributedAlgorithms/GraphStopping.lean#L267)

```lean
theorem exercise_6_1 (solves : Solves E P f) : Exercise61 E P f where
  survivorTermination := survivor_termination E P solves
  survivorAgreement := survivor_agreement E P solves
  unanimousValidity := event_validity E P solves
```

<a id="simultaneous-stopping"></a>

## §6.1 · Exercise 6.2, p. 153 · Why must two decisions agree even if both processes later crash?

Assume a Byzantine agreement protocol on a fixed synchronous graph. In each admissible run all honest processes first decide in the same round. The round may vary between runs. Take two stopping processes that first decide at boundaries k and l, with k ≤ l. Both are live at k. Cancel every crash from transition k onward. Both processes now survive forever, and every observation through boundary k is preserved. In the Byzantine replay the first process still first decides at k. Simultaneity gives the second process its first decision there too. That decision is visible in the original prefix, so l = k. Agreement of the two honest replayed processes gives equality of values. A crash on transition k still allows a decision at boundary k. Messages sent from that boundary can change in the extension. The two deciders themselves suffice even when every process in the original run eventually crashes. Survivor termination and validity under unanimous inputs follow from Exercise 6.1. The theorem also compares raw decision observations and the first values recorded at independently chosen later boundaries.

| Boundary | Process | Live | Event | First event | Recorded | Extended event |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 6 | 6 | 6 | 6 |
| 0 | 2 | 1 | – | – | – | – |
| 1 | 0 | 1 | – | – | 6 | – |
| 1 | 2 | 1 | – | – | – | – |
| 2 | 0 | 0 | – | – | 6 | – |
| 2 | 2 | 1 | 5 | 5 | 5 | 5 |
| 3 | 0 | 0 | – | – | 6 | 9 |
| 3 | 2 | 1 | 9 | – | 5 | 9 |
| 4 | 0 | 0 | – | – | 6 | – |
| 4 | 2 | 0 | – | – | 5 | – |

A diagnostic on the path 0–1–2 uses inputs 6, 4, 5. Each process reports its input at the boundary given by its remainder modulo three, and reports 9 again at boundary 3 if it is live. Processes 0, 1 and 2 crash on transitions 1, 2 and 3. The last column cancels crashes from transition 1 onward. Process 0 retains 6 after its crash. Process 2 reports 9 at boundary 3 while its first value stays 5. The extended execution has a common late output of 9, yet its first decisions occurred at different times. This diagnostic fails the theorem’s hypotheses.

#### FirstObserve

An honest process observes a value at this boundary and has observed no value at any earlier boundary.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L22)

```lean
def FirstObserve (r : Run n V M) (q : Fin n) (t : Nat) (b : V) : Prop :=
  observe E P r t q = some b ∧ ∀ j < t, observe E P r j q = none
```

#### HonestSimultaneous

Choose a common round after fixing the Byzantine execution. Every good process has a first observation there. Each process supplies its own value witness.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L28)

```lean
def HonestSimultaneous (f : Nat) : Prop :=
  ∀ r : Run n V M, faultCount r ≤ f →
    ∃ t, ∀ q, r.good q = true → ∃ b, FirstObserve E P r q t b
```

#### FirstEvent

A stopping event requires a live observer. Absence of events at all strictly earlier boundaries makes it the first decision.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L25)

```lean
def FirstEvent (e : Execution n V) (q : Fin n) (t : Nat) (b : V) : Prop :=
  event E P e t q = some b ∧ ∀ j < t, event E P e j q = none
```

#### seen_eq_some_iff

Reading a record at boundary m gives b exactly when b was the first live decision at some boundary through m. The observer may have stopped since then.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L53)

```lean
/-- The record inspected at `m` contains exactly the first value in the inclusive prefix. -/
theorem seen_eq_some_iff (e : Execution n V) (m : Nat) (q : Fin n) (b : V) :
    seen E P e m q = some b ↔ ∃ k ≤ m, FirstEvent E P e q k b := by
  induction m with
  | zero => simp [seen, List.range_succ, FirstEvent]
  | succ m ih =>
    have step : seen E P e (m+1) q = (seen E P e m q).or (event E P e (m+1) q) := by
      simp only [seen, List.range_succ (n := m+1), List.findSome?_append, List.findSome?_singleton]
    rw [step]
    constructor
    · intro found
      cases prev : seen E P e m q with
      | none =>
        exact ⟨m+1, Nat.le_refl _, by simpa [prev] using found,
          fun j hj => (seen_eq_none_iff E P e m q).mp prev j (Nat.le_of_lt_succ hj)⟩
      | some a =>
        have prior : seen E P e m q = some b := by simpa [prev] using found
        obtain ⟨k, hk, first⟩ := ih.mp prior
        exact ⟨k, Nat.le_succ_of_le hk, first⟩
    · rintro ⟨k, hk, first⟩
      rcases Nat.lt_or_eq_of_le hk with earlier | rfl
      · rw [ih.mpr ⟨k, Nat.le_of_lt_succ earlier, first⟩]
        rfl
      · rw [(seen_eq_none_iff E P e m q).2 (fun j hj => first.2 j (Nat.lt_succ_of_le hj))]
        exact first.1
```

#### firstObserve_replay_iff

For a permanent survivor, replay preserves the positive observation and every earlier absence. Both parts of a first decision therefore agree.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L94)

```lean
theorem firstObserve_replay_iff (e : Execution n V) (q : Fin n) (hq : e.stop q = none)
    (t : Nat) (b : V) :
    FirstObserve E P (replay E P e) q t b ↔ FirstEvent E P e q t b := by
  simp only [FirstObserve, FirstEvent, replay_observe E P e _ q hq]
```

#### survivorSimultaneous_of_honest

The replay stays within the fault budget. Its honest processes are exactly the permanent survivors, so their common first boundary also works in the stopping run.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L99)

```lean
theorem survivorSimultaneous_of_honest (timing : HonestSimultaneous E P f) :
    SurvivorSimultaneous E P f := by
  intro e budget
  obtain ⟨t, common⟩ := timing (replay E P e) ((replay_faultCount E P e).symm ▸ budget)
  refine ⟨t, fun q hq => ?_⟩
  obtain ⟨b, first⟩ := common q ((replay_good_iff E P e q).2 hq)
  exact ⟨b, (firstObserve_replay_iff E P e q hq t b).mp first⟩
```

#### firstEvent_extend_iff

A first event at t ≤ h is preserved in both directions when crashes from transition h onward are canceled. The proof uses every boundary through t.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L107)

```lean
theorem firstEvent_extend_iff (e : Execution n V) (h t : Nat) (ht : t ≤ h) (q : Fin n) (b : V) :
    FirstEvent E P (extend e h) q t b ↔ FirstEvent E P e q t b := by
  unfold FirstEvent
  rw [event_extend E P e h t ht q]
  apply and_congr_right'
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [event_extend E P e h j (Nat.le_trans (Nat.le_of_lt hj) ht) q]
```

#### firstEvent_agreement_of_le

Both deciders are still live at k ≤ l. They become survivors in the extension at k. Uniqueness of the first event pins their common boundary to k, where survivor agreement compares the values.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L131)

```lean
/-- Cancel crashes starting at the earlier decision boundary and compare both deciders there. -/
theorem firstEvent_agreement_of_le (weak : Exercise61 E P f)
    (timing : SurvivorSimultaneous E P f) (e : Execution n V) (budget : (stopped e.stop).length ≤ f)
    {p q : Fin n} {k l : Nat} {a b : V} (order : k ≤ l)
    (fp : FirstEvent E P e p k a) (fq : FirstEvent E P e q l b) : k = l ∧ a = b := by
  have budget' := extend_budget e k budget
  have hp := survives_extend_of_event E P e (Nat.le_refl k) fp.1
  have hq := survives_extend_of_event E P e order fq.1
  have fp' := (firstEvent_extend_iff E P e k k (Nat.le_refl _) p a).2 fp
  obtain ⟨t, common⟩ := timing (extend e k) budget'
  obtain ⟨c, pAt⟩ := common p hp
  obtain ⟨d, qAt⟩ := common q hq
  obtain ⟨rfl, _⟩ := firstEvent_unique E P _ fp' pAt
  have qAtK := (firstEvent_extend_iff E P e k k (Nat.le_refl _) q d).1 qAt
  obtain ⟨time, value⟩ := firstEvent_unique E P e qAtK fq
  exact ⟨time, (weak.survivorAgreement (extend e k) budget' p q hp hq k k a d fp'.1 qAt.1).trans
    value⟩
```

#### firstEvent_agreement

Ordering the two first boundaries in either direction gives equality of both times and values. Either decider may later crash.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L149)

```lean
/-- First decisions agree in time and value, even for two later-crashing deciders. -/
theorem firstEvent_agreement (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f)
    (e : Execution n V) (budget : (stopped e.stop).length ≤ f) {p q : Fin n} {k l : Nat} {a b : V}
    (fp : FirstEvent E P e p k a) (fq : FirstEvent E P e q l b) : k = l ∧ a = b := by
  rcases Nat.le_total k l with order | order
  · exact firstEvent_agreement_of_le E P weak timing e budget order fp fq
  · obtain ⟨time, value⟩ := firstEvent_agreement_of_le E P weak timing e budget order fq fp
    exact ⟨time.symm, value.symm⟩
```

#### firstEvent_same_value

Extend exactly at the later event. The observer now survives, so agreement applied to the same process at two boundaries identifies its first and later values.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L158)

```lean
/-- Cut at the raw event itself so its observer survives to compare both observations. -/
theorem firstEvent_same_value (weak : Exercise61 E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) {q : Fin n} {m : Nat} {b : V}
    (hit : event E P e m q = some b) : ∃ k ≤ m, FirstEvent E P e q k b := by
  obtain ⟨k, hk, a, first⟩ := exists_firstEvent_le E P e hit
  have hq := survives_extend_of_event E P e (Nat.le_refl m) hit
  have same := weak.survivorAgreement (extend e m) (extend_budget e m budget) q q hq hq k m a b
    ((event_extend E P e m k hk q).trans first.1)
    ((event_extend E P e m m (Nat.le_refl _) q).trans hit)
  exact ⟨k, hk, same ▸ first⟩
```

#### all_event_agreement

Each raw event has the value of its owner's first event. Those first events agree even when neither decider survives forever.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L169)

```lean
theorem all_event_agreement (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f)
    (e : Execution n V) (budget : (stopped e.stop).length ≤ f) {p q : Fin n} {k l : Nat} {a b : V}
    (ha : event E P e k p = some a) (hb : event E P e l q = some b) : a = b := by
  obtain ⟨_, _, fp⟩ := firstEvent_same_value E P weak e budget ha
  obtain ⟨_, _, fq⟩ := firstEvent_same_value E P weak e budget hb
  exact (firstEvent_agreement E P weak timing e budget fp fq).2
```

#### all_deciders_simultaneous

Every process with an actual decision has the same first boundary. When there are no decisions, zero witnesses the empty condition.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L176)

```lean
/-- Every actual decider has the run's common first boundary. If no process decides,
boundary zero witnesses the vacuous conclusion. -/
theorem all_deciders_simultaneous (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f)
    (e : Execution n V) (budget : (stopped e.stop).length ≤ f) :
    ∃ t, ∀ q m b, event E P e m q = some b → FirstEvent E P e q t b := by
  by_cases has : ∃ p k a, FirstEvent E P e p k a
  · obtain ⟨p, k, a, fp⟩ := has
    refine ⟨k, fun q m b hit => ?_⟩
    obtain ⟨l, _, fq⟩ := firstEvent_same_value E P weak e budget hit
    exact (firstEvent_agreement E P weak timing e budget fp fq).1.symm ▸ fq
  · refine ⟨0, fun q m b hit => ?_⟩
    obtain ⟨k, _, a, first⟩ := exists_firstEvent_le E P e hit
    exact (has ⟨q, k, a, first⟩).elim
```

#### exercise_6_2_of_stopping

Survivor termination and validity under unanimous inputs come from Exercise 6.1. The first-decision argument adds uniform agreement.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L205)

```lean
theorem exercise_6_2_of_stopping (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f) :
    Exercise62 E P f where
  survivorTermination := weak.survivorTermination
  unanimousValidity := weak.unanimousValidity
  agreement e budget _ _ _ _ _ _ := all_event_agreement E P weak timing e budget
```

#### exercise_6_2

Use the fixed-graph Exercise 6.1 theorem and transfer honest simultaneity by replay. The resulting agreement clause compares any two stopping decisions.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L211)

```lean
theorem exercise_6_2 (solves : Solves E P f) (timing : HonestSimultaneous E P f) :
    Exercise62 E P f :=
  exercise_6_2_of_stopping E P (exercise_6_1 E P solves) (survivorSimultaneous_of_honest E P timing)
```

#### recorded_agreement

If two records contain values at independently chosen boundaries, each value comes from an actual event. Uniform agreement equates the two values.

[Lean source](../DistributedAlgorithms/SimultaneousStopping.lean#L198)

```lean
theorem recorded_agreement (result : Exercise62 E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) {p q : Fin n} {k l : Nat} {a b : V}
    (ha : seen E P e k p = some a) (hb : seen E P e l q = some b) : a = b := by
  obtain ⟨i, _, ea⟩ := seen_witness E P e k p ha
  obtain ⟨j, _, eb⟩ := seen_witness E P e l q hb
  exact result.agreement e budget p q i j a b ea eb
```

## Supporting definitions and lemmas

#### block_observe

The original representative and reduced process observe the same decision at the same boundary.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L173)

```lean
theorem block_observe (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M))
    (t : Nat) (b : Fin 3) (hb : r.good b = true) :
    observe P (liftRun r) t (representative hn b) = observe (compile P hn) r t b := by
  have good : r.good (block (representative hn b)) = true := by simpa using hb
  simp only [observe, block_state P hn r t (representative hn b) good,
    block_representative]
  rfl
```

#### no_population_protocol_of_three_le

Apply Lemma 6.26 to the compiled three-process solution to obtain a contradiction.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L204)

```lean
theorem no_population_protocol_of_three_le (P : Protocol n S M)
    (hn : 3 ≤ n) (hf : n ≤ 3 * f) : ¬ Solves P f := by
  intro h
  exact no_three_process_protocol (compile P hn) (compile_solves P hn hf h)
```

#### no_two_process_protocol_one

Transfer the termination decisions from two singleton-honest runs back to one fault-free run and contradict agreement.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L270)

```lean
theorem no_two_process_protocol_one (P : Protocol 2 S M) : ¬ Solves P 1 := by
  intro h
  obtain ⟨t₀, zero⟩ := two_forced_decision P h 0
  obtain ⟨t₁, one⟩ := two_forced_decision P h 1
  have correct := h twoMixedRun (by simp)
  have impossible := correct.agreement 0 1 rfl rfl t₀ t₁ false true zero one
  cases impossible
```

#### two_forced_decision

Termination supplies an actual time; validity forces the decision to equal the sole honest process’s input.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L255)

```lean
/-- Validity in each singleton-honest run forces this observer's own input;
termination supplies its own finite time, which transfers to the mixed run. -/
theorem two_forced_decision (P : Protocol 2 S M) (h : Solves P 1) (p : Fin 2) :
    ∃ t, observe P twoMixedRun t p = some ((twoMixedRun (M := M)).input p) := by
  have correct := h (twoReplayRun P p) (by simp)
  have good : (twoReplayRun P p).good p = true := by simp
  obtain ⟨t, value, observed⟩ := correct.termination p good
  have forced : value = (twoMixedRun (M := M)).input p := by
    apply correct.validity ((twoMixedRun (M := M)).input p) ?_ p good t value observed
    intro q hq
    have eq : q = p := (twoReplay_good P p q).mp hq
    subst q
    rfl
  exact ⟨t, (two_replay_observe P p t).symm.trans (observed.trans (congrArg some forced))⟩
```

#### two_replay_observe

Full state correspondence preserves both decision values and their observation times.

[Lean source](../DistributedAlgorithms/ByzantinePopulation.lean#L251)

```lean
theorem two_replay_observe (P : Protocol 2 S M) (observer : Fin 2) (t : Nat) :
    observe P (twoReplayRun P observer) t observer = observe P twoMixedRun t observer := by
  simp only [observe, two_replay_state]
```

#### cache_within_window

Project the cache part of the within-window induction.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L202)

```lean
theorem cache_within_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat)
    (hk : k < windowLength n) (q : Fin n) :
    (physicalState P c r (t * windowLength n + k) q).cache = windowRun P c r t k q :=
  (window_correspondence P c r hn t k hk q).2
```

#### physicalState_succ

Expand the masked protocol recursion into its localStep and actual inbox.

[Lean source](../DistributedAlgorithms/NetworkSimulation.lean#L87)

```lean
theorem physicalState_succ (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (rho : Nat) (q : Fin n) :
    physicalState P c r (rho + 1) q =
      localStep P c q rho (physicalState P c r rho q) (actualInbox P c r rho q) :=
  masked_state_succ c.edge (compiled P c) r rho q
```

#### learned_origin

Every stored value is a private input of some node.

[Lean source](../DistributedAlgorithms/StoppingConsensus.lean#L95)

```lean
/-- No process invents a value: each stored element is some private input. -/
theorem learned_origin {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (t : Nat) (v : Fin n)
    (x : V) (h : x ∈ run input stop fragment t v) : ∃ u, input u = x := by
  induction t generalizing v with
  | zero =>
    simp only [run, List.mem_singleton] at h
    exact ⟨v, h.symm⟩
  | succ t ih =>
    simp only [run] at h
    split at h
    · simp only [update, List.mem_eraseDups,List.mem_append, List.mem_flatMap] at h
      rcases h with h | ⟨u, _, hu⟩
      · exact ih v h
      · simp only [packet] at hu
        split at hu
        · exact ih u hu
        · simp at hu
    · exact ih v h
```

#### retains_input

Every node retains its own input, including in its frozen state.

[Lean source](../DistributedAlgorithms/StoppingConsensus.lean#L88)

```lean
theorem retains_input {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (t : Nat) (v : Fin n) :
    input v ∈ run input stop fragment t v := by
  induction t with
  | zero => simp [run]
  | succ t ih => exact retains input stop fragment t v (input v) ih
```

#### silent_after_crash

A sender emits no packets after its crash round.

[Lean source](../DistributedAlgorithms/StoppingConsensus.lean#L51)

```lean
theorem silent_after_crash {n : Nat} (stop : Schedule n) (fragment : PartialSends n)
    (u v : Fin n) (k t : Nat) (h : stop u = some k) (hkt : k < t) :
    emitted stop fragment t u v = false := by
  simp [emitted, h, Nat.not_lt_of_ge (Nat.le_of_lt hkt), Nat.ne_of_gt hkt]
```

#### bundle_messages_bound

Count one directed bundle per emitted peer port per round through f + 1. Inside a bundle, bundle_length_le_pow bounds the labelled entries, including nulls, by (n − 1)ʰ in send round h + 1.

[Lean source](../DistributedAlgorithms/StoppingTree.lean#L65)

```lean
theorem bundle_messages_bound {n : Nat} (s : Schedule n) (g : PartialSends n) (f t : Nat) :
    bundleMessages s g f t ≤ min t (f+1) * (n * (n-1)) := by
  exact messages_bound s g (min t (f+1))
```

#### tree_frozen

A process stopped at the following boundary does not update its tree.

[Lean source](../DistributedAlgorithms/StoppingTree.lean#L56)

```lean
theorem tree_frozen {n : Nat} {V : Type} (input : Fin n → V) (s : Schedule n)
    (g : PartialSends n) (f h : Nat) (q : Fin n) (stopped : live s (h+1) q = false) :
    treeRun input s g f (h+1) q = treeRun input s g f h q := by
  simp [treeRun, stopped]
```

#### projected_agreement

Use equality with the two honest projected observations. Agreement in the ordinary run identifies the values even when their observation times differ.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L196)

```lean
/-- Compare two represented events in one execution, at their own times. -/
theorem projected_agreement (view : Projection) (i : Int)
    (correct : WeakCorrect (masked E P) (projectedRun E P label input view i))
    {p q : Fin n} (hp : label p ≠ view.badRole) (hq : label q ≠ view.badRole)
    {t u : Nat} {v w : Bool}
    (first : coverObserve E P label input t (projectedSheet label view i p) p = some v)
    (second : coverObserve E P label input u (projectedSheet label view i q) q = some w) : v = w :=
  correct.agreement p q (decide_eq_true hp) (decide_eq_true hq) t u v w
    ((projected_observe E P label input sym part view i t p hp).trans first)
    ((projected_observe E P label input sym part view i u q hq).trans second)
```

#### projected_observe

Applying the protocol’s observation method to equal local states preserves the decision event at the same boundary.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L174)

```lean
theorem projected_observe (sym : Symmetric E) (part : Partition E label f)
    (view : Projection) (i : Int) (t : Nat) (q : Fin n) (hq : label q ≠ view.badRole) :
    observe (masked E P) (projectedRun E P label input view i) t q =
      coverObserve E P label input t (projectedSheet label view i q) q :=
  congrArg (P.decide q t) (projected_state E P label input sym part view i t q hq)
```

#### projected_sources

On every edge between honest identities, the receiver selects exactly the sheet that represents its sender. Separation of A and B prevents a conflicting peer edge.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L138)

```lean
/-- Honest neighbors joined by an edge use exactly their represented sheets.
Symmetry rules out the reverse B–A edge in the seam view. -/
theorem projected_sources (sym : Symmetric E)
    (noAB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (i : Int) (q p : Fin n)
    (hq : label q ≠ view.badRole) (hp : label p ≠ view.badRole) (edge : E p q = true) :
    sourceSheet label (projectedSheet label view i q) q p = projectedSheet label view i p := by
  have noBA (a b : Fin n) (ha : label a = .A) (hb : label b = .B) : E b a = false :=
    (sym b a).trans (noAB a b ha hb)
  cases view <;> cases lq : label q <;> cases lp : label p <;>
    simp_all [Projection.badRole, projectedSheet, sourceSheet]
```

#### uniform_decision

For each bit, run the protocol with all processes honest and every input equal to that bit. Termination supplies a time and weak validity fixes the observed value.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L182)

```lean
/-- Termination supplies this observer's time. Both validity premises hold in
this particular execution, including the inputs of every identity. -/
theorem uniform_decision (P : Protocol n S M) (solves : WeakSolves P f) (p : Fin n) (v : Bool) :
    ∃ t, observe P (uniformRun v) t p = some v := by
  have correct := solves (uniformRun v) (by rw [uniform_faultCount]; exact Nat.zero_le _)
  obtain ⟨t, w, seen⟩ := correct.termination p rfl
  have eq := correct.validity v (fun _ => rfl) (fun _ => rfl) p rfl t w seen
  exact ⟨t, eq ▸ seen⟩
```

#### uniform_state_of_ball

When a whole radius-t neighborhood starts with one bit, its center has the same state at boundary t as in the actual failure-free run with that uniform input.

[Lean source](../DistributedAlgorithms/WeakGraph.lean#L96)

```lean
theorem uniform_state_of_ball (input : Int → Bool) (t : Nat) (i : Int) (p : Fin n) (bit : Bool)
    (ball : ∀ j, i - t ≤ j → j ≤ i + t → input j = bit) :
    coverState E P label input t i p = state (masked E P) (uniformRun bit) t p :=
  (cover_locality E P label input (fun _ => bit) t i p ball).trans (constant_state E P label bit t i p)
```
